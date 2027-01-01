import AMDGPU.Lowering.Instr.ArriveRowSpec
import AMDGPU.Lowering.Instr.ElementArithmeticSpec
import AMDGPU.Lowering.Instr.UnaryRowsSpec
import AMDGPU.Lowering.Instr.WalkSpec

/-!
Atomic operations that the ISA does not have, by a loop with `cmpswap`: `atom`, `red`, `cp.reduce.async.bulk` and the
`.add` of `cp.async.bulk.tensor` on elements of 8 and 16 bits and on `.f16`, `.bf16` and `.f32`. A lane computes the new
word from the word that it saw, and `cmpswap` stores it only where memory still has the word that was seen. The lanes that
did not succeed try again with the word that they got back.
-/

namespace AMDGPU.Lowering.Rows

variable {Group : Type} [DecidableEq Group] {waves : Nat}

/-- The word whose address is in the register `addr`, or in the pair `addr` for global memory. -/
def wordAddress (space : Space) (addr : Nat) : Address :=
  match space with
  | .lds => .lds addr 0
  | .global => .global addr 0

def wordPlace (space : Space) (r : Regs) (addr : Nat) (lane : Fin 64) : Nat :=
  match space with
  | .lds => ((r.vgpr addr)[lane]).toNat
  | .global => ((r.vgpr (addr + 1))[lane] ++ (r.vgpr addr)[lane]).toNat

/-- The registers of the loop. `seen` has the word that a lane saw, and at the end the result of the row. -/
structure SwapRegs where
  space : Space
  addr : Nat
  seen : Nat
  fresh : Nat
  old : Nat
  p : Nat

/-- One try of all lanes that are still active. -/
def SwapRegs.turn (c : SwapRegs) (compute : List Instr) : List Instr :=
  compute ++ ([.atomic .cmpswap (some c.old) (wordAddress c.space c.addr) c.fresh c.seen, waitAll] ++
    [.vcmp (.u32 .ne) c.p (.vgpr c.old) (.vgpr c.seen), .vop1 .mov c.seen (.vgpr c.old), .sand64 execReg (.reg execReg) (.reg c.p)])

/-- `compute` puts a word in `fresh` that stands in the relation `change` to the word in `seen`, for each active lane.
`valid` is what it needs of the registers, and the loop keeps it. -/
structure Computes (c : SwapRegs) (compute : List Instr) (vregs sregs : List Nat) (valid : Regs → Prop)
    (change : Fin 64 → Word → Word → Prop) : Prop where
  run : ∀ r, valid r → ∃ r', Run compute r r' ∧
    (∀ lane : Fin 64, r.exec[lane] = true → change lane (r.vgpr c.seen)[lane] (r'.vgpr c.fresh)[lane]) ∧ Keeps r r' vregs sregs
  same : ∀ r r', Keeps r r' (c.old :: c.seen :: vregs) (c.p :: (c.p + 1) :: execReg :: (execReg + 1) :: sregs) → valid r → valid r'
  words : ∀ index ∈ [c.seen, c.addr, c.addr + 1], index ∉ vregs
  masks : ∀ index ∈ sregs, index < execReg
  apart : c.old ≠ c.seen ∧ c.old ≠ c.addr ∧ c.old ≠ c.addr + 1 ∧ c.seen ≠ c.addr ∧ c.seen ≠ c.addr + 1
  free : c.p + 1 < execReg

/-- Lanes change memory one after the other. A turn replaces the current word by one that stands in the relation `change` to
it. The list has the lanes with the words that they found. -/
inductive Applied (change : Fin 64 → Word → Word → Prop) (place : Fin 64 → Nat) : List (Fin 64 × Word) → Memory → Memory → Prop
  | none (memory : Memory) : Applied change place [] memory memory
  | turn {lane word rest memory after} (new : change lane (memory.read (place lane)) word)
      (later : Applied change place rest (memory.write (place lane) word) after) :
      Applied change place ((lane, memory.read (place lane)) :: rest) memory after

/-- The history of a loop. `done` are the lanes that have changed memory, with the words that they found. Between the steps
that change memory for this row, all parts of the machine take any steps. -/
inductive Swapped (program : Program) (g : Group) (space : Space) (change : Fin 64 → Word → Word → Prop) (place : Fin 64 → Nat)
    (start : Machine Group waves) : List (Fin 64 × Word) → Machine Group waves → Prop
  | start : Swapped program g space change place start [] start
  | later {done m m'} (before : Swapped program g space change place start done m) (steps : m.Reachable program m') :
      Swapped program g space change place start done m'
  | turn {done won m m'} (before : Swapped program g space change place start done m) (step : m.Step program m')
      (applied : Applied change place won (m.memory g space) (m'.memory g space))
      (other : ∀ space', space' ≠ space → m'.memory g space' = m.memory g space') (groups : ∀ h, h ≠ g → m'.lds h = m.lds h) :
      Swapped program g space change place start (done ++ won) m'

/-- The state between two tries, from the registers `r` at the start: the lanes in `done` have finished and hold their results,
and the others are active. -/
structure SwapState (program : Program) (g : Group) (i : Fin waves) (c : SwapRegs) (vregs sregs : List Nat)
    (change : Fin 64 → Word → Word → Prop) (start m : Machine Group waves) (done : List (Fin 64 × Word)) : Prop where
  history : Swapped program g c.space change (wordPlace c.space (start.wave g i).regs c.addr) start done m
  once : (done.map Prod.fst).Nodup
  results : ∀ item ∈ done, (start.wave g i).regs.exec[item.1] = true ∧ ((m.wave g i).regs.vgpr c.seen)[item.1] = item.2
  active : ∀ lane : Fin 64, (m.wave g i).regs.exec[lane] =
    ((start.wave g i).regs.exec[lane] && !decide (lane ∈ done.map Prod.fst))
  idle : ∀ lane : Fin 64, (start.wave g i).regs.exec[lane] = false →
    ((m.wave g i).regs.vgpr c.seen)[lane] = ((start.wave g i).regs.vgpr c.seen)[lane]
  keeps : Keeps (start.wave g i).regs (m.wave g i).regs (c.old :: c.seen :: vregs)
    (c.p :: (c.p + 1) :: execReg :: (execReg + 1) :: sregs)

/-- The whole row, for any number of tries. The words in `seen` at the start may be anything, since `cmpswap` compares them. The
words in memory are changed by atomic operations only. After
each try the wave has left the loop, and then every lane has made its change exactly once, in one step, and `seen` has the word
that it found. Or some lanes are still active at the top of the loop. A caller saves `EXEC` before the loop. -/
def SwapLoopExpected (Group : Type) [DecidableEq Group] (waves : Nat) : Prop :=
  ∀ (program : Program) (g : Group) (i : Fin waves) (own : Space → Nat → Prop) (start : Machine Group waves) (c : SwapRegs)
    (compute : List Instr) (vregs sregs : List Nat) (valid : Regs → Prop) (change : Fin 64 → Word → Word → Prop)
    (top stop : Nat), Computes c compute vregs sregs valid change → LoopAt program top (c.turn compute) stop →
    Rests g i top start → Fresh own g start → valid (start.wave g i).regs → (∃ lane : Fin 64, (start.wave g i).regs.exec[lane] = true) →
    (∀ lane : Fin 64, (start.wave g i).regs.exec[lane] = true →
      AlwaysClean program start c.space (wordPlace c.space (start.wave g i).regs c.addr lane)) →
    ∀ (tries issued : Nat) (m : Machine Group waves), Among program g i own start issued m →
      tries * ((c.turn compute).length + 1) ≤ issued →
      ∃ (used : Nat) (mid : Machine Group waves) (done : List (Fin 64 × Word)), used ≤ tries ∧
        Among program g i own start (used * ((c.turn compute).length + 1)) mid ∧
        Among program g i own mid (issued - used * ((c.turn compute).length + 1)) m ∧
        SwapState program g i c vregs sregs change start mid done ∧
        ((Rests g i stop mid ∧ ∀ lane : Fin 64, (start.wave g i).regs.exec[lane] = true → lane ∈ done.map Prod.fst) ∨
          (used = tries ∧ Rests g i top mid ∧ ∃ lane : Fin 64, (mid.wave g i).regs.exec[lane] = true))

/-! ### What the new word is -/

/-- `.f32`: the sum rounded once. -/
def SwapSumExpected : Prop :=
  ∀ (target : Target) (c : SwapRegs) (data : Nat) (word : Fin 64 → Word), c.fresh ≠ c.seen → c.fresh ≠ c.addr → c.fresh ≠ c.addr + 1 →
    c.fresh ≠ data → c.old ≠ data → c.seen ≠ data → c.old ≠ c.seen → c.old ≠ c.addr → c.old ≠ c.addr + 1 →
    c.seen ≠ c.addr → c.seen ≠ c.addr + 1 → c.p + 1 < execReg →
    Computes c [.fop2 target .add c.fresh ⟨.vgpr c.seen, false⟩ ⟨.vgpr data, false⟩] [c.fresh] []
      (fun r => ∀ lane, (r.vgpr data)[lane] = word lane) fun lane old new =>
        F32.decode new = (Exact.add (F32.decode old) (F32.decode (word lane))).round F32.rounded

/-! ### Elements of 8 and 16 bits

The word that contains the element is changed as a whole. The register `shift` has the bit offset of the element. -/

/-- The unsigned element of a word. -/
def fieldOf (bits shift : Nat) (word : Word) : Nat := word.toNat / 2 ^ shift % 2 ^ bits

/-- The other bits of the word are the same. -/
def SameAround (bits shift : Nat) (old new : Word) : Prop :=
  ∀ index, index < shift ∨ shift + bits ≤ index → new.getLsbD index = old.getLsbD index

/-- The value left in the element, as `Atom.result` gives it for 32 bits. -/
def Atom.shortResult (op : Atom) (width : ShortWidth) (signed : Bool) (old b c : Nat) : Nat :=
  let read (a : Nat) : Int := if signed ∧ 2 ^ (width.bits - 1) ≤ a then (a : Int) - 2 ^ width.bits else a
  match op with
  | .add => (old + b) % 2 ^ width.bits
  | .inc => if b ≤ old then 0 else old + 1
  | .dec => if old = 0 ∨ b < old then b else old - 1
  | .min => if read old ≤ read b then old else b
  | .max => if read b ≤ read old then old else b
  | .and => old &&& b
  | .or => old ||| b
  | .xor => old ^^^ b
  | .exch => b
  | .cas => if old = b then c else old

/-- The low bits of the register `part` take the place of the element of `seen`. -/
def insertField (width : ShortWidth) (shift part seen moved mask fresh : Nat) : List Instr :=
  [.vop2 .lshlrev moved (.vgpr shift) (.vgpr part),
    .vop1 .mov mask (.scalar (.lit (BitVec.ofNat 32 (2 ^ width.bits - 1)))),
    .vop2 .lshlrev mask (.vgpr shift) (.vgpr mask),
    .vop3 .bfi fresh (.vgpr mask) (.vgpr moved) (.vgpr seen)]

/-- The operation on two elements that are at the top of their words, where 32-bit instructions compare and wrap as the
short type does. The result goes to `temp + 2`. -/
def shortOp (op : Atom) (width : ShortWidth) (signed : Bool) (temp q : Nat) : List Instr :=
  let a : VSrc := .vgpr temp
  let b : VSrc := .vgpr (temp + 1)
  let one : Word := BitVec.ofNat 32 (2 ^ (32 - width.bits))
  let plain (instr : VOp2) : List Instr := [.vop2 instr (temp + 2) a b]
  match op with
  | .add => plain .addU32
  | .min => plain (if signed then .minI32 else .minU32)
  | .max => plain (if signed then .maxI32 else .maxU32)
  | .and => plain .and
  | .or => plain .or
  | .xor => plain .xor
  | .exch => [.vop1 .mov (temp + 2) b]
  | .cas => [.vcmp (.u32 .eq) q a b, .vcndmask (temp + 2) a (.vgpr (temp + 4)) q]
  | .inc => [.vcmp (.u32 .le) q b a, .vop2 .addU32 (temp + 2) (.scalar (.lit one)) a,
      .vcndmask (temp + 2) (.vgpr (temp + 2)) (.scalar (.lit 0)) q]
  | .dec => [.vcmp (.u32 .eq) q (.scalar (.lit 0)) a, .vcmp (.u32 .lt) (q + 2) b a,
      .vop2 .addU32 (temp + 2) (.scalar (.lit (-one))) a, .vcndmask (temp + 2) (.vgpr (temp + 2)) b q,
      .vcndmask (temp + 2) (.vgpr (temp + 2)) b (q + 2)]

/-- The new word for an integer operation: seven temporaries from `temp` and two SGPR pairs from `q`. It is in `temp + 6`. -/
def shortCode (op : Atom) (width : ShortWidth) (signed : Bool) (seen shift data other temp q : Nat) : List Instr :=
  let above : VSrc := .scalar (.lit (BitVec.ofNat 32 (32 - width.bits)))
  [.vop2 .lshrrev temp (.vgpr shift) (.vgpr seen), .vop2 .lshlrev temp above (.vgpr temp),
    .vop2 .lshlrev (temp + 1) above (.vgpr data), .vop2 .lshlrev (temp + 4) above (.vgpr other)] ++
    (shortOp op width signed temp q ++ (.vop2 .lshrrev (temp + 2) above (.vgpr (temp + 2)) ::
      insertField width shift (temp + 2) seen (temp + 3) (temp + 5) (temp + 6)))

/-- The new word for `add` of `.f16` and `.bf16`. It is in `temp + 13`. -/
def halfSumCode (target : Target) (element : Element) (seen shift data temp q : Nat) : List Instr :=
  let zero : VSrc := .scalar (.lit 0)
  .vop2 .lshrrev temp (.vgpr shift) (.vgpr seen) ::
    (elementCode target .add element false (temp + 1) (.vgpr temp, zero) (.vgpr data, zero) (zero, zero) (temp + 3) q ++
      insertField .w16 shift (temp + 1) seen (temp + 11) (temp + 12) (temp + 13))

/-- The registers of the loop and the operands do not overlap where that matters. -/
structure SwapRegs.Apart (c : SwapRegs) (operands : List Nat) (temp size q : Nat) : Prop where
  fresh : c.fresh = temp + (size - 1)
  outside : ∀ index ∈ c.old :: c.seen :: c.addr :: (c.addr + 1) :: operands, index < temp ∨ temp + size ≤ index
  kept : c.old ∉ operands ∧ c.seen ∉ operands
  address : c.old ≠ c.seen ∧ c.old ≠ c.addr ∧ c.old ≠ c.addr + 1 ∧ c.seen ≠ c.addr ∧ c.seen ≠ c.addr + 1
  free : c.p + 1 < execReg ∧ q + 4 ≤ execReg

/-- Every integer operation of PTX on elements of 8, 16 and 32 bits. `b` and `other` are the operands of the lanes, of which the
low bits count. -/
def SwapShortExpected : Prop :=
  ∀ (op : Atom) (width : ShortWidth) (signed : Bool) (c : SwapRegs) (shift data other temp q : Nat) (at_ : Fin 64 → Nat)
    (b d : Fin 64 → Word), c.Apart [shift, data, other] temp 7 q → (∀ lane, at_ lane + width.bits ≤ 32) →
    Computes c (shortCode op width signed c.seen shift data other temp q) ((List.range 7).map (temp + ·)) ((List.range 4).map (q + ·))
      (fun r => ∀ lane : Fin 64, (r.vgpr shift)[lane] = BitVec.ofNat 32 (at_ lane) ∧ (r.vgpr data)[lane] = b lane ∧
        (r.vgpr other)[lane] = d lane) fun lane old new =>
        fieldOf width.bits (at_ lane) new = op.shortResult width signed (fieldOf width.bits (at_ lane) old)
            ((b lane).toNat % 2 ^ width.bits) ((d lane).toNat % 2 ^ width.bits) ∧
          SameAround width.bits (at_ lane) old new

/-- `add` of `.f16` and `.bf16`. The sum is rounded as `Element.Holds` says. -/
def SwapHalfSumExpected : Prop :=
  ∀ (target : Target) (element : Element) (c : SwapRegs) (shift data temp q : Nat) (at_ : Fin 64 → Nat) (b : Fin 64 → Word),
    element = .f16 ∨ element = .bf16 → c.Apart [shift, data] temp 14 q → (∀ lane, at_ lane + 16 ≤ 32) →
    Computes c (halfSumCode target element c.seen shift data temp q) ((List.range 14).map (temp + ·)) ((List.range 4).map (q + ·))
      (fun r => ∀ lane : Fin 64, (r.vgpr shift)[lane] = BitVec.ofNat 32 (at_ lane) ∧ (r.vgpr data)[lane] = b lane)
      fun lane old new =>
        element.Holds ((Exact.add (element.value (old >>> at_ lane) 0) (element.value (b lane) 0)).round F64.rounded)
            (new >>> at_ lane) 0 ∧
          SameAround 16 (at_ lane) old new

end AMDGPU.Lowering.Rows
