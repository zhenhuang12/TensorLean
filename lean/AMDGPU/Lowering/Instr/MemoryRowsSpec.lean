import AMDGPU.Semantics.MachineSpec
import AMDGPU.Lowering.Instr.MemorySpec
import AMDGPU.Lowering.Instr.StraightSpec

/-!
The PTX rows `ld`, `ldv`, `st`, `stv`, `atom` and `cvta.shared` for every addressing form: raw buffers,
64-bit global addresses with or without a scalar base, LDS, and flat addresses for the PTX generic
space. `Regs.locate` gives the addresses, `LocateExpected` their values and
`Machine.FlatWindowExpected` the window of a flat address. PTX leaves misaligned accesses undefined.
The machine reports them as `Pending.Allowed`. A flat instruction whose lanes address both LDS and
global memory faults.
-/

namespace AMDGPU.Lowering.Rows

variable {Group : Type} [DecidableEq Group] {waves : Nat}

/-- The addresses of the word `extra` bytes after the address of a lane. -/
def LocateExpected : Prop :=
  ∀ (r : Regs) (addr base : Nat) (offset : Int) (distance extra : Nat) (lane : Fin 64),
    (∃ location, r.locate (.lds addr distance) = some location ∧ location.space = .lds ∧
      location.queue = some .lgkm ∧
      (location.address extra)[lane] = some ((r.vgpr addr)[lane].toNat + distance + extra)) ∧
    (∃ location, r.locate (.global addr offset) = some location ∧ location.space = .global ∧
      location.queue = some .vm ∧
      (location.address extra)[lane] = some
        (((((r.vgpr (addr + 1))[lane] ++ (r.vgpr addr)[lane]).toNat + offset) % 2 ^ 64).toNat + extra)) ∧
    (∃ location, r.locate (.globalBase base addr offset) = some location ∧ location.space = .global ∧
      location.queue = some .vm ∧
      (location.address extra)[lane] = some
        ((((r.pair base).toNat + (r.vgpr addr)[lane].toNat + offset) % 2 ^ 64).toNat + extra)) ∧
    ∀ (resource : Nat) (buffer : Buffer), r.buffer? resource = some buffer →
      ∃ location, r.locate (.buffer addr resource distance) = some location ∧ location.space = .global ∧
        location.queue = some .vm ∧
        (location.address extra)[lane] =
          if (r.vgpr addr)[lane].toNat + distance + extra < buffer.records then
            some (buffer.base + ((r.vgpr addr)[lane].toNat + distance) + extra) else none

/-- `ld` of 32, 64 and 128 bits and `ld.v2`, `ld.v4` of words: `count` consecutive words. -/
def LoadWordsExpected (Group : Type) [DecidableEq Group] (waves : Nat) : Prop :=
  ∀ (r : Regs) (address : Address) (location : Location) (queue : Queue) (count dst next : Nat),
    r.locate address = some location → location.queue = some queue →
    ∃ op, (Instr.load count dst address).effect r next = .memory queue op ∧
      ∀ (m : Machine Group waves) (g : Group) (i : Fin waves) (rest : Wave),
        LoadLands m g i op rest location.space dst count (fun lane => r.exec[lane]) fun word lane =>
          (location.address (4 * word))[lane]

/-- The integer in the low `size` bytes. -/
def lowInteger (signed : Bool) (size : Nat) (bits : Word) : Int :=
  let low := bits.toNat % 2 ^ (8 * size)
  if signed ∧ 2 ^ (8 * size - 1) ≤ low then (low : Int) - 2 ^ (8 * size) else low

/-- `ld` of 8 and 16 bits into a word, extended by the sign or by zeros. Each byte is a visible value,
and the one in memory where no other is visible. -/
def LoadNarrowExpected (Group : Type) [DecidableEq Group] (waves : Nat) : Prop :=
  ∀ (r : Regs) (address : Address) (location : Location) (queue : Queue) (short signed : Bool)
    (dst next : Nat), r.locate address = some location → location.queue = some queue →
    let size := if short then 2 else 1
    ∃ op, (Instr.narrowLoad ⟨short, signed, .word⟩ dst address).effect r next = .memory queue op ∧
      ∀ (m : Machine Group waves) (g : Group) (i : Fin waves) (rest : Wave) (result : Completion),
        m.Allows g op result →
        let m' := m.complete g i op rest result
        (∀ lane : Fin 64,
          let value := ((m'.wave g i).regs.vgpr dst)[lane]
          if r.exec[lane] then
            match (location.address 0)[lane] with
            | some place => ∃ bits : Word,
              (if signed then value.toInt else value.toNat) = lowInteger signed size bits ∧
              ∀ k < size, m.Visible g .vector location.space (place + k) (wordByte bits k) ∧
                ((∀ other, m.Visible g .vector location.space (place + k) other →
                  other = m.memory g location.space (place + k)) →
                  wordByte bits k = m.memory g location.space (place + k))
            | none => value = 0
          else value = (rest.regs.vgpr dst)[lane]) ∧
        Keeps rest.regs (m'.wave g i).regs [dst] [] ∧ m'.global = m.global ∧ m'.lds = m.lds

/-- Accesses of `size` bytes at different addresses do not overlap. PTX lets concurrent stores to one
address leave any of the values. -/
def BytesApart {Index : Type} (size : Nat) (stores : Index → Prop) (address : Index → Nat) : Prop :=
  ∀ a b, stores a → stores b → a ≠ b → address a + size ≤ address b ∨ address b + size ≤ address a

/-- The low `size` bytes of every stored word are in memory, and other bytes are unchanged. -/
def BytesLand {Index : Type} (size : Nat) (before after : Memory) (stores : Index → Prop)
    (address : Index → Nat) (value : Index → Word) : Prop :=
  (∀ index, stores index → ∀ k < size, after (address index + k) = wordByte (value index) k) ∧
  ∀ byte, (∀ index, stores index → byte < address index ∨ address index + size ≤ byte) →
    after byte = before byte

/-- Completing a store changes one memory and no register. -/
def OnlyMemory (m m' : Machine Group waves) (g : Group) (i : Fin waves) (rest : Wave) (space : Space) :
    Prop :=
  (∀ other, other ≠ space → m'.memory g other = m.memory g other) ∧
    (∀ h, h ≠ g → m'.lds h = m.lds h) ∧ (m'.wave g i).regs = rest.regs

/-- `st` of 32, 64 and 128 bits and `st.v2`, `st.v4` of words. In global memory the value is the one
that the operation completed last has left. Another workgroup may find an older one (`Machine.OldValueExpected`) until the store is
written back (`Machine.WriteBackExpected`). -/
def StoreWordsExpected (Group : Type) [DecidableEq Group] (waves : Nat) : Prop :=
  ∀ (r : Regs) (address : Address) (location : Location) (queue : Queue) (count src next : Nat),
    r.locate address = some location → location.queue = some queue →
    let place (index : Fin 64 × Fin count) := (location.address (4 * index.2.val))[index.1]
    let stores (index : Fin 64 × Fin count) := r.exec[index.1] = true ∧ (place index).isSome
    let target (index : Fin 64 × Fin count) := (place index).getD 0
    BytesApart 4 stores target →
    ∃ op, (Instr.store count src address).effect r next = .memory queue op ∧
      ∀ (m : Machine Group waves) (g : Group) (i : Fin waves) (rest : Wave) (result : Completion),
        m.Allows g op result →
        let m' := m.complete g i op rest result
        BytesLand 4 (m.memory g location.space) (m'.memory g location.space) stores target
          (fun index => (r.vgpr (src + index.2.val))[index.1]) ∧
        OnlyMemory m m' g i rest location.space

/-- `st` of 8 and 16 bits: the low bits of a register. In global memory the value is the one
that the operation completed last has left. Another workgroup may find an older one (`Machine.OldValueExpected`) until the store is
written back (`Machine.WriteBackExpected`). -/
def StoreNarrowExpected (Group : Type) [DecidableEq Group] (waves : Nat) : Prop :=
  ∀ (r : Regs) (address : Address) (location : Location) (queue : Queue) (short : Bool)
    (src next : Nat), r.locate address = some location → location.queue = some queue →
    let size := if short then 2 else 1
    let stores (lane : Fin 64) := r.exec[lane] = true ∧ (location.address 0)[lane].isSome
    let target (lane : Fin 64) := (location.address 0)[lane].getD 0
    BytesApart size stores target →
    ∃ op, (Instr.narrowStore short false src address).effect r next = .memory queue op ∧
      ∀ (m : Machine Group waves) (g : Group) (i : Fin waves) (rest : Wave) (result : Completion),
        m.Allows g op result →
        let m' := m.complete g i op rest result
        BytesLand size (m.memory g location.space) (m'.memory g location.space) stores target
          (fun lane => (r.vgpr src)[lane]) ∧
        OnlyMemory m m' g i rest location.space

/-! ### Atomics -/

/-- The PTX atomic operations on 32-bit integers. -/
inductive Atom | add | inc | dec | min | max | and | or | xor | exch | cas
  deriving DecidableEq, Repr

/-- The value left in memory, on unsigned values. -/
def Atom.result (op : Atom) (signed : Bool) (old b c : Nat) : Nat :=
  let read (a : Nat) : Int := IntType.read ⟨signed, .w32⟩ a
  match op with
  | .add => (old + b) % 2 ^ 32
  | .inc => if b ≤ old then 0 else old + 1
  | .dec => if old = 0 ∨ b < old then b else old - 1
  | .min => if read old ≤ read b then old else b
  | .max => if read b ≤ read old then old else b
  | .and => old &&& b
  | .or => old ||| b
  | .xor => old ^^^ b
  | .exch => b
  | .cas => if old = b then c else old

/-- `v_*_atomic_cmpswap` takes the new value first and the comparison value second. -/
def Atom.opcode (op : Atom) (signed : Bool) : AtomicOp :=
  match op with
  | .add => .add
  | .inc => .inc
  | .dec => .dec
  | .min => if signed then .smin else .umin
  | .max => if signed then .smax else .umax
  | .and => .and
  | .or => .or
  | .xor => .xor
  | .exch => .swap
  | .cas => .cmpswap

/-- PTX defines `inc` and `dec` for `.u32` only. The opcodes compare unsigned. -/
def AtomValueExpected : Prop :=
  ∀ (op : Atom) (signed : Bool) (old b c : Word),
    ((op.opcode signed).eval old (if op = .cas then c else b) b).toNat =
      op.result signed old.toNat b.toNat c.toNat

/-- One lane's turn. -/
def atomTurn (r : Regs) (op : AtomicOp) (addresses : Lanes (Option Nat)) (data compare : Nat)
    (memory : Memory) (lane : Fin 64) : Memory :=
  match addresses[lane] with
  | some place => memory.write place
      (op.eval (memory.read place) (r.vgpr data)[lane] (if op = .cmpswap then (r.vgpr compare)[lane] else 0))
  | none => memory

/-- `atom` and `red`: the active lanes take turns in some order, each in one step, on the memory that
the operation finds. Where no other
workgroup has a store that is not written back, that is the current memory. A lane gets the
word from before its turn. `red` has no destination. -/
def AtomRowExpected (Group : Type) [DecidableEq Group] (waves : Nat) : Prop :=
  ∀ (r : Regs) (address : Address) (location : Location) (queue : Queue) (op : AtomicOp)
    (dst : Option Nat) (data compare next : Nat),
    r.locate address = some location → location.queue = some queue →
    let turn := atomTurn r op (location.address 0) data compare
    ∃ pending, (Instr.atomic op dst address data compare).effect r next = .memory queue pending ∧
      ∀ (m : Machine Group waves) (g : Group) (i : Fin waves) (rest : Wave) (result : Completion),
        m.Allows g pending result →
        let m' := m.complete g i pending rest result
        ∃ (memory : Memory) (order : List (Fin 64)),
          m.Finds g pending memory ∧
          ((∀ byte, pending.WritesAt .global byte → m.Current g byte) → memory = m.memory g location.space) ∧
          order.Perm ((List.finRange 64).filter fun lane => r.exec[lane] && (location.address 0)[lane].isSome) ∧
          m'.memory g location.space = order.foldl turn memory ∧
          (∀ other, other ≠ location.space → m'.memory g other = m.memory g other) ∧
          (∀ h, h ≠ g → m'.lds h = m.lds h) ∧
          (∀ register, dst = some register → ∀ lane : Fin 64,
            ((m'.wave g i).regs.vgpr register)[lane] =
              if r.exec[lane] then
                match (location.address 0)[lane] with
                | some place =>
                  ((order.takeWhile (· ≠ lane)).foldl turn memory).read place
                | none => 0
              else (rest.regs.vgpr register)[lane]) ∧
          Keeps rest.regs (m'.wave g i).regs dst.toList []

/-! ### Generic addresses of shared memory -/

/-- `cvta.shared.u64`: the base of the LDS window is added to the 64-bit operand. -/
def cvtaShared (target : Target) (dst temp base : Nat) (low high : VSrc) : List Instr :=
  [.smovSharedBase target base, .vop2 .addU32 temp (.scalar (.reg (base + 1))) high,
    .vop1 .mov dst low, .vop1 .mov (dst + 1) (.vgpr temp)]

/-- The base is a multiple of 2 ^ 32. A flat access through the result addresses the shared location. -/
def CvtaSharedExpected : Prop :=
  ∀ (target : Target) (dst temp base : Nat) (low high : VSrc) (r : Regs), base + 1 < execReg →
    temp ≠ dst → temp ≠ dst + 1 → low ≠ .vgpr temp →
    (∀ source ∈ [low, high], source ≠ .scalar (.reg base) ∧ source ≠ .scalar (.reg (base + 1))) →
    ∃ (r' : Regs) (value : Fin 64 → BitVec 64), Run (cvtaShared target dst temp base low high) r r' ∧
      Writes r r' dst (fun lane => (value lane).extractLsb' 0 32) ∧
      Writes r r' (dst + 1) (fun lane => (value lane).extractLsb' 32 32) ∧
      (∀ lane : Fin 64, (value lane).toNat =
        ((device target).sharedBase.toNat * 2 ^ 32 + (r.vsrc lane high ++ r.vsrc lane low).toNat) % 2 ^ 64) ∧
      Keeps r r' [dst, dst + 1, temp] [base, base + 1] ∧
      ((∀ lane : Fin 64, r.exec[lane] = true → r.vsrc lane high = 0) →
        ∃ location, r'.locate (.flat target dst 0) = some location ∧ location.space = .lds ∧
          ∀ lane : Fin 64, r.exec[lane] = true →
            (location.address 0)[lane] = some (r.vsrc lane low).toNat)

end AMDGPU.Lowering.Rows
