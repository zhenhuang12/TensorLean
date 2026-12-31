import AMDGPU.Lowering.Instr.StraightSpec
import AMDGPU.Semantics.FloatOpsSpec

/-!
The PTX warp operations `shfl`, `vote`, `ballot`, `elect` and `redux` on AMDGPU. A PTX warp has 32
lanes, so a wave of 64 lanes holds two warps, lanes 0 to 31 and lanes 32 to 63. PTX requires every
lane that takes part to be in its member mask, and waits for all members that have not exited. The
members of an operation are therefore the active lanes of the same warp.

Inactive lanes keep their destination registers and predicates.
-/

namespace AMDGPU.Lowering.Rows

/-- The active lanes in the warp of `lane`, in ascending order. -/
def members (r : Regs) (lane : Fin 64) : List (Fin 64) :=
  (List.finRange 64).filter fun other => r.exec[other] && decide (other.val / 32 = lane.val / 32)

/-- Temporaries: ten VGPRs from `v` and six SGPRs from `s`. -/
structure Scratch where
  v : Nat
  s : Nat

/-- A register operand does not use the temporaries. -/
def Scratch.Avoids (t : Scratch) (source : VSrc) : Prop :=
  (∀ index : Nat, source = .vgpr index → index < t.v ∨ t.v + 40 ≤ index) ∧
    ∀ index : Nat, source = .scalar (.reg index) → index < t.s ∨ t.s + 16 ≤ index

/-- Nor does a register pair, which may be `EXEC` only as an operand. -/
def Scratch.Apart (t : Scratch) (low : Nat) : Prop := low + 1 < t.s ∨ t.s + 16 ≤ low

def Scratch.vregs (t : Scratch) : List Nat := (List.range 40).map (t.v + ·)
def Scratch.sregs (t : Scratch) : List Nat := (List.range 16).map (t.s + ·)

/-- The word of a lane mask that belongs to the warp of each lane. `v` is the lane number. -/
def warpWord (t : Scratch) (dst mask : Nat) : List Instr :=
  [.vop1 .mov (t.v + 3) (.scalar (.reg mask)), .vop1 .mov (t.v + 4) (.scalar (.reg (mask + 1))),
   .vcmp (.u32 .lt) (t.s + 2) (.vgpr t.v) (.scalar (.lit 32)),
   .vcndmask dst (.vgpr (t.v + 4)) (.vgpr (t.v + 3)) (t.s + 2)]

def laneNumber (t : Scratch) : List Instr :=
  [.mbcnt false t.v (.scalar (.lit (-1))) (.scalar (.lit 0)),
   .mbcnt true t.v (.scalar (.lit (-1))) (.vgpr t.v)]

/-- The lane number, the warp's word of `p` in active lanes, and the warp's word of `EXEC`. -/
def warpWords (t : Scratch) (p : Nat) : List Instr :=
  laneNumber t ++ [.sand64 t.s (.reg p) (.reg execReg)] ++ warpWord t (t.v + 1) t.s ++
    warpWord t (t.v + 2) execReg

def ballotCode (t : Scratch) (dst p : Nat) : List Instr :=
  warpWords t p ++ [.vop1 .mov dst (.vgpr (t.v + 1))]

/-- `vote.sync.ballot`: bit `i` is the predicate of lane `i` of the warp, 0 for a lane that does not
take part. -/
def BallotRowExpected : Prop :=
  ∀ (t : Scratch) (dst p : Nat) (r : Regs), t.Avoids (.vgpr dst) → t.s + 16 ≤ execReg →
    ∃ (r' : Regs) (value : Fin 64 → Word), Run (ballotCode t dst p) r r' ∧
      Writes r r' dst value ∧
      (∀ lane : Fin 64, (value lane).toNat = (members r lane).foldl
        (fun bits other => if r.mask p other then bits ||| 2 ^ (other.val % 32) else bits) 0) ∧
      Keeps r r' (dst :: t.vregs) t.sregs

inductive Vote | all | any | uni
  deriving DecidableEq, Repr

/-- The result for the predicates of the members. -/
def Vote.result (vote : Vote) (predicates : List Bool) : Bool :=
  match vote with
  | .all => predicates.all id
  | .any => predicates.any id
  | .uni => predicates.all (· == predicates.headD false)

/-- `src 0` is the warp's ballot, `src 1` its active lanes. -/
def Vote.code : Vote → Code
  | .all => { steps := [.cmp (.u32 .eq) (.src 0) (.src 1)], masks := [0] }
  | .any => { steps := [.cmp (.u32 .ne) (.src 0) (.lit 0)], masks := [0] }
  | .uni => { steps := [.cmp (.u32 .eq) (.src 0) (.src 1), .cmp (.u32 .eq) (.src 0) (.lit 0),
      .mask .or (.tmp 0) (.tmp 1)], masks := [2] }

/-- Registers of a code that runs after `warpWords`. -/
def Scratch.place (t : Scratch) (sources : List VSrc) (dst : Nat) (masks : List Nat) : Placement :=
  { sources, predicates := [], dst, masks, temp := t.v + 10, maskTemp := t.s + 6 }

def Vote.instrs (vote : Vote) (t : Scratch) (dst p : Nat) : List Instr :=
  warpWords t p ++ (t.place [.vgpr (t.v + 1), .vgpr (t.v + 2)] (t.v + 5) [dst]).instrs vote.code

/-- `vote.sync.all`, `.any` and `.uni`. -/
def VoteRowExpected : Prop :=
  ∀ (vote : Vote) (t : Scratch) (dst p : Nat) (r : Regs), t.Apart dst → dst + 1 < execReg →
    t.s + 16 ≤ execReg →
    ∃ r' : Regs, Run (vote.instrs t dst p) r r' ∧
      (∀ lane : Fin 64,
        r'.mask dst lane = if r.exec[lane] then vote.result ((members r lane).map (r.mask p ·))
          else r.mask dst lane) ∧
      Keeps r r' t.vregs (dst :: (dst + 1) :: t.sregs)

/-- The first active lane is elected. `src 0` is the lane number, `src 1` the active lanes of the warp. -/
def electCode : Code :=
  { steps := [.op1 .bfrev (.src 1), .op1 .ffbhU32 (.tmp 0), .op2 .and (.lit 31) (.src 0),
      .cmp (.u32 .eq) (.tmp 1) (.tmp 2)]
    words := [.tmp 1], masks := [0] }

def electInstrs (t : Scratch) (dst p : Nat) : List Instr :=
  warpWords t execReg ++ (t.place [.vgpr t.v, .vgpr (t.v + 2)] dst [p]).instrs electCode

/-- `elect.sync`. PTX leaves the choice of the member open. All lanes of a warp learn the same leader,
which is a member, and only its predicate is true. -/
def ElectRowExpected : Prop :=
  ∀ (t : Scratch) (dst p : Nat) (r : Regs), t.Avoids (.vgpr dst) → t.Apart p → p + 1 < execReg →
    t.s + 16 ≤ execReg →
    ∃ (r' : Regs) (leader : Fin 64 → Nat), Run (electInstrs t dst p) r r' ∧
      (∀ lane : Fin 64, r.exec[lane] = true →
        (∃ other ∈ members r lane, other.val % 32 = leader lane) ∧
        ∀ other ∈ members r lane, leader other = leader lane) ∧
      (∀ lane : Fin 64, r.exec[lane] = true → (r'.vgpr dst)[lane].toNat = leader lane) ∧
      (∀ lane : Fin 64, r.exec[lane] = false → (r'.vgpr dst)[lane] = (r.vgpr dst)[lane]) ∧
      (∀ lane : Fin 64, r'.mask p lane =
        if r.exec[lane] then decide (lane.val % 32 = leader lane) else r.mask p lane) ∧
      Keeps r r' (dst :: t.vregs) (p :: (p + 1) :: t.sregs)

/-! ### Reading every lane -/

/-- The operation that combines the values of the lanes. -/
inductive ScanOp | integer (op : VOp2) | float (target : Target) (op : FOp2)

def ScanOp.instr (op : ScanOp) (dst : Nat) (a b : VSrc) : Instr :=
  match op with
  | .integer op => .vop2 op dst a b
  | .float target op => .fop2 target op dst ⟨a, false⟩ ⟨b, false⟩

def ScanOp.eval : ScanOp → Word → Word → Word
  | .integer op => op.eval
  | .float target op => op.eval target

/-- One lane's value is read to an SGPR and combined where the key matches. `v_readlane_b32` ignores
`EXEC`. The registers after `t.v + 5` are the value, the key, the result and a temporary. -/
def scanStep (op : ScanOp) (t : Scratch) (key : Fin 64 → Nat) (lane : Fin 64) : List Instr :=
  [.readlane t.s (t.v + 5) (.lit (BitVec.ofNat 32 lane)),
   op.instr (t.v + 8) (.scalar (.reg t.s)) (.vgpr (t.v + 7)),
   .vcmp (.u32 .eq) (t.s + 2) (.vgpr (t.v + 6)) (.scalar (.lit (BitVec.ofNat 32 (key lane)))),
   .vcndmask (t.v + 7) (.vgpr (t.v + 7)) (.vgpr (t.v + 8)) (t.s + 2)]

/-- Every lane of the value register gets `unit`, then the active ones the operand. -/
def scan (op : ScanOp) (unit : Word) (t : Scratch) (key : Fin 64 → Nat) (a : VSrc) : List Instr :=
  [.smov t.s (.lit unit)] ++
    (List.finRange 64).map (fun lane : Fin 64 => .writelane (t.v + 5) (.reg t.s) (.lit (BitVec.ofNat 32 lane))) ++
    [.vop1 .mov (t.v + 5) a, .vop1 .mov (t.v + 7) (.scalar (.reg t.s))] ++
    (List.finRange 64).flatMap (scanStep op t key)

inductive Reduction | add | min | max | and | or | xor
  deriving DecidableEq, Repr

/-- The PTX result on the unsigned values of the members. `min` and `max` are none without members. -/
def Reduction.result (op : Reduction) (signed : Bool) (values : List Nat) : Option Nat :=
  let reads := values.map (IntType.read ⟨signed, .w32⟩)
  let bits (z : Int) : Nat := RegWidth.w32.wrap z
  (match op with
    | .add => some reads.sum
    | .min => reads.min?
    | .max => reads.max?
    | .and => some (reads.foldl (fun a b => (bits a &&& bits b : Nat)) (2 ^ 32 - 1))
    | .or => some (reads.foldl (fun a b => (bits a ||| bits b : Nat)) 0)
    | .xor => some (reads.foldl (fun a b => (bits a ^^^ bits b : Nat)) 0) : Option Int).map
      fun z => (z % 2 ^ 32).toNat

def Reduction.opcode (op : Reduction) (signed : Bool) : VOp2 :=
  match op with
  | .add => .addU32
  | .min => if signed then .minI32 else .minU32
  | .max => if signed then .maxI32 else .maxU32
  | .and => .and
  | .or => .or
  | .xor => .xor

def Reduction.unit (op : Reduction) (signed : Bool) : Word :=
  match op with
  | .add | .or | .xor => 0
  | .and => -1
  | .min => if signed then 0x7fffffff else 0xffffffff
  | .max => if signed then 0x80000000 else 0

/-- The key is the number of the warp. -/
def reduceInstrs (op : Reduction) (signed : Bool) (t : Scratch) (dst : Nat) (a : VSrc) : List Instr :=
  laneNumber t ++ [.vop2 .lshrrev (t.v + 6) (.scalar (.lit 5)) (.vgpr t.v)] ++
    scan (.integer (op.opcode signed)) (op.unit signed) t (·.val / 32) a ++ [.vop1 .mov dst (.vgpr (t.v + 7))]

/-- `redux.sync` of `.u32`, `.s32` and `.b32`. -/
def ReduceRowsExpected : Prop :=
  ∀ (op : Reduction) (signed : Bool) (t : Scratch) (dst : Nat) (a : VSrc) (r : Regs),
    t.Avoids (.vgpr dst) → t.Avoids a → t.s + 16 ≤ execReg →
    ∃ r' : Regs, Run (reduceInstrs op signed t dst a) r r' ∧
      (∀ lane : Fin 64, r.exec[lane] = true → op.result signed
        ((members r lane).map fun other => (r.vsrc other a).toNat) = some (r'.vgpr dst)[lane].toNat) ∧
      (∀ lane : Fin 64, r.exec[lane] = false → (r'.vgpr dst)[lane] = (r.vgpr dst)[lane]) ∧
      Keeps r r' (dst :: t.vregs) t.sregs

/-- `redux.sync.min|max{.abs}.f32`. The operand, or its magnitude, first goes to `temp`. The unit is an
infinity. -/
def reduceFloat (target : Target) (least abs : Bool) (t : Scratch) (dst temp : Nat) (a : VSrc) : List Instr :=
  (if abs then [.vop2 .and temp (.scalar (.lit 0x7fffffff)) a] else [.vop1 .mov temp a]) ++ laneNumber t ++
    [.vop2 .lshrrev (t.v + 6) (.scalar (.lit 5)) (.vgpr t.v)] ++
    scan (.float target (if least then .min else .max)) (if least then 0x7f800000 else 0xff800000) t (·.val / 32)
      (.vgpr temp) ++ [.vop1 .mov dst (.vgpr (t.v + 7))]

/-- `PtxSem` reduces the values and leaves NaN undefined. `values` are the positions of the members on the
number line. -/
def ReduceFloatRowsExpected : Prop :=
  ∀ (target : Target) (least abs : Bool) (t : Scratch) (dst temp : Nat) (a : VSrc) (r : Regs),
    t.Avoids (.vgpr dst) → t.Avoids (.vgpr temp) → temp ≠ dst → t.s + 16 ≤ execReg →
    ∃ r' : Regs, Run (reduceFloat target least abs t dst temp a) r r' ∧
      (∀ lane : Fin 64, r.exec[lane] = true → ∀ values : Fin 64 → WithBot (WithTop ℚ),
        (∀ other ∈ members r lane, F32.order (F32.decode
          (if abs then 0x7fffffff &&& r.vsrc other a else r.vsrc other a)) = some (values other)) →
        F32.order (F32.decode (r'.vgpr dst)[lane]) =
          if least then ((members r lane).map values).min? else ((members r lane).map values).max?) ∧
      (∀ lane : Fin 64, r.exec[lane] = false → (r'.vgpr dst)[lane] = (r.vgpr dst)[lane]) ∧
      Keeps r r' (dst :: temp :: t.vregs) t.sregs

inductive Shuffle | up | down | bfly | idx
  deriving DecidableEq, Repr

/-- The source lane in the warp and the result predicate, by the pseudocode of the PTX ISA. -/
def Shuffle.source (mode : Shuffle) (lane b c : Nat) : Nat × Bool :=
  let (bval, cval, segment) := (b % 32, c % 32, c / 256 % 32)
  let most := (lane &&& segment) ||| (cval &&& (31 ^^^ segment))
  let least := lane &&& segment
  let (j, holds) : Int × Bool := match mode with
    | .up => ((lane : Int) - bval, decide ((lane : Int) - bval ≥ most))
    | .down => (lane + bval, decide (lane + bval ≤ most))
    | .bfly => ((lane ^^^ bval : Nat), decide (lane ^^^ bval ≤ most))
    | .idx => ((least ||| (bval &&& (31 ^^^ segment)) : Nat),
        decide (least ||| (bval &&& (31 ^^^ segment)) ≤ most))
  (if holds then j.toNat else lane, holds)

/-- The number in the wave of the source lane, and the predicate. `src 0` is the lane number. -/
def Shuffle.code (mode : Shuffle) : Code :=
  let steps : List Step := [.op2 .and (.lit 31) (.src 0), .op2 .and (.lit 31) (.src 1), .op2 .and (.lit 31) (.src 2),
    .op2 .lshrrev (.lit 8) (.src 2), .op2 .and (.lit 31) (.tmp 3), .op2 .xor (.lit 31) (.tmp 4),
    .op2 .and (.tmp 0) (.tmp 4), .op2 .and (.tmp 2) (.tmp 5), .op2 .or (.tmp 6) (.tmp 7)]
  let rest : List Step := match mode with
    | .up => [.op2 .addU32 (.tmp 8) (.tmp 1), .op2 .subU32 (.tmp 0) (.tmp 1), .cmp (.u32 .le) (.tmp 9) (.tmp 0)]
    | .down => [.op1 .mov (.tmp 8), .op2 .addU32 (.tmp 0) (.tmp 1), .cmp (.u32 .le) (.tmp 10) (.tmp 8)]
    | .bfly => [.op1 .mov (.tmp 8), .op2 .xor (.tmp 0) (.tmp 1), .cmp (.u32 .le) (.tmp 10) (.tmp 8)]
    | .idx => [.op2 .and (.tmp 1) (.tmp 5), .op2 .or (.tmp 6) (.tmp 9), .cmp (.u32 .le) (.tmp 10) (.tmp 8)]
  { steps := steps ++ rest ++ [.select (.tmp 0) (.tmp 10) (.tmp 0), .op2 .and (.lit 32) (.src 0),
      .op2 .addU32 (.tmp 12) (.tmp 11)]
    words := [.tmp 13], masks := [0] }

/-- The keys are lane numbers, so each lane takes the value of its source lane alone. -/
def Shuffle.instrs (mode : Shuffle) (t : Scratch) (dst p : Nat) (a b c : VSrc) : List Instr :=
  laneNumber t ++ (t.place [.vgpr t.v, b, c] (t.v + 6) [p]).instrs mode.code ++
    scan (.integer .or) 0 t (·.val) a ++ [.vop1 .mov dst (.vgpr (t.v + 7))]

/-- `shfl.sync` of every mode with any operands, which may differ between the lanes. PTX leaves the
operation undefined for a lane whose source does not take part. Without a result predicate in PTX, `p`
is any free pair. -/
def ShuffleRowExpected : Prop :=
  ∀ (mode : Shuffle) (t : Scratch) (dst p : Nat) (a b c : VSrc) (r : Regs),
    t.Avoids (.vgpr dst) → t.Avoids a → t.Avoids b → t.Avoids c → t.Apart p → p + 1 < execReg →
    a ≠ .scalar (.reg p) → a ≠ .scalar (.reg (p + 1)) → t.s + 16 ≤ execReg →
    ∃ r' : Regs, Run (mode.instrs t dst p a b c) r r' ∧
      (∀ lane : Fin 64,
        let result := mode.source (lane.val % 32) (r.vsrc lane b).toNat (r.vsrc lane c).toNat
        (r'.mask p lane = if r.exec[lane] then result.2 else r.mask p lane) ∧
        (r.exec[lane] = true → ∀ other ∈ members r lane, other.val % 32 = result.1 →
          (r'.vgpr dst)[lane] = r.vsrc other a) ∧
        (r.exec[lane] = false → (r'.vgpr dst)[lane] = (r.vgpr dst)[lane])) ∧
      Keeps r r' (dst :: t.vregs) (p :: (p + 1) :: t.sregs)

end AMDGPU.Lowering.Rows
