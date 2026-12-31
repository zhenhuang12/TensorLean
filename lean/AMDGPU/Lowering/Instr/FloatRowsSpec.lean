import AMDGPU.Lowering.Instr.StraightSpec
import AMDGPU.Semantics.Accuracy
import AMDGPU.Semantics.FloatOpsSpec

/-!
PTX float instructions on `.f32` and `.bf16` codes. `PtxSem` computes an instruction exactly on the
extended real line and leaves NaN undefined. Rounding belongs to the error analysis there. An AMD
register always holds a code, so these statements give the exact result rounded once to nearest even,
with subnormals kept. They also cover infinities, NaN and the sign of zero where the ISA fixes them. No
statement mentions the bits of a NaN.

`PtxSem` drops `.ftz` as it drops rounding. The kernels run with `FP32_DENORM = 3`, which keeps
subnormals, so a result here is at least as close to the exact one. The `.f64` type and arithmetic on
`.f16` and `.f16x2` have no decoded opcodes.
-/

namespace AMDGPU.Lowering.Rows

open F32 (decode order opposite addExpected mulExpected fmaExpected decodeBf16)

/-- `code` writes one register: active lanes hold a value that `result` accepts. -/
def FloatResult (code : List Instr) (r : Regs) (dst : Nat) (temps : List Nat)
    (result : Fin 64 → Word → Prop) : Prop :=
  ∃ (r' : Regs) (value : Fin 64 → Word), Run code r r' ∧ Writes r r' dst value ∧
    (∀ lane, result lane (value lane)) ∧ Keeps r r' (dst :: temps) []

inductive FloatBinary | add | sub | mul | min | max
  deriving DecidableEq, Repr

def FloatBinary.instr (target : Target) (op : FloatBinary) (dst : Nat) (a b : VSrc) : Instr :=
  match op with
  | .add => .fop2 target .add dst ⟨a, false⟩ ⟨b, false⟩
  | .sub => .fop2 target .add dst ⟨a, false⟩ ⟨b, true⟩
  | .mul => .fop2 target .mul dst ⟨a, false⟩ ⟨b, false⟩
  | .min => .fop2 target .min dst ⟨a, false⟩ ⟨b, false⟩
  | .max => .fop2 target .max dst ⟨a, false⟩ ⟨b, false⟩

def FloatBinary.Result (op : FloatBinary) (a b value : Word) : Prop :=
  match op with
  | .add => decode value = addExpected (decode a) (decode b)
  | .sub => decode value = addExpected (decode a) (opposite (decode b))
  | .mul => decode value = mulExpected (decode a) (decode b)
  | .min => ∀ p q, order (decode a) = some p → order (decode b) = some q → order (decode value) = some (p ⊓ q)
  | .max => ∀ p q, order (decode a) = some p → order (decode b) = some q → order (decode value) = some (p ⊔ q)

/-- `add`, `sub`, `mul`, `min` and `max` of `.f32`, in place too. -/
def FloatBinaryExpected : Prop :=
  ∀ (target : Target) (op : FloatBinary) (dst : Nat) (a b : VSrc) (r : Regs),
    FloatResult [op.instr target dst a b] r dst [] fun lane => op.Result (r.vsrc lane a) (r.vsrc lane b)

/-- `fma.f32`. -/
def FloatFmaExpected : Prop :=
  ∀ (target : Target) (dst : Nat) (a b c : VSrc) (r : Regs),
    FloatResult [.fop3 target .fma dst ⟨a, false⟩ ⟨b, false⟩ ⟨c, false⟩] r dst [] fun lane value =>
      decode value = fmaExpected (decode (r.vsrc lane a)) (decode (r.vsrc lane b)) (decode (r.vsrc lane c))

/-- `max.f32` of three operands. -/
def FloatMax3Expected : Prop :=
  ∀ (target : Target) (dst : Nat) (a b c : VSrc) (r : Regs),
    FloatResult [.fop3 target .max3 dst ⟨a, false⟩ ⟨b, false⟩ ⟨c, false⟩] r dst [] fun lane value =>
      ∀ p q s, order (decode (r.vsrc lane a)) = some p → order (decode (r.vsrc lane b)) = some q →
        order (decode (r.vsrc lane c)) = some s → order (decode value) = some (p ⊔ q ⊔ s)

/-- `.sat` after any instruction: the result is clamped to [0, 1]. -/
def FloatSaturateExpected : Prop :=
  ∀ (target : Target) (dst : Nat) (a : VSrc) (r : Regs),
    FloatResult [.fop2 target .max dst ⟨a, false⟩ ⟨.scalar (.lit 0), false⟩,
        .fop2 target .min dst ⟨.vgpr dst, false⟩ ⟨.scalar (.lit 0x3f800000), false⟩] r dst [] fun lane value =>
      ∀ p, order (decode (r.vsrc lane a)) = some p →
        order (decode value) = some ((p ⊔ ((0 : ℚ) : WithTop ℚ)) ⊓ ((1 : ℚ) : WithTop ℚ))

/-- The interval [0, 1]. PTX gives 0 for a NaN (`.sat`, PTX ISA 9.7.3). -/
def Saturated (exact value : Word) : Prop :=
  (∀ p, order (decode exact) = some p →
    order (decode value) = some ((p ⊔ ((0 : ℚ) : WithTop ℚ)) ⊓ ((1 : ℚ) : WithTop ℚ))) ∧
  (decode exact = .nan → value = 0)

/-- `.sat` by the output modifier `CLAMP`, in one instruction. `exact` is the result without `.sat`. -/
def FloatClampExpected : Prop :=
  ∀ (target : Target) (dst : Nat) (a b c : VSrc) (r : Regs),
    (∀ op : FloatBinary, let instr := match op with
        | .add => Instr.fclamp2 target .add dst ⟨a, false⟩ ⟨b, false⟩
        | .sub => .fclamp2 target .add dst ⟨a, false⟩ ⟨b, true⟩
        | .mul => .fclamp2 target .mul dst ⟨a, false⟩ ⟨b, false⟩
        | .min => .fclamp2 target .min dst ⟨a, false⟩ ⟨b, false⟩
        | .max => .fclamp2 target .max dst ⟨a, false⟩ ⟨b, false⟩
      FloatResult [instr] r dst [] fun lane value =>
        ∃ exact, op.Result (r.vsrc lane a) (r.vsrc lane b) exact ∧ Saturated exact value) ∧
    FloatResult [.fclamp3 target .fma dst ⟨a, false⟩ ⟨b, false⟩ ⟨c, false⟩] r dst [] fun lane value =>
      ∃ exact, decode exact = fmaExpected (decode (r.vsrc lane a)) (decode (r.vsrc lane b))
        (decode (r.vsrc lane c)) ∧ Saturated exact value

/-- The magnitude of a value. -/
def magnitudeValue : Value → Value
  | .nan => .nan
  | .inf _ => .inf false
  | .finite _ magnitude => .finite false magnitude

/-- `neg.f32` and `abs.f32`. -/
def FloatSignExpected : Prop :=
  ∀ (dst : Nat) (a : VSrc) (r : Regs),
    FloatResult [.vop2 .xor dst (.scalar (.lit 0x80000000)) a] r dst []
        (fun lane value => decode value = opposite (decode (r.vsrc lane a))) ∧
      FloatResult [.vop2 .and dst (.scalar (.lit 0x7fffffff)) a] r dst []
        fun lane value => decode value = magnitudeValue (decode (r.vsrc lane a))

/-- `ex2`, `lg2`, `rcp.approx.f32`, `sqrt` and `rsqrt.approx.f32` for normal operands, under the accuracy that the ISA documents.
Only the square roots and the reciprocal for integers need the premises about them. -/
def FloatApproxExpected : Prop :=
  ∀ (target : Target), Approximate (device target) →
    ∀ (op : ApproxOp) (dst : Nat) (a : VSrc) (r : Regs),
    FloatResult [.approx target op dst a] r dst [] fun lane value =>
      ∀ x, NormalValue (r.vsrc lane a) x → match op with
        | .exp => WithinUlp ((2 : ℝ) ^ (x : ℝ)) value
        | .log => 0 < x → x ≠ 1 → WithinUlp (Real.logb 2 x) value
        | .rcp => WithinUlp (1 / (x : ℝ)) value
        | .sqrt => ApproximateRoot (device target) → 0 < x → WithinUlp (Real.sqrt (x : ℝ)) value
        | .rsq => ApproximateRoot (device target) → 0 < x → WithinUlp (1 / Real.sqrt (x : ℝ)) value
        | .rcpIflag => ApproximateInteger (device target) → WithinUlp (1 / (x : ℝ)) value

/-! ### bf16 -/

/-- `fma.f32.bf16`: both factors are widened exactly and the sum is rounded once. The same sequence serves
gfx942, which has no bf16 conversion. -/
def fmaMix (target : Target) (dst temp : Nat) (a b c : VSrc) : List Instr :=
  [.vop2 .lshlrev temp (.scalar (.lit 16)) a, .vop2 .lshlrev (temp + 1) (.scalar (.lit 16)) b,
    .fop3 target .fma dst ⟨.vgpr temp, false⟩ ⟨.vgpr (temp + 1), false⟩ ⟨c, false⟩]

def FloatFmaMixExpected : Prop :=
  ∀ (target : Target) (dst temp : Nat) (a b c : VSrc) (r : Regs), b ≠ .vgpr temp → c ≠ .vgpr temp → c ≠ .vgpr (temp + 1) →
    FloatResult (fmaMix target dst temp a b c) r dst [temp, temp + 1] fun lane value =>
      decode value = fmaExpected (decodeBf16 ((r.vsrc lane a).extractLsb' 0 16))
        (decodeBf16 ((r.vsrc lane b).extractLsb' 0 16)) (decode (r.vsrc lane c))

/-- `half` is `word` rounded once to bf16. -/
def RoundsToBf16 (word : Word) (half : Half) : Prop :=
  match decode word with
  | .nan => decodeBf16 half = .nan
  | .inf negative => decodeBf16 half = .inf negative
  | .finite negative magnitude =>
    let exact := F32.signed negative magnitude
    (F32.FitsBf16 exact →
      decodeBf16 half = .finite negative |Spec.Numerics.FloatFormat.bf16.round exact|) ∧
    (¬F32.FitsBf16 exact → decodeBf16 half = .inf negative)

/-- `cvt.rn.bf16x2.f32 dst, a, b` on gfx950: `a` goes to the upper half, so the operands are exchanged. -/
def FloatPackBf16Expected : Prop :=
  ∀ (target : Target) (dst : Nat) (a b : VSrc) (r : Regs),
    FloatResult [.vop2 (.cvtPkBf16 target) dst b a] r dst [] fun lane value =>
      RoundsToBf16 (r.vsrc lane a) (value.extractLsb' 16 16) ∧
        RoundsToBf16 (r.vsrc lane b) (value.extractLsb' 0 16)

/-- `cvt.f32.bf16`, exact. -/
def FloatWidenBf16Expected : Prop :=
  ∀ (dst : Nat) (a : VSrc) (r : Regs),
    FloatResult [.vop2 .lshlrev dst (.scalar (.lit 16)) a] r dst [] fun lane value =>
      decode value = decodeBf16 ((r.vsrc lane a).extractLsb' 0 16)

/-! ### Comparison -/

inductive FloatCompare | eq | ne | lt | le | gt | ge | num | nan
  deriving DecidableEq, Repr

def FloatCompare.holds (compare : FloatCompare) (p q : WithBot (WithTop ℚ)) : Bool :=
  match compare with
  | .eq => decide (p = q)
  | .ne => decide (p ≠ q)
  | .lt => decide (p < q)
  | .le => decide (p ≤ q)
  | .gt => decide (q < p)
  | .ge => decide (q ≤ p)
  | .num => true
  | .nan => false

/-- With a NaN operand the unordered forms are true and the ordered ones false. -/
def FloatCompare.result (compare : FloatCompare) (unordered : Bool) (a b : Word) : Bool :=
  match order (decode a), order (decode b) with
  | some p, some q => compare.holds p q
  | _, _ => unordered

def FloatCompare.opposite : FloatCompare → FloatCompare
  | .eq => .ne
  | .ne => .eq
  | .lt => .ge
  | .le => .gt
  | .gt => .le
  | .ge => .lt
  | .num => .nan
  | .nan => .num

/-- Two of the masks greater, less, equal, unordered, ordered and false whose union is the comparison of
two numbers. -/
def FloatCompare.masks : FloatCompare → Nat × Nat
  | .eq => (2, 2)
  | .ne => (0, 1)
  | .lt => (1, 1)
  | .le => (1, 2)
  | .gt => (0, 0)
  | .ge => (0, 2)
  | .num => (4, 4)
  | .nan => (5, 5)

def FloatCompare.code (compare : FloatCompare) (unordered : Bool) : Code :=
  { steps := [.cmp .gtF32 (.src 0) (.src 1), .cmp .gtF32 (.src 1) (.src 0), .cmp .eqF32 (.src 0) (.src 1),
      .cmp .unordF32 (.src 0) (.src 1), .cmp .ordF32 (.src 0) (.src 1), .maskAnd (.tmp 0) (.tmp 1),
      .mask .or (.tmp compare.masks.1) (.tmp compare.masks.2), .mask .or (.tmp 6) (.tmp (if unordered then 3 else 5)),
      .mask .or (.tmp compare.opposite.masks.1) (.tmp compare.opposite.masks.2),
      .mask .or (.tmp 8) (.tmp (if unordered then 5 else 3))]
    masks := [7, 9] }

/-- `setp.cmp.f32 p|q`: `q` is the negation of `p`, also for NaN. -/
def FloatPredicateExpected : Prop :=
  ∀ (compare : FloatCompare) (unordered : Bool),
    Implements (compare.code unordered) [.w32, .w32] 0 [] fun operands _ =>
      match operands with
      | [a, b] =>
        let holds := compare.result unordered (BitVec.ofNat 32 a) (BitVec.ofNat 32 b)
        some ([], [holds, !holds])
      | _ => none

/-! ### Conversions between floats and integers -/

/-- The rounding modes `.rni`, `.rzi`, `.rmi` and `.rpi`. -/
inductive IntegerRound | nearest | zero | down | up
  deriving DecidableEq, Repr

def IntegerRound.opcode : IntegerRound → FOp1
  | .nearest => .rndne
  | .zero => .trunc
  | .down => .floor
  | .up => .ceil

/-- `z` is the integer to which the mode takes `x`. The nearest one is even when two are equally near. -/
def IntegerRound.Takes (mode : IntegerRound) (x : ℚ) (z : ℤ) : Prop :=
  match mode with
  | .nearest => |x - z| ≤ 1 / 2 ∧ (|x - z| = 1 / 2 → z % 2 = 0)
  | .zero => |(z : ℚ)| ≤ |x| ∧ |x| < |(z : ℚ)| + 1 ∧ 0 ≤ x * z
  | .down => (z : ℚ) ≤ x ∧ x < z + 1
  | .up => x ≤ z ∧ (z : ℚ) < x + 1

/-- `cvt{.rni|.rzi|.rmi|.rpi}.f32.f32`: an integral value, exact. -/
def FloatIntegralExpected : Prop :=
  ∀ (target : Target) (mode : IntegerRound) (dst : Nat) (a : VSrc) (r : Regs),
    FloatResult [.fop1 target mode.opcode dst ⟨a, false⟩] r dst [] fun lane value =>
      (∀ x, F32.number? (r.vsrc lane a) = some x → ∃ z : ℤ, mode.Takes x z ∧ F32.number? value = some (z : ℚ)) ∧
      (∀ negative, decode (r.vsrc lane a) = .inf negative → decode value = .inf negative) ∧
      (decode (r.vsrc lane a) = .nan → decode value = .nan)

def integerFromFloat (target : Target) (mode : IntegerRound) (signed : Bool) (dst : Nat) (a : VSrc) :
    List Instr :=
  [.fop1 target mode.opcode dst ⟨a, false⟩,
    .fop1 target (if signed then .cvtI32F32 else .cvtU32F32) dst ⟨.vgpr dst, false⟩]

/-- `cvt{.rni|.rzi|.rmi|.rpi}.{s32|u32}.f32`: the integer of the mode, clamped to the type. A NaN gives
0, where PTX leaves `PtxSem` undefined. -/
def FloatToIntegerExpected : Prop :=
  ∀ (target : Target) (mode : IntegerRound) (signed : Bool) (dst : Nat) (a : VSrc) (r : Regs),
    let low : ℤ := if signed then -2 ^ 31 else 0
    let high : ℤ := if signed then 2 ^ 31 - 1 else 2 ^ 32 - 1
    FloatResult (integerFromFloat target mode signed dst a) r dst [] fun lane value =>
      (∀ x, F32.number? (r.vsrc lane a) = some x →
        ∃ z : ℤ, mode.Takes x z ∧ value = BitVec.ofInt 32 (max low (min high z))) ∧
      (∀ negative, decode (r.vsrc lane a) = .inf negative →
        value = BitVec.ofInt 32 (if negative then low else high)) ∧
      (decode (r.vsrc lane a) = .nan → value = 0)

/-- `cvt.rn.f32.{s32|u32}`: the integer rounded once to nearest even. Every 32-bit integer is in range. -/
def IntegerToFloatExpected : Prop :=
  ∀ (target : Target) (signed : Bool) (dst : Nat) (a : VSrc) (r : Regs),
    FloatResult [.fop1 target (if signed then .cvtF32I32 else .cvtF32U32) dst ⟨a, false⟩] r dst []
      fun lane value =>
        let exact : ℤ := if signed then (r.vsrc lane a).toInt else (r.vsrc lane a).toNat
        F32.number? value = some (Spec.Numerics.FloatFormat.fp32.round (exact : ℚ))

/-! ### Integer conversions -/

/-- `cvt` between integer types: the source is read by its type and reduced to the width of the result. -/
def convertInteger (source : IntType) (result : RegWidth) : Code :=
  let low : Step := match source.width with
    | .w16 => if source.signed then .op3 .bfeI32 (.src 0) (.lit 0) (.lit 16) else .op2 .and (.lit 0xffff) (.src 0)
    | _ => .op1 .mov (.src 0)
  let high : Step := match source.width with
    | .w64 => .op1 .mov (.src 1)
    | _ => if source.signed then .op2 .ashrrev (.lit 31) (.tmp 0) else .op1 .mov (.lit 0)
  match result with
  | .w64 => { steps := [low, high], words := [.tmp 0, .tmp 1] }
  | _ => { steps := [low], words := [.tmp 0] }

def ConvertIntegerExpected : Prop :=
  ∀ (source : IntType) (result : RegWidth),
    Implements (convertInteger source result) [source.width] 0 [result] fun operands _ =>
      match operands with
      | [a] => some ([result.wrap (source.read a)], [])
      | _ => none

end AMDGPU.Lowering.Rows
