import AMDGPU.Symbolic.ReadExp
import AMDGPU.Symbolic.ValueEval

/-!
Expected exact values of conversions, roundings to an integer and the steps of a division, and how the bits
that the hardware computes relate to them.
-/

namespace AMDGPU.Symbolic.Contracts

open Spec.Numerics (FloatFormat)

/-- `V_FLOOR_F32`, `V_CEIL_F32`, `V_TRUNC_F32` and `V_RNDNE_F32` give the exact integer of every number, and
pass NaN and the infinities. -/
def IntegralExpected : Prop := ∀ (target : AMDGPU.Target) (a : Word),
  Exact.ofBits (FOp1.floor.eval target a) = (Exact.ofBits a).integral Int.floor ∧
  Exact.ofBits (FOp1.ceil.eval target a) = (Exact.ofBits a).integral Int.ceil ∧
  Exact.ofBits (FOp1.trunc.eval target a) = (Exact.ofBits a).integral Exact.truncate ∧
  Exact.ofBits (FOp1.rndne.eval target a) = (Exact.ofBits a).integral Spec.Numerics.roundEven

/-- A term reads these operations as the functions on real numbers. -/
def IntegralReadingExpected : Prop := ∀ (target : AMDGPU.Target) (a : Word) (values : ExactWord) (x : ℝ),
  values.word = .finite x →
    LaneOp.exact (.fop1 target .floor) [(a, values)] = some (.finite (⌊x⌋ : ℤ)) ∧
    LaneOp.exact (.fop1 target .ceil) [(a, values)] = some (.finite (⌈x⌉ : ℤ)) ∧
    LaneOp.exact (.fop1 target .trunc) [(a, values)] = some (.finite ((if x < 0 then ⌈x⌉ else ⌊x⌋) : ℤ)) ∧
    LaneOp.exact (.fop1 target .rndne) [(a, values)] = some (.finite (Spec.Numerics.roundEven x : ℤ))

/-- `V_CVT_I32_F32` and `V_CVT_U32_F32` hold the number without its fraction, limited to the range of the
type. A NaN gives 0 and an infinity the end of the range. -/
def FloatToIntegerExpected : Prop := ∀ (target : AMDGPU.Target) (a : Word),
  let signed := (FOp1.cvtI32F32.eval target a).toInt
  let unsigned := (FOp1.cvtU32F32.eval target a).toNat
  (∀ x : ℝ, Exact.ofBits a = .finite x →
    signed = max (-2 ^ 31) (min (2 ^ 31 - 1) (if x < 0 then ⌈x⌉ else ⌊x⌋)) ∧
    (unsigned : ℤ) = max 0 (min (2 ^ 32 - 1) (if x < 0 then ⌈x⌉ else ⌊x⌋))) ∧
  (Exact.ofBits a = .nan → signed = 0 ∧ unsigned = 0) ∧
  (Exact.ofBits a = .inf false → signed = 2 ^ 31 - 1 ∧ unsigned = 2 ^ 32 - 1) ∧
  (Exact.ofBits a = .inf true → signed = -2 ^ 31 ∧ unsigned = 0)

/-- Widening a binary16 code to binary32 is exact. Narrowing rounds once to the nearest binary16 value, with an
infinity above the largest one, and clears the upper half of the register. -/
def HalfConversionExpected : Prop := ∀ (target : AMDGPU.Target) (a : Word),
  Exact.ofBits (FOp1.cvtF32F16.eval target a) = .ofCode .fp16 (a.extractLsb' 0 16).toNat ∧
  (∃ value : Value, Exact.ofValue value = .ofBits a ∧
    codeValue .fp16 ((FOp1.cvtF16F32.eval target a).extractLsb' 0 16).toNat = match value with
      | .nan => .nan
      | .inf negative => .inf negative
      | .finite negative x => if FloatFormat.fp16.maxFinite < FloatFormat.fp16.round x then .inf negative
          else .finite negative (FloatFormat.fp16.round x)) ∧
  (FOp1.cvtF16F32.eval target a).extractLsb' 16 16 = 0

/-- A binary16 value in a register keeps its exact value until it is widened again. -/
def HalfReadingExpected : Prop := ∀ (env : Env) (target target' : AMDGPU.Target) (a : Reading) (lane : Fin 64),
  let bits := (Op.lanes (.fop1 target .cvtF16F32)).eval env [a.bits]
  let narrow : Reading := ⟨bits, (Op.lanes (.fop1 target .cvtF16F32)).exact env [a]⟩
  ((Op.lanes (.fop1 target' .cvtF32F16)).exact env [narrow] lane).word = (a.exact lane).word

/-- The steps of a division on registers. `V_DIV_SCALE_F32` rounds its exact reading once for all operands.
`V_DIV_FMAS_F32` without scaling does if the sum is not denormal. `V_DIV_FIXUP_F32` gives its exact reading if
the denominator is not zero, the exponents do not put the quotient below the binary32 range and the value to
fix is a number. The manual leaves the remaining cases open. -/
def DivisionStepsExpected : Prop := ∀ (target : AMDGPU.Target) (a b c : Word),
  RoundsTo (.divScale a (F32.divScale target a b c).1 (.ofBits a)) (F32.divScale target a b c).1 ∧
  (F32.isDenormal (F32.fma target a b c) = false →
    RoundsTo (((Exact.ofBits a).mul (.ofBits b)).add (.ofBits c)) (F32.divFmas target false a b c)) ∧
  (Exact.ofBits b ≠ .finite 0 → F32.exponent b ≤ F32.exponent c + 150 → ∀ v, Exact.ofBits a = .finite v →
    Exact.ofBits (F32.divFixup target a b c) = .fixup (.ofBits a) (.ofBits b) (.ofBits c))

/-- The exact reading of the compiled steps of `x / y` is the quotient of the exact operands, for steps that do
not scale. -/
def DivisionReadingExpected : Prop := ∀ (target : AMDGPU.Target) (env : Env) (bits : Id → LaneWord)
    (refs : Id → Fin 64 → ExactWord) (x y : Term) (lane : Fin 64) (n d : ℝ),
  (x.exact env bits refs lane).word = .finite n → (y.exact env bits refs lane).word = .finite d → d ≠ 0 →
  let x' := x.eval env bits lane
  let y' := y.eval env bits lane
  (F32.divScale target y' y' x').1 = y' → F32.divScale target x' y' x' = (x', false) →
    ((Term.quotientTerm target x y).exact env bits refs lane).word = .finite (n / d)

end AMDGPU.Symbolic.Contracts
