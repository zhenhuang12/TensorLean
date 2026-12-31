import AMDGPU.Semantics.FloatOpsSpec
import AMDGPU.Semantics.Accuracy
import AMDGPU.Reconstruct.Numerics.StandardModelSpec

/-!
Expected result of the binary32 division sequence that the compiler emits, as in AITER's `attn_fwd`
(code object capture `89051081…`, offsets `0x3520` to `0x356C`): `v_div_scale` of both operands,
`v_rcp`, one refinement of the reciprocal, two of the quotient (the second inside `v_div_fmas`), and
`v_div_fixup`.
-/

namespace AMDGPU.Reconstruct.Numerics

open Spec.Numerics F32

/-- The registers of the sequence in order, from the two operands. -/
def divisionSequence (target : Target) (numerator denominator : Word) : Word :=
  let scaledDenominator := (divScale target denominator denominator numerator).1
  let estimate := (device target).recip scaledDenominator
  let (scaledNumerator, scaled) := divScale target numerator denominator numerator
  let error := fma target (negate target scaledDenominator) estimate 0x3f800000
  let reciprocal := fma target error estimate estimate
  let quotient := mul target scaledNumerator reciprocal
  let remainder := fma target (negate target scaledDenominator) quotient scaledNumerator
  let refined := fma target remainder reciprocal quotient
  let last := fma target (negate target scaledDenominator) refined scaledNumerator
  divFixup target (divFmas target scaled last reciprocal refined) denominator numerator

/-- Relative error of the sequence: one rounding and a remainder of the refinements. -/
def divisionUnit : ℚ := 2 ^ (-24 : ℤ) + 2 ^ (-42 : ℤ)

/-- For operands that need no scaling and a quotient that stays normal, the sequence is within
`divisionUnit` of the exact quotient. The bounds on `x` and `x / y` keep out the operands for which
`F32.divScale` leaves the decision about scaling to the device. -/
def DivisionErrorExpected : Prop :=
  ∀ target, Approximate (device target) → ∀ (n d : Word) (x y : ℚ),
    number? n = some x → number? d = some y → 2 ^ (-102 : ℤ) ≤ |x| →
    2 ^ (-125 : ℤ) ≤ |y| → |y| ≤ 2 ^ (125 : ℤ) →
    2 ^ (-95 : ℤ) ≤ |x / y| → |x / y| < 2 ^ (95 : ℤ) →
    ∃ r, number? (divisionSequence target n d) = some r ∧ |r - x / y| ≤ divisionUnit * |x / y|

/-- The reciprocal of `attn_fwd`, `1.0 / d`, for a denominator between `2 ^ (-94)` and `2 ^ 95`. -/
def ReciprocalErrorExpected : Prop :=
  ∀ target, Approximate (device target) → ∀ (d : Word) (y : ℚ), number? d = some y →
    2 ^ (-94 : ℤ) ≤ |y| → |y| ≤ 2 ^ (95 : ℤ) →
    ∃ r, number? (divisionSequence target 0x3f800000 d) = some r ∧ |r - 1 / y| ≤ divisionUnit * |1 / y|

/-- NaN, infinite and zero operands give the IEEE quotient on every device, with no accuracy
assumption. -/
def DivisionSpecialExpected : Prop :=
  ∀ (target : Target) (n d : Word) (q : Value),
    specialQuotient (decode n) (decode d) = some q → decode (divisionSequence target n d) = q

end AMDGPU.Reconstruct.Numerics
