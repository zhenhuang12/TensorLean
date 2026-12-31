import AMDGPU.Reconstruct.Numerics.StandardModelSpec
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
Expected propagation of operand errors through an operation. `left`, `right` and `addend` are exact,
the names with `'` are the values held by registers. The last statements apply this to `F32.add`,
`F32.mul` and `F32.fma` on registers that only approximate the exact operands.
-/

namespace AMDGPU.Reconstruct.Numerics

/-- Sum, difference, product, quotient, maximum, minimum, negation, absolute value and fused
multiply-add, by the errors of their operands. -/
def OperandErrorExpected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    (left right addend left' right' addend' : 𝕜),
    |(left' + right') - (left + right)| ≤ |left' - left| + |right' - right| ∧
    |(left' - right') - (left - right)| ≤ |left' - left| + |right' - right| ∧
    |left' * right' - left * right| ≤
      |right| * |left' - left| + |left| * |right' - right| + |left' - left| * |right' - right| ∧
    (right ≠ 0 → right' ≠ 0 → |left' / right' - left / right| ≤
      (|right| * |left' - left| + |left| * |right' - right|) / (|right'| * |right|)) ∧
    |max left' right' - max left right| ≤ max |left' - left| |right' - right| ∧
    |min left' right' - min left right| ≤ max |left' - left| |right' - right| ∧
    |(-left') - (-left)| = |left' - left| ∧
    |(|left'| - |left|)| ≤ |left' - left| ∧
    |(left' * right' + addend') - (left * right + addend)| ≤
      |right| * |left' - left| + |left| * |right' - right| + |left' - left| * |right' - right| +
        |addend' - addend|

/-- Relative errors of a product compose. -/
def ProductRelativeExpected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    (left right left' right' relLeft relRight : 𝕜), 0 ≤ relLeft →
    |left' - left| ≤ relLeft * |left| → |right' - right| ≤ relRight * |right| →
    |left' * right' - left * right| ≤ (relLeft + relRight + relLeft * relRight) * |left * right|

/-- A sum of operands of one sign keeps the larger relative error. One that may cancel is bounded
by the operands' magnitudes. -/
def SumRelativeExpected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    (left right left' right' relLeft relRight absLeft absRight : 𝕜),
    |left' - left| ≤ relLeft * |left| + absLeft → |right' - right| ≤ relRight * |right| + absRight →
    (0 ≤ left * right → |(left' + right') - (left + right)| ≤
      max relLeft relRight * |left + right| + (absLeft + absRight)) ∧
    |(left' + right') - (left + right)| ≤
      relLeft * |left| + relRight * |right| + (absLeft + absRight)

/-- An operand error followed by one rounding. -/
def CarriedRoundingExpected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    (exact unrounded rounded rel absErr unit eta : 𝕜), 0 ≤ unit →
    |unrounded - exact| ≤ rel * |exact| + absErr →
    |rounded - unrounded| ≤ unit * |unrounded| + eta →
    |rounded - exact| ≤ (rel + unit + unit * rel) * |exact| + (absErr * (1 + unit) + eta)

/-- An absolute error of the exponent is a relative error of `2 ^ x`. -/
def ExponentialErrorExpected : Prop :=
  (∀ d : ℝ, |Real.exp d - 1| ≤ Real.exp |d| - 1) ∧
  ∀ exact exact' : ℝ,
    |Real.exp (exact' * Real.log 2) - Real.exp (exact * Real.log 2)| ≤
      Real.exp (exact * Real.log 2) * (Real.exp (|exact' - exact| * Real.log 2) - 1)

/-- The operations on registers that approximate `x`, `y` and `z` within `ea`, `eb` and `ec`. -/
def RegisterOperandErrorExpected : Prop :=
  ∀ (target : Target) (a b c : Word) (x y z x' y' z' ea eb ec : ℚ),
    F32.number? a = some x' → F32.number? b = some y' → F32.number? c = some z' →
    |x' - x| ≤ ea → |y' - y| ≤ eb → |z' - z| ≤ ec →
    (F32.NoOverflow (x' + y') → ∃ r, F32.number? (F32.add target a b) = some r ∧
      |r - (x + y)| ≤ unit32 * |x + y| + (1 + unit32) * (ea + eb)) ∧
    (F32.NoOverflow (x' * y') → ∃ r, F32.number? (F32.mul target a b) = some r ∧
      |r - x * y| ≤ unit32 * |x * y| + (1 + unit32) * (|y| * ea + |x| * eb + ea * eb) + eta32) ∧
    (F32.NoOverflow (x' * y' + z') → ∃ r, F32.number? (F32.fma target a b c) = some r ∧
      |r - (x * y + z)| ≤ unit32 * |x * y + z| +
        (1 + unit32) * (|y| * ea + |x| * eb + ea * eb + ec) + eta32)

end AMDGPU.Reconstruct.Numerics
