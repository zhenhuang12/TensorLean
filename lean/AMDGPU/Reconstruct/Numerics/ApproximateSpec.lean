import AMDGPU.Semantics.Accuracy
import AMDGPU.Reconstruct.Numerics.StandardModelSpec

/-!
What the documented accuracy of `V_EXP_F32`, `V_LOG_F32` and `V_RCP_F32` gives as an error bound.
`AMDGPU.Approximate` states the documentation as a hypothesis about the device, and every statement
here about an instruction takes it as a premise.

The manual does not say whether "1 ULP" is counted from the exact result or from the correctly
rounded one. `Approximate` takes the exact result. `UlpCountExpected` bounds the other reading.
-/

namespace AMDGPU.Reconstruct.Numerics

open Spec.Numerics

/-- One unit in the last place of binary32, relative. -/
noncomputable def ulpRelative : ℝ := 2 ^ (-23 : ℤ)

/-- The smallest normal binary32 value, which flushing a result can lose. -/
noncomputable def flushAbsolute : ℝ := 2 ^ (-126 : ℤ)

/-- A result within 1 ULP is a number unless the exact value rounds past the largest finite one. It
has a relative error, and an absolute error only where the exact value is below the normal range.
An exact zero is left out, because `AMDGPU.ulp` has no meaningful spacing there. -/
def WithinUlpExpected : Prop :=
  ∀ (exact : ℝ) (bits : Word), WithinUlp exact bits → exact ≠ 0 →
    |exact| < 2 ^ (128 : ℤ) - 2 ^ (104 : ℤ) →
    ∃ r, F32.number? bits = some r ∧
      |(r : ℝ) - exact| ≤ ulpRelative * |exact| + flushAbsolute ∧
      (flushAbsolute ≤ |exact| → |(r : ℝ) - exact| ≤ ulpRelative * |exact|)

/-- `V_EXP_F32` on every finite operand, denormals included, where `2 ^ x` does not overflow. -/
def ExpExpected : Prop :=
  ∀ device, Approximate device → ∀ (bits : Word) (x : ℚ), F32.number? bits = some x →
    (2 : ℝ) ^ (x : ℝ) < 2 ^ (128 : ℤ) - 2 ^ (104 : ℤ) →
    ∃ r, F32.number? (device.exp2 bits) = some r ∧
      |(r : ℝ) - 2 ^ (x : ℝ)| ≤ ulpRelative * 2 ^ (x : ℝ) + flushAbsolute

/-- `V_LOG_F32` on every positive normal operand. A zero or denormal operand gives `-∞`, and a
negative normal one NaN. -/
def LogExpected : Prop :=
  ∀ device, Approximate device → ∀ (bits : Word) (x : ℚ), F32.number? bits = some x →
    (2 ^ (-126 : ℤ) ≤ x → ∃ r, F32.number? (device.log2 bits) = some r ∧
      |(r : ℝ) - Real.logb 2 x| ≤ ulpRelative * |Real.logb 2 x| + flushAbsolute) ∧
    (|x| < 2 ^ (-126 : ℤ) → F32.decode (device.log2 bits) = .inf true) ∧
    (x ≤ -2 ^ (-126 : ℤ) → F32.decode (device.log2 bits) = .nan)

/-- `V_RCP_F32` on every normal operand whose reciprocal is finite. A zero or denormal operand
gives the infinity of its sign. -/
def RcpExpected : Prop :=
  ∀ device, Approximate device → ∀ (bits : Word) (x : ℚ), F32.number? bits = some x →
    (2 ^ (-126 : ℤ) ≤ |x| → ∃ r, F32.number? (device.recip bits) = some r ∧
      |(r : ℝ) - 1 / x| ≤ ulpRelative * |1 / (x : ℝ)| + flushAbsolute ∧
      (|x| ≤ 2 ^ (126 : ℤ) → |(r : ℝ) - 1 / x| ≤ ulpRelative * |1 / (x : ℝ)|)) ∧
    (|x| < 2 ^ (-126 : ℤ) → F32.decode (device.recip bits) = .inf (bits.getLsbD 31))

/-- Infinite operands, as listed in the manual. -/
def InfiniteOperandsExpected : Prop :=
  ∀ device, Approximate device →
    F32.decode (device.exp2 0xff800000) = .finite false 0 ∧
    F32.decode (device.exp2 0x7f800000) = .inf false ∧
    F32.decode (device.log2 0xff800000) = .nan ∧
    F32.decode (device.log2 0x7f800000) = .inf false ∧
    F32.decode (device.recip 0xff800000) = .finite true 0 ∧
    F32.decode (device.recip 0x7f800000) = .finite false 0

/-! ### Units counted from the correctly rounded result -/

/-- `y` is at most `k` spacings from `exact` rounded to nearest. -/
def WithinUlps {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
    (F : FloatFormat) (k exact y : 𝕜) : Prop :=
  |y - F.round exact| ≤ k * Spec.Numerics.ulp F.p F.emin (Max.max |y| |F.round exact|)

def ulpsRelative (F : FloatFormat) (k : ℚ) : ℚ :=
  k * 2 ^ (1 - (F.p : ℤ)) * (1 + 2 ^ (-(F.p : ℤ))) / (1 - k * 2 ^ (1 - (F.p : ℤ))) + 2 ^ (-(F.p : ℤ))

def ulpsAbsolute (F : FloatFormat) (k : ℚ) : ℚ :=
  (k * 2 ^ (1 - (F.p : ℤ)) * 2 ^ (F.emin - F.p) + k * 2 ^ (F.emin - F.p + 1)) /
    (1 - k * 2 ^ (1 - (F.p : ℤ))) + 2 ^ (F.emin - F.p)

/-- Any count of units in any format as a relative and an absolute error. -/
def UlpCountExpected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
    (F : FloatFormat) (k : ℚ), 0 ≤ k → k * 2 ^ (1 - (F.p : ℤ)) < 1 →
    ∀ exact y : 𝕜, WithinUlps F (k : 𝕜) exact y →
      |y - exact| ≤ (ulpsRelative F k : 𝕜) * |exact| + (ulpsAbsolute F k : 𝕜)

end AMDGPU.Reconstruct.Numerics
