import AMDGPU.Reconstruct.Numerics.ApproximateSpec
import AMDGPU.Semantics.Arith

/-!
Expected result of `exp x` as compiled for the attention kernels: `v_mul_f32` by the binary32
constant `0x3fb8aa3b`, close to `log₂ e`, and `v_exp_f32`.
-/

namespace AMDGPU.Reconstruct.Numerics

/-- The binary32 value next to `log₂ e`. -/
def log2e : Word := 0x3fb8aa3b

def exponential (target : Target) (device : Device) (bits : Word) : Word :=
  device.exp2 (F32.mul target bits log2e)

/-- The constant is within `2 ^ (-26)` of `1 / ln 2`, relative. -/
def Log2eExpected : Prop :=
  F32.number? log2e = some (12102203 / 2 ^ 23) ∧
    |12102203 / 2 ^ 23 * Real.log 2 - 1| ≤ (2 : ℝ) ^ (-26 : ℤ)

/-- The error grows with `|x|`, because the rounded exponent is off by a part of itself. Below the
normal range the result can be flushed, which the absolute term covers. -/
def ExponentialExpected : Prop :=
  ∀ target device, Approximate device → ∀ (bits : Word) (x : ℚ), F32.number? bits = some x →
    x ≤ 88 → |x| ≤ 2 ^ (20 : ℕ) →
    ∃ r, F32.number? (exponential target device bits) = some r ∧
      |(r : ℝ) - Real.exp x| ≤ (|(x : ℝ)| + 1) * 2 ^ (-22 : ℤ) * Real.exp x + 2 ^ (-126 : ℤ)

/-- A masked score `-∞` gives weight zero, and NaN stays NaN. -/
def ExponentialSpecialExpected : Prop :=
  ∀ target device, Approximate device → ∀ bits : Word,
    (F32.decode bits = .inf true → F32.decode (exponential target device bits) = .finite false 0) ∧
    (F32.decode bits = .inf false → F32.decode (exponential target device bits) = .inf false) ∧
    (F32.decode bits = .nan → F32.decode (exponential target device bits) = .nan)

end AMDGPU.Reconstruct.Numerics
