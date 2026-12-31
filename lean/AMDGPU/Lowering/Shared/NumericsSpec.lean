import AMDGPU.Semantics.FloatFormat
import Spec.Numerics.FloatFormat
import Spec.Numerics.Quant
import Spec.Numerics.InputRange
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Rat.Floor

/-!
Expected behaviour of the shared numerics, written from PyTorch, OCP MX and the AMD ISA
manuals, without importing any proof. `ℚ` is the evaluation type and `𝕜` any ordered field.
-/

namespace AMDGPU.Shared

open Spec.Numerics

/-! ### Round.lean -/

/-- `torch.round`: a nearest integer, the even one at a tie. This fixes a unique integer. -/
def RoundEvenExpected : Prop :=
  ∀ (x : ℚ) (n : ℤ), roundEven x = n ↔
    |x - n| ≤ 1 / 2 ∧ (|x - n| = 1 / 2 → n % 2 = 0)

/-- Rounding half away from zero is a different function. -/
def RoundEvenRejectsHalfAway : Prop :=
  roundEven (5 / 2 : ℚ) ≠ 3 ∧ roundEven (-5 / 2 : ℚ) ≠ -3

/-- The spacing is a power of two, constant below the smallest normal exponent. -/
def UlpExpected : Prop :=
  ∀ (p : ℕ) (emin : ℤ) (x : ℚ),
    ulp p emin x = 2 ^ (max (Int.log 2 |x|) emin - ((p : ℤ) - 1)) ∧ 0 < ulp p emin x ∧
    (Int.log 2 |x| ≤ emin → ulp p emin x = 2 ^ (emin - ((p : ℤ) - 1)))

/-- The result is a multiple of the spacing, at most half a spacing away, even at a tie. -/
def RoundToExpected : Prop :=
  ∀ (p : ℕ) (emin : ℤ) (x : ℚ), ∃ n : ℤ,
    roundTo p emin x = ulp p emin x * n ∧
    |x - roundTo p emin x| ≤ ulp p emin x / 2 ∧
    (|x - roundTo p emin x| = ulp p emin x / 2 → n % 2 = 0)

/-- Saturation stays in range, keeps values already in range and clamps the others. -/
def SaturateExpected : Prop :=
  ∀ (b x : ℚ), 0 ≤ b →
    |saturate b x| ≤ b ∧ (|x| ≤ b → saturate b x = x) ∧
    (b < x → saturate b x = b) ∧ (x < -b → saturate b x = -b)

/-! ### FloatFormat.lean -/

/-- The range of a format: smallest normal, smallest subnormal and largest finite value. -/
structure Range (F : FloatFormat) (normal subnormal largest : ℚ) : Prop where
  normal : (2 : ℚ) ^ F.emin = normal
  subnormal : (2 : ℚ) ^ (F.emin - F.mbits) = subnormal
  largest : F.maxFinite = largest

/-- The formats that do not depend on the target. -/
def CommonFormatsExpected : Prop :=
  Range .fp32 (2 ^ (-126 : ℤ)) (2 ^ (-149 : ℤ)) ((2 ^ 24 - 1) * 2 ^ 104) ∧
  Range .bf16 (2 ^ (-126 : ℤ)) (2 ^ (-133 : ℤ)) (255 * 2 ^ 120) ∧
  Range .fp16 (2 ^ (-14 : ℤ)) (2 ^ (-24 : ℤ)) 65504 ∧
  Range .e2m1 1 (1 / 2) 6

/-- gfx950, CDNA 4 ISA table 30. FP8 has no infinity, BF8 has. -/
def Gfx950Fp8Expected : Prop :=
  Range (Target.fp8 .gfx950) (2 ^ (-6 : ℤ)) (2 ^ (-9 : ℤ)) 448 ∧
  (Target.fp8 .gfx950).nonFinite = .fn ∧
  Range (Target.bf8 .gfx950) (2 ^ (-14 : ℤ)) (2 ^ (-16 : ℤ)) 57344 ∧
  (Target.bf8 .gfx950).nonFinite = .ieee

/-- gfx942, CDNA 3 ISA table 30. The only non-finite code of either format is `0x80`. -/
def Gfx942Fp8Expected : Prop :=
  Range (Target.fp8 .gfx942) (2 ^ (-7 : ℤ)) (2 ^ (-10 : ℤ)) 240 ∧
  (Target.fp8 .gfx942).nonFinite = .fnuz ∧
  Range (Target.bf8 .gfx942) (2 ^ (-15 : ℤ)) (2 ^ (-17 : ℤ)) 57344 ∧
  (Target.bf8 .gfx942).nonFinite = .fnuz

/-- The formats AMD kernels bind, by the names a binding uses. All names differ. -/
def FormatNamesExpected : Prop :=
  [.fp32, .bf16, .fp16, .e5m2, .e4m3fn, .e4m3fnuz, .e2m1, e5m2fnuz].map formatName =
    ["fp32", "bf16", "fp16", "e5m2", "e4m3fn", "e4m3fnuz", "e2m1", "e5m2fnuz"]

/-- The PTX side's name cannot tell gfx942's BF8 from OCP's E5M2. -/
def SharedNameConflates : Prop :=
  e5m2fnuz ≠ .e5m2 ∧ FloatFormat.name e5m2fnuz = FloatFormat.name .e5m2

/-- `round` and `roundSat` are the format's rounding, without and with saturation. -/
def FormatRoundExpected : Prop :=
  ∀ (F : FloatFormat) (x : ℚ),
    F.p = F.mbits + 1 ∧ F.round x = roundTo (F.mbits + 1) (1 - F.bias) x ∧
    F.roundSat x = saturate F.maxFinite (roundTo (F.mbits + 1) (1 - F.bias) x)

/-- The default element format of a buffer is `fp32`. -/
def DefaultFormatExpected : Prop := (default : FloatFormat) = .fp32

/-! ### Quant.lean and InputRange.lean -/

/-- MX `ROUND_UP`: the least power of two bringing the block maximum within `qmax`. -/
def ScaleUpExpected : Prop :=
  ∀ (qmax amax : ℚ), 0 < qmax → 0 < amax → ∀ e : ℤ,
    pow2ScaleUp qmax amax ≤ e ↔ amax / 2 ^ e ≤ qmax

/-- MX `ROUND_DOWN`: the greatest power of two keeping the block maximum at `q` or above. -/
def ScaleDownExpected : Prop :=
  ∀ (q amax : ℚ), 0 < q → 0 < amax → ∀ e : ℤ,
    e ≤ pow2ScaleDown q amax ↔ q ≤ amax / 2 ^ e

/-- Values are divided by the scale, rounded, then saturated. -/
def QuantizeExpected : Prop :=
  ∀ (F : FloatFormat) (s x : ℚ),
    quantize F s x = saturate F.maxFinite (roundTo (F.mbits + 1) (1 - F.bias) (x / s))

/-- `ROUND_UP` never saturates before rounding: every scaled value is within `qmax`. -/
def ScaleUpCovers : Prop :=
  ∀ (qmax amax x : ℚ), 0 < qmax → 0 < amax → |x| ≤ amax →
    |x / 2 ^ pow2ScaleUp qmax amax| ≤ qmax

/-- `ROUND_DOWN` with 4 as the largest power of two of E2M1 may leave 7, above its maximum 6. -/
def ScaleDownMayExceed : Prop :=
  FloatFormat.e2m1.maxFinite < (7 : ℚ) / 2 ^ pow2ScaleDown (4 : ℚ) 7

/-- `torch.randn` inputs are taken within six standard deviations. -/
def SigmaRangeExpected : Prop := (sigmaRange : ℚ) = 6

end AMDGPU.Shared
