import AMDGPU.Semantics.FloatArithSpec
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
Expected error bounds of rounding. The first part is stated for `Spec.Numerics` rounding over any
ordered field, `ℝ` included. The second part is about registers: the numbers that `F32.add`,
`F32.mul` and `F32.fma` leave behind differ from the exact result by a relative term
`2 ^ (-24)` and, where the product can underflow, an absolute term `2 ^ (-150)`.

`MODE.FP_ROUND` selects among nearest-even, up, down and toward zero (CDNA 3 and CDNA 4 ISA, "MODE
register"). `AMDGPU.F32` has the first one only. The other three are bounded here as functions on
the same grid.
-/

namespace AMDGPU.Reconstruct.Numerics

open Spec.Numerics

/-- The rounding of `MODE.FP_ROUND`. -/
inductive RoundMode where
  | nearestEven | up | down | towardZero
  deriving DecidableEq, Repr

section
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]

/-- The largest grid value at most `x`. -/
def roundDown (p : ℕ) (emin : ℤ) (x : 𝕜) : 𝕜 := ulp p emin x * ⌊x / ulp p emin x⌋

/-- The smallest grid value at least `x`. -/
def roundUp (p : ℕ) (emin : ℤ) (x : 𝕜) : 𝕜 := ulp p emin x * ⌈x / ulp p emin x⌉

def RoundMode.round (mode : RoundMode) (p : ℕ) (emin : ℤ) (x : 𝕜) : 𝕜 :=
  match mode with
  | .nearestEven => roundTo p emin x
  | .up => roundUp p emin x
  | .down => roundDown p emin x
  | .towardZero => if 0 ≤ x then roundDown p emin x else roundUp p emin x

end

/-- Rounding to nearest: half a spacing, which is `2 ^ (-p)` of a normal value and half the
smallest subnormal below the normal range. Zero is kept. -/
def NearestErrorExpected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
    (p : ℕ) (emin : ℤ) (x : 𝕜),
    |(roundEven x : 𝕜) - x| ≤ 1 / 2 ∧ 0 < ulp p emin x ∧ roundTo p emin (0 : 𝕜) = 0 ∧
    |roundTo p emin x - x| ≤ ulp p emin x / 2 ∧
    (2 ^ emin ≤ |x| → |roundTo p emin x - x| ≤ 2 ^ (-(p : ℤ)) * |x|) ∧
    (|x| < 2 ^ emin → |roundTo p emin x - x| ≤ 2 ^ (emin - p)) ∧
    |roundTo p emin x - x| ≤ 2 ^ (-(p : ℤ)) * |x| + 2 ^ (emin - p)

/-- The standard model of a format. -/
def FormatErrorExpected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
    (F : FloatFormat) (x : 𝕜),
    |F.round x - x| ≤ 2 ^ (-(F.p : ℤ)) * |x| + 2 ^ (F.emin - F.p)

/-- Each directed mode rounds to the side its name says. -/
def DirectedSideExpected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
    (p : ℕ) (emin : ℤ) (x : 𝕜),
    RoundMode.down.round p emin x ≤ x ∧ x ≤ RoundMode.up.round p emin x ∧
    |RoundMode.towardZero.round p emin x| ≤ |x|

/-- Every mode, directed ones included, keeps zero, moves a value by at most one spacing, and has
the standard model with twice the unit of rounding to nearest. -/
def AnyModeErrorExpected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
    (mode : RoundMode) (p : ℕ) (emin : ℤ) (x : 𝕜),
    mode.round p emin (0 : 𝕜) = 0 ∧ |mode.round p emin x - x| ≤ ulp p emin x ∧
    |mode.round p emin x - x| ≤ 2 ^ (1 - (p : ℤ)) * |x| + 2 ^ (emin - p + 1)

/-- Any map within one spacing that keeps zero has that model. -/
def WithinSpacingExpected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
    (p : ℕ) (emin : ℤ) (x rounded : 𝕜), |rounded - x| ≤ ulp p emin x → (x = 0 → rounded = 0) →
    |rounded - x| ≤ 2 ^ (1 - (p : ℤ)) * |x| + 2 ^ (emin - p + 1)

/-- Below `n + 1/2` spacings the rounded value is within `n` spacings. -/
def SpacingCountExpected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
    (p : ℕ) (emin : ℤ) (x : 𝕜) (n : ℤ), |x| < (n + 1 / 2) * ulp p emin x →
    |roundTo p emin x| ≤ n * ulp p emin x

/-- Below the overflow threshold of a format the rounded value is finite. -/
def FormatRangeExpected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
    (F : FloatFormat), F.emin ≤ F.emax → (F.nonFinite = .fn → 1 ≤ F.mbits) →
    ∀ x : 𝕜, |x| < F.maxFinite + 2 ^ (F.emax - F.p) → |F.round x| ≤ F.maxFinite

/-- The same for a value known by its distance to a bounded exact one. -/
def FormatMarginExpected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
    (F : FloatFormat), F.emin ≤ F.emax → (F.nonFinite = .fn → 1 ≤ F.mbits) →
    ∀ exact unrounded bound rel absErr : 𝕜, 0 ≤ rel → |exact| ≤ bound →
    |unrounded - exact| ≤ rel * |exact| + absErr →
    bound + rel * bound + absErr < F.maxFinite + 2 ^ (F.emax - F.p) →
    |F.round unrounded| ≤ F.maxFinite

/-! ### Register values -/

/-- Half a unit in the last place of binary32. -/
def unit32 : ℚ := 2 ^ (-24 : ℤ)

/-- Half the smallest subnormal of binary32. -/
def eta32 : ℚ := 2 ^ (-150 : ℤ)

/-- For finite operands without overflow each operation returns a number within the model. A sum
of two binary32 numbers is exact below the normal range, so it has no absolute term. -/
def OperationErrorExpected : Prop :=
  ∀ (target : Target) (a b c : Word) (x y z : ℚ),
    F32.number? a = some x → F32.number? b = some y → F32.number? c = some z →
    (F32.NoOverflow (x + y) → ∃ r, F32.number? (F32.add target a b) = some r ∧
      |r - (x + y)| ≤ unit32 * |x + y|) ∧
    (F32.NoOverflow (x * y) → ∃ r, F32.number? (F32.mul target a b) = some r ∧
      |r - x * y| ≤ unit32 * |x * y| + eta32) ∧
    (F32.NoOverflow (x * y + z) → ∃ r, F32.number? (F32.fma target a b c) = some r ∧
      |r - (x * y + z)| ≤ unit32 * |x * y + z| + eta32)

/-- The numbers in the bounds may be read in `ℝ`. -/
def RealRoundExpected : Prop :=
  ∀ (F : FloatFormat) (q : ℚ), ((F.round q : ℚ) : ℝ) = F.round (q : ℝ)

end AMDGPU.Reconstruct.Numerics
