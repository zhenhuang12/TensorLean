import Spec.Numerics.Round
import Mathlib.Tactic

/-!
Two numbers round to the same number when no number with one more bit lies between them. An earlier rounding that keeps
the side of each such number is therefore harmless.
-/

namespace AMDGPU.Lowering.Rows

open Spec.Numerics

/-- `x` and `y` lie on the same side of every number of `p + 1` bits. -/
def SameCell (p : ℕ) (emin : ℤ) (x y : ℚ) : Prop :=
  ∀ (n : ℕ) (k : ℤ), n ≤ 2 ^ (p + 1) → emin - p ≤ k →
    ((n : ℚ) * 2 ^ k ≤ x ↔ (n : ℚ) * 2 ^ k ≤ y) ∧ (x ≤ n * 2 ^ k ↔ y ≤ n * 2 ^ k)

theorem same_exponent {p : ℕ} {emin : ℤ} {x y : ℚ} (hx : 0 < x) (hy : 0 < y) (cell : SameCell p emin x y) :
    max (Int.log 2 |x|) emin = max (Int.log 2 |y|) emin := by
  have step (e : ℤ) (low : emin ≤ e) : e ≤ Int.log 2 x ↔ e ≤ Int.log 2 y := by
    rw [← Int.zpow_le_iff_le_log (by norm_num) hx, ← Int.zpow_le_iff_le_log (by norm_num) hy]
    simpa using (cell 1 e Nat.one_le_two_pow (by omega)).1
  rw [abs_of_pos hx, abs_of_pos hy]
  apply le_antisymm
  · rcases le_total (Int.log 2 x) emin with small | large
    · omega
    · have := (step _ large).mp le_rfl
      omega
  · rcases le_total (Int.log 2 y) emin with small | large
    · omega
    · have := (step _ large).mpr le_rfl
      omega

theorem round_cell {p : ℕ} {emin : ℤ} {x y : ℚ} (positive : 0 < p) (hx : 0 < x) (hy : 0 < y) (cell : SameCell p emin x y) :
    roundTo p emin x = roundTo p emin y := by
  have same : ulp p emin x = ulp p emin y := by unfold ulp; rw [same_exponent hx hy cell]
  set e := max (Int.log 2 |x|) emin with exponent
  have spacing : ulp p emin x = 2 * 2 ^ (e - p) := by
    rw [ulp, ← exponent, ← zpow_one_add₀ two_ne_zero]
    congr 1; ring
  have low : emin ≤ e := le_max_right _ _
  have half : (0 : ℚ) < 2 ^ (e - p) := by positivity
  -- The number of half units.
  have top : x < 2 ^ p * (2 * 2 ^ (e - p) : ℚ) := by
    have below : x < 2 ^ (e + 1) := by
      refine (Int.lt_zpow_succ_log_self (b := 2) (by norm_num) x).trans_le ?_
      refine zpow_le_zpow_right₀ (by norm_num) ?_
      rw [exponent, abs_of_pos hx]
      omega
    refine below.trans_eq ?_
    rw [← zpow_natCast, ← zpow_one_add₀ two_ne_zero, ← zpow_add₀ two_ne_zero]
    congr 1; ring
  unfold roundTo
  rw [← same, spacing]
  congr 1
  set u : ℚ := 2 ^ (e - p) with unit
  have uPos : 0 < 2 * u := by positivity
  have sides (n : ℕ) (small : n ≤ 2 ^ (p + 1)) : ((n : ℚ) * u ≤ x ↔ (n : ℚ) * u ≤ y) ∧ (x ≤ n * u ↔ y ≤ n * u) :=
    cell n (e - p) small (by omega)
  obtain ⟨f, floor⟩ : ∃ f : ℕ, ⌊x / (2 * u)⌋ = f :=
    ⟨_, (Int.toNat_of_nonneg (Int.floor_nonneg.mpr (by positivity))).symm⟩
  have bounds := Int.floor_eq_iff.mp floor
  rw [Int.cast_natCast, le_div_iff₀ uPos, div_lt_iff₀ uPos] at bounds
  have small : f < 2 ^ p := by
    have : (f : ℚ) < 2 ^ p := by
      have := bounds.1.trans_lt top
      exact lt_of_mul_lt_mul_right this uPos.le
    exact_mod_cast this
  have power : 2 ^ (p + 1) = 2 * 2 ^ p := by ring
  have here := sides (2 * f) (by omega)
  have next := sides (2 * f + 2) (by omega)
  have middle := sides (2 * f + 1) (by omega)
  push_cast at here next middle
  have floorY : ⌊y / (2 * u)⌋ = f := by
    rw [Int.floor_eq_iff, Int.cast_natCast, le_div_iff₀ uPos, div_lt_iff₀ uPos]
    constructor
    · have := here.1.mp (by linarith [bounds.1])
      linarith
    · by_contra above
      have := next.1.mpr (by linarith)
      linarith [bounds.2]
  have first : x / (2 * u) - f < 1 / 2 ↔ y / (2 * u) - f < 1 / 2 := by
    rw [sub_lt_iff_lt_add, sub_lt_iff_lt_add, div_lt_iff₀ uPos, div_lt_iff₀ uPos,
      show (1 / 2 + (f : ℚ)) * (2 * u) = (2 * f + 1) * u by ring, ← not_le, ← not_le, middle.1]
  have second : 1 / 2 < x / (2 * u) - f ↔ 1 / 2 < y / (2 * u) - f := by
    rw [lt_sub_iff_add_lt, lt_sub_iff_add_lt, lt_div_iff₀ uPos, lt_div_iff₀ uPos,
      show (1 / 2 + (f : ℚ)) * (2 * u) = (2 * f + 1) * u by ring, ← not_le, ← not_le, middle.2]
  simp only [roundEven, floor, floorY, Int.cast_natCast, first, second]

end AMDGPU.Lowering.Rows
