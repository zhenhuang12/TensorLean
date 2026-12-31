import Spec.Numerics.FloatFormat
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Facts about `Spec.Numerics` rounding that the bit-level semantics needs: the result is a grid point
with a short significand, rounding is odd, and it commutes with the cast from `ℚ`.
-/

namespace AMDGPU.Rounding

open Spec.Numerics

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]

theorem two_zpow_pos (k : ℤ) : (0 : 𝕜) < 2 ^ k := zpow_pos (by norm_num) k

theorem two_zpow_le_iff {y : 𝕜} (pos : 0 < y) (k : ℤ) : 2 ^ k ≤ y ↔ k ≤ Int.log 2 y := by
  have := Int.zpow_le_iff_le_log (b := 2) (by norm_num) pos (x := k)
  simpa using this

theorem lt_two_zpow_iff {y : 𝕜} (pos : 0 < y) (k : ℤ) : y < 2 ^ k ↔ Int.log 2 y < k := by
  have := Int.lt_zpow_iff_log_lt (b := 2) (by norm_num) pos (x := k)
  simpa using this

theorem abs_roundEven_sub_le (y : 𝕜) : |(roundEven y : 𝕜) - y| ≤ 1 / 2 := by
  have lower := Int.floor_le y
  have upper := Int.lt_floor_add_one y
  unfold roundEven
  dsimp only
  split_ifs <;> push_cast <;> rw [abs_le] <;> constructor <;> linarith

theorem roundEven_tie (y : 𝕜) (tie : |(roundEven y : 𝕜) - y| = 1 / 2) : roundEven y % 2 = 0 := by
  have lower := Int.floor_le y
  have upper := Int.lt_floor_add_one y
  revert tie
  unfold roundEven
  dsimp only
  split_ifs with below above even <;> push_cast <;> intro tie
  · rw [abs_of_nonpos (by linarith)] at tie
    linarith
  · rw [abs_of_nonneg (by linarith)] at tie
    linarith
  · exact even
  · omega

/-- A nearest integer that is even at a tie is `roundEven`. -/
theorem roundEven_unique {y : 𝕜} {n : ℤ} (near : |(n : 𝕜) - y| ≤ 1 / 2)
    (even : |(n : 𝕜) - y| = 1 / 2 → n % 2 = 0) : roundEven y = n := by
  have near' := abs_roundEven_sub_le y
  have even' := roundEven_tie y
  generalize roundEven y = m at near' even'
  by_contra different
  have bounds := abs_le.mp near
  have bounds' := abs_le.mp near'
  have upper : (m : 𝕜) - n ≤ 1 := by linarith
  have lower : (-1 : 𝕜) ≤ (m : 𝕜) - n := by linarith
  have upper' : m - n ≤ 1 := by exact_mod_cast upper
  have lower' : -1 ≤ m - n := by exact_mod_cast lower
  rcases (by omega : m = n + 1 ∨ m = n - 1) with next | next
  · have cast : (m : 𝕜) = n + 1 := by exact_mod_cast next
    have first := even (by rw [abs_of_nonpos (by linarith)]; linarith)
    have second := even' (by rw [abs_of_nonneg (by linarith)]; linarith)
    omega
  · have cast : (m : 𝕜) = n - 1 := by exact_mod_cast next
    have first := even (by rw [abs_of_nonneg (by linarith)]; linarith)
    have second := even' (by rw [abs_of_nonpos (by linarith)]; linarith)
    omega

theorem roundEven_neg (y : 𝕜) : roundEven (-y) = -roundEven y := by
  have flip : |((-roundEven y : ℤ) : 𝕜) - -y| = |(roundEven y : 𝕜) - y| := by
    rw [← abs_neg]
    push_cast
    ring_nf
  apply roundEven_unique
  · rw [flip]
    exact abs_roundEven_sub_le y
  · intro tie
    have := roundEven_tie y (flip ▸ tie)
    omega

theorem roundEven_intCast (n : ℤ) : roundEven (n : 𝕜) = n :=
  roundEven_unique (by simp) (by simp)

theorem ulp_pos (p : ℕ) (emin : ℤ) (x : 𝕜) : 0 < ulp p emin x := two_zpow_pos _

omit [IsStrictOrderedRing 𝕜] in
theorem ulp_neg (p : ℕ) (emin : ℤ) (x : 𝕜) : ulp p emin (-x) = ulp p emin x := by
  simp [ulp]

theorem roundTo_neg (p : ℕ) (emin : ℤ) (x : 𝕜) : roundTo p emin (-x) = -roundTo p emin x := by
  simp only [roundTo, ulp_neg, neg_div, roundEven_neg]
  push_cast
  ring

theorem roundTo_zero (p : ℕ) (emin : ℤ) : roundTo p emin (0 : 𝕜) = 0 := by
  have := roundEven_intCast (𝕜 := 𝕜) 0
  simp_all [roundTo]

theorem roundEven_nonneg {y : 𝕜} (nonneg : 0 ≤ y) : 0 ≤ roundEven y := by
  have := (abs_le.mp (abs_roundEven_sub_le y)).1
  have lower : (-1 : 𝕜) < roundEven y := by linarith
  have : -1 < roundEven y := by exact_mod_cast lower
  omega

theorem roundTo_nonneg {p : ℕ} {emin : ℤ} {x : 𝕜} (nonneg : 0 ≤ x) : 0 ≤ roundTo p emin x := by
  have := roundEven_nonneg (div_nonneg nonneg (ulp_pos p emin x).le)
  exact mul_nonneg (ulp_pos p emin x).le (by exact_mod_cast this)

theorem abs_roundTo (p : ℕ) (emin : ℤ) (x : 𝕜) : |roundTo p emin x| = roundTo p emin |x| := by
  rcases le_total 0 x with nonneg | nonpos
  · rw [abs_of_nonneg nonneg, abs_of_nonneg (roundTo_nonneg nonneg)]
  · rw [abs_of_nonpos nonpos, roundTo_neg, abs_of_nonpos]
    have := roundTo_nonneg (p := p) (emin := emin) (neg_nonneg.mpr nonpos)
    rw [roundTo_neg] at this
    linarith

/-- A multiple of the grid spacing is not moved. -/
theorem roundTo_of_multiple {p : ℕ} {emin : ℤ} {x : 𝕜} {n : ℤ} (grid : x = ulp p emin x * n) :
    roundTo p emin x = x := by
  have quotient : x / ulp p emin x = n := by
    rw [div_eq_iff (ulp_pos p emin x).ne', mul_comm]
    exact grid
  rw [roundTo, quotient, roundEven_intCast, ← grid]

/-- `|x|` is below `2 ^ p` spacings. -/
theorem abs_lt_two_pow_mul_ulp (p : ℕ) (emin : ℤ) (x : 𝕜) : |x| < 2 ^ p * ulp p emin x := by
  have power : (2 : 𝕜) ^ p * ulp p emin x = 2 ^ (max (Int.log 2 |x|) emin + 1) := by
    rw [ulp, ← zpow_natCast, ← zpow_add₀ two_ne_zero]
    congr 1
    ring
  rw [power]
  calc |x| < 2 ^ (Int.log 2 |x| + 1) := by
        exact_mod_cast Int.lt_zpow_succ_log_self (b := 2) (by norm_num) |x|
    _ ≤ _ := zpow_le_zpow_right₀ (by norm_num) (by omega)

/-- The rounded magnitude has a significand of at most `2 ^ p`, at the exponent of `x`. -/
theorem abs_roundTo_grid (p : ℕ) (emin : ℤ) (x : 𝕜) :
    ∃ n : ℕ, n ≤ 2 ^ p ∧ |roundTo p emin x| = n * ulp p emin x := by
  have pos := ulp_pos p emin x
  have nonneg := roundEven_nonneg (div_nonneg (abs_nonneg x) pos.le)
  have near := (abs_le.mp (abs_roundEven_sub_le (|x| / ulp p emin x))).2
  have short : |x| / ulp p emin x < 2 ^ p := by
    rw [div_lt_iff₀ pos]
    exact abs_lt_two_pow_mul_ulp p emin x
  have bound : (roundEven (|x| / ulp p emin x) : 𝕜) < 2 ^ p + 1 := by linarith
  have bound' : roundEven (|x| / ulp p emin x) < 2 ^ p + 1 := by exact_mod_cast bound
  obtain ⟨n, eq⟩ := Int.eq_ofNat_of_zero_le nonneg
  have same : ulp p emin |x| = ulp p emin x := by simp [ulp]
  refine ⟨n, by rw [eq] at bound'; exact_mod_cast Int.lt_add_one_iff.mp bound', ?_⟩
  rw [abs_roundTo, roundTo, same, eq, mul_comm]
  norm_num

/-- A positive value with a significand of at most `mbits + 1` bits on the grid has one at its own
exponent, which is full unless that exponent is the smallest. -/
theorem normalize {mbits n : ℕ} {emin k : ℤ} {q : ℚ} (pos : 0 < q) (short : n ≤ 2 ^ (mbits + 1))
    (grid : emin ≤ k) (value : q = n * 2 ^ (k - mbits)) :
    ∃ m : ℕ, m < 2 ^ (mbits + 1) ∧ q = m * 2 ^ (max (Int.log 2 q) emin - mbits) ∧
      (m < 2 ^ mbits → max (Int.log 2 q) emin = emin) := by
  set e := max (Int.log 2 q) emin with exponent
  have below : q < 2 ^ (e + 1) := (lt_two_zpow_iff pos _).mpr (by omega)
  have power (j : ℕ) (x : ℤ) : (2 : ℚ) ^ j * 2 ^ x = 2 ^ (x + j) := by
    rw [← zpow_natCast, ← zpow_add₀ two_ne_zero, add_comm]
  obtain ⟨m, significand⟩ : ∃ m : ℕ, q = m * 2 ^ (e - mbits) := by
    rcases le_or_gt e k with le | gt
    · refine ⟨n * 2 ^ (k - e).toNat, ?_⟩
      rw [value]
      push_cast
      rw [mul_assoc, power, Int.toNat_of_nonneg (by omega)]
      congr 2
      ring
    · have normal : 2 ^ e ≤ q := (two_zpow_le_iff pos _).mpr (by omega)
      have split : (2 : ℚ) ^ e = 2 ^ (mbits + (e - k)).toNat * 2 ^ (k - mbits) := by
        rw [power, Int.toNat_of_nonneg (by omega)]
        congr 1
        ring
      rw [split, value, mul_le_mul_iff_left₀ (two_zpow_pos _)] at normal
      have least : 2 ^ (mbits + (e - k)).toNat ≤ n := by exact_mod_cast normal
      have next : e = k + 1 := by
        by_contra ne
        have larger := Nat.pow_lt_pow_right (a := 2) (by norm_num)
          (by omega : mbits + 1 < (mbits + (e - k)).toNat)
        omega
      have full : n = 2 ^ (mbits + 1) := by
        rw [next, show (mbits + (k + 1 - k)).toNat = mbits + 1 by omega] at least
        omega
      refine ⟨2 ^ mbits, ?_⟩
      rw [value, full, next]
      push_cast
      rw [power, power]
      congr 1
      push_cast
      ring
  refine ⟨m, ?_, significand, fun small => ?_⟩
  · have split : (2 : ℚ) ^ (e + 1) = 2 ^ (mbits + 1) * 2 ^ (e - mbits) := by
      rw [power]
      congr 1
      push_cast
      ring
    rw [split] at below
    nth_rw 1 [significand] at below
    rw [mul_lt_mul_iff_left₀ (two_zpow_pos _)] at below
    exact_mod_cast below
  · by_contra ne
    have normal : (2 : ℚ) ^ e ≤ q := (two_zpow_le_iff pos _).mpr (by omega)
    have split : (2 : ℚ) ^ e = 2 ^ mbits * 2 ^ (e - mbits) := by
      rw [power]
      congr 1
      ring
    rw [split] at normal
    nth_rw 1 [significand] at normal
    rw [mul_le_mul_iff_left₀ (two_zpow_pos _)] at normal
    have : 2 ^ mbits ≤ m := by exact_mod_cast normal
    omega

theorem log_cast (q : ℚ) : Int.log 2 |(q : 𝕜)| = Int.log 2 |q| := by
  rcases eq_or_ne q 0 with rfl | ne
  · simp
  have pos : 0 < |q| := abs_pos.mpr ne
  have pos' : (0 : 𝕜) < |(q : 𝕜)| := abs_pos.mpr (by exact_mod_cast ne)
  have scale (k : ℤ) : (2 : 𝕜) ^ k ≤ |(q : 𝕜)| ↔ (2 : ℚ) ^ k ≤ |q| := by
    rw [← Rat.cast_abs, ← Rat.cast_ofNat, ← Rat.cast_zpow, Rat.cast_le]
  apply le_antisymm
  · rw [← two_zpow_le_iff pos, ← scale, two_zpow_le_iff pos']
  · rw [← two_zpow_le_iff pos', scale, two_zpow_le_iff pos]

theorem ulp_cast (p : ℕ) (emin : ℤ) (q : ℚ) : ulp p emin (q : 𝕜) = ((ulp p emin q : ℚ) : 𝕜) := by
  simp [ulp, log_cast]

theorem roundEven_cast (q : ℚ) : roundEven (q : 𝕜) = roundEven q := by
  have dist : |((roundEven q : ℤ) : 𝕜) - q| = ((|(roundEven q : ℚ) - q| : ℚ) : 𝕜) := by push_cast; rfl
  have half : ((1 / 2 : ℚ) : 𝕜) = 1 / 2 := by push_cast; rfl
  apply roundEven_unique
  · rw [dist, ← half]
    exact_mod_cast abs_roundEven_sub_le q
  · intro tie
    rw [dist, ← half] at tie
    exact roundEven_tie q (by exact_mod_cast tie)

/-- Rounding in `ℚ` is rounding in any ordered field, in particular `ℝ`. -/
theorem round_cast (F : FloatFormat) (q : ℚ) : ((F.round q : ℚ) : 𝕜) = F.round (q : 𝕜) := by
  simp only [FloatFormat.round, roundTo, ulp_cast]
  rw [← Rat.cast_div, roundEven_cast]
  push_cast
  rfl

/-- A magnitude rounds within the finite range exactly below `maxFinite` plus half a spacing.
At that point the tie goes to the even significand, which overflows. -/
theorem fp32_round_le_iff (x : ℚ) :
    |FloatFormat.fp32.round x| ≤ FloatFormat.fp32.maxFinite ↔
      |x| < FloatFormat.fp32.maxFinite + 2 ^ (103 : ℤ) := by
  have max : (FloatFormat.fp32.maxFinite : ℚ) = (2 ^ 24 - 1) * 2 ^ (104 : ℤ) := by
    norm_num [FloatFormat.maxFinite, FloatFormat.fp32, FloatFormat.emax]
  rw [max, FloatFormat.round, abs_roundTo]
  change roundTo 24 (-126) |x| ≤ _ ↔ _
  have nonneg := abs_nonneg x
  generalize |x| = y at nonneg
  have pos := ulp_pos 24 (-126) y
  have abs : |y| = y := abs_of_nonneg nonneg
  rcases lt_or_ge y (2 ^ (127 : ℤ)) with low | high
  · refine iff_of_true ?_ (by norm_num at low ⊢; linarith)
    obtain ⟨n, short, eq⟩ := abs_roundTo_grid 24 (-126) y
    rw [abs_of_nonneg (roundTo_nonneg nonneg)] at eq
    have small : ulp 24 (-126) y ≤ 2 ^ (103 : ℤ) := by
      apply zpow_le_zpow_right₀ (by norm_num)
      have : Int.log 2 |y| ≤ 126 := by
        rcases nonneg.eq_or_lt with zero | positive
        · simp [← zero]
        · rw [abs]
          have := (lt_two_zpow_iff positive _).mp low
          omega
      norm_num
      omega
    have : (n : ℚ) ≤ 2 ^ 24 := by exact_mod_cast short
    rw [eq]
    calc (n : ℚ) * ulp 24 (-126) y ≤ 2 ^ 24 * 2 ^ (103 : ℤ) := by gcongr
      _ ≤ _ := by norm_num
  · have positive : 0 < y := lt_of_lt_of_le (by norm_num) high
    have logHigh : 127 ≤ Int.log 2 y :=
      (two_zpow_le_iff positive _).mp high
    rcases lt_or_ge y (2 ^ (128 : ℤ)) with top | beyond
    · have logTop : Int.log 2 y = 127 := by
        have := (lt_two_zpow_iff positive _).mp top
        omega
      have spacing : ulp 24 (-126) y = 2 ^ (104 : ℤ) := by
        rw [ulp, abs, logTop]; norm_num
      rw [roundTo, spacing, mul_comm]
      have scale : (0 : ℚ) < 2 ^ (104 : ℤ) := by positivity
      rw [mul_le_mul_iff_left₀ scale]
      have value : y = y / 2 ^ (104 : ℤ) * 2 ^ (104 : ℤ) := by field_simp
      generalize y / 2 ^ (104 : ℤ) = z at value
      have half : y < (2 ^ 24 - 1) * 2 ^ (104 : ℤ) + 2 ^ (103 : ℤ) ↔ z < 2 ^ 24 - 1 / 2 := by
        rw [value]
        constructor <;> intro h <;> norm_num at h ⊢ <;> linarith
      rw [half]
      have near := abs_le.mp (abs_roundEven_sub_le z)
      constructor
      · intro bounded
        by_contra large
        have tie : (roundEven z : ℚ) - z = -(1 / 2) := by linarith
        have even := roundEven_tie z (by rw [tie]; norm_num)
        have eq : (roundEven z : ℚ) = 2 ^ 24 - 1 := by linarith
        have eq' : roundEven z = 2 ^ 24 - 1 := by exact_mod_cast eq
        omega
      · intro small
        have bound : (roundEven z : ℚ) < 2 ^ 24 := by linarith
        have bound' : roundEven z < 2 ^ 24 := by exact_mod_cast bound
        have : roundEven z ≤ 2 ^ 24 - 1 := by omega
        exact_mod_cast this
    · refine iff_of_false (not_le.mpr ?_) (not_lt.mpr ?_)
      · have large : 128 ≤ Int.log 2 y := (two_zpow_le_iff positive _).mp beyond
        have spacing : (2 : ℚ) ^ (105 : ℤ) ≤ ulp 24 (-126) y := by
          rw [ulp, abs]
          apply zpow_le_zpow_right₀ (by norm_num)
          norm_num
          omega
        have quotient : 2 ^ 23 ≤ y / ulp 24 (-126) y := by
          rw [le_div_iff₀ pos]
          have power : 2 ^ 23 * ulp 24 (-126) y = 2 ^ Int.log 2 y := by
            rw [ulp, abs, max_eq_left (by omega), ← zpow_natCast, ← zpow_add₀ two_ne_zero]
            congr 1
            norm_num
          rw [power]
          exact (two_zpow_le_iff positive _).mpr le_rfl
        have near := (abs_le.mp (abs_roundEven_sub_le (y / ulp 24 (-126) y))).1
        have above : (2 ^ 23 - 1 : ℚ) < roundEven (y / ulp 24 (-126) y) := by linarith
        have above' : 2 ^ 23 - 1 < roundEven (y / ulp 24 (-126) y) := by exact_mod_cast above
        have least : (2 ^ 23 : ℚ) ≤ roundEven (y / ulp 24 (-126) y) := by
          exact_mod_cast (by omega : 2 ^ 23 ≤ roundEven (y / ulp 24 (-126) y))
        rw [roundTo]
        calc ((2 ^ 24 - 1) * 2 ^ (104 : ℤ) : ℚ) < 2 ^ (105 : ℤ) * 2 ^ 23 := by norm_num
          _ ≤ _ := mul_le_mul spacing least (by norm_num) pos.le
      · refine le_trans ?_ beyond
        norm_num

end AMDGPU.Rounding
