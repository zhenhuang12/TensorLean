import AMDGPU.Lowering.Instr.OnceRowsSpec
import AMDGPU.Lowering.Instr.RoundFacts
import AMDGPU.Lowering.Instr.ExactDivide

/-! The side of a rounded sum on which the exact sum is, and the quotient of two short numbers. -/

namespace AMDGPU.F64

open Spec.Numerics Rounding
open F32 (signed)
open Reconstruct.Numerics

theorem Short.of_grid {Z k : ℤ} (count : |Z| ≤ 2 ^ 53) (low : -1074 ≤ k) : Short (Z * 2 ^ k) := ⟨Z, k, count, low, rfl⟩

/-- A number of 22 bits. -/
def Brief (x : ℚ) : Prop := ∃ z k : ℤ, |z| ≤ 2 ^ 22 ∧ -400 ≤ k ∧ x = z * 2 ^ k

theorem Brief.short {x : ℚ} (brief : Brief x) : Short x := by
  obtain ⟨z, k, count, low, rfl⟩ := brief
  exact ⟨z, k, count.trans (by norm_num), by omega, rfl⟩

theorem brief_difference {x y : ℚ} {X Y i j : ℤ} (hx : x = X * 2 ^ i) (hy : y = Y * 2 ^ j) (X₁ : |X| ≤ 2 ^ 22) (Y₁ : |Y| ≤ 2 ^ 22)
    (low : -400 ≤ i) (finer : i ≤ j) : format.round (x + y) = x + y ∨ Short (format.round (x + y) - y) := by
  set z := x + y with sum
  have grid : z = ((X + Y * 2 ^ (j - i).toNat : ℤ) : ℚ) * 2 ^ i := by
    rw [sum, hx, hy]
    push_cast
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), add_mul, mul_assoc, ← zpow_add₀ two_ne_zero]
    congr 3; ring
  rcases eq_or_ne z 0 with zero | nonzero
  · left; rw [zero, round_zero]
  set e := max (Int.log 2 |z|) (-1022) - 52 with exponent
  have unit : Spec.Numerics.ulp 53 (-1022) z = 2 ^ e := by rw [Spec.Numerics.ulp, exponent]; norm_num
  have uPos : (0 : ℚ) < 2 ^ e := by positivity
  rcases le_or_gt e i with fine | coarse
  · left
    have below : |z| < 2 ^ 53 * 2 ^ e := by rw [← unit]; exact abs_lt_two_pow_mul_ulp 53 (-1022) z
    have larger : (2 : ℚ) ^ e ≤ 2 ^ i := zpow_le_zpow_right₀ (by norm_num) fine
    rw [grid]
    refine round_short ⟨_, i, ?_, by omega, rfl⟩
    rw [grid, abs_mul, abs_of_pos (show (0 : ℚ) < 2 ^ i by positivity)] at below
    have : |((X + Y * 2 ^ (j - i).toNat : ℤ) : ℚ)| < 2 ^ 53 := by
      have : (2 : ℚ) ^ 53 * 2 ^ e ≤ 2 ^ 53 * 2 ^ i := by linarith
      exact lt_of_mul_lt_mul_right (below.trans_le this) (by positivity)
    rw [← Int.cast_abs] at this
    exact (by exact_mod_cast this : _ < (2 : ℤ) ^ 53).le
  · right
    have logs : e = Int.log 2 |z| - 52 := by omega
    have zPos : 0 < |z| := abs_pos.mpr nonzero
    have full : (2 : ℚ) ^ (e + 52) ≤ |z| := by
      refine (two_zpow_le_iff zPos _).mpr ?_
      omega
    have power : (2 : ℚ) ^ (e + 52) = 2 ^ 52 * 2 ^ e := by rw [add_comm, zpow_add₀ two_ne_zero]; norm_num
    have half : (2 : ℚ) ^ i ≤ 2 ^ e / 2 := by
      have : (2 : ℚ) ^ i ≤ 2 ^ (e - 1) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      rwa [zpow_sub_one₀ two_ne_zero, ← div_eq_mul_inv] at this
    have X₁' : |(X : ℚ)| ≤ 2 ^ 22 := by exact_mod_cast X₁
    have Y₁' : |(Y : ℚ)| ≤ 2 ^ 22 := by exact_mod_cast Y₁
    have iPos : (0 : ℚ) < 2 ^ i := by positivity
    have jPos : (0 : ℚ) < 2 ^ j := by positivity
    have xSmall : |x| ≤ 2 ^ 21 * 2 ^ e := by
      rw [hx, abs_mul, abs_of_pos iPos]
      nlinarith [abs_nonneg (X : ℚ)]
    have ySmall : |y| ≤ 2 ^ 22 * 2 ^ j := by
      rw [hy, abs_mul, abs_of_pos jPos]
      exact mul_le_mul_of_nonneg_right Y₁' jPos.le
    have above : e ≤ j := by
      have triangle := abs_add_le x y
      have : (2 : ℚ) ^ e < 2 ^ j := by
        rw [power] at full
        have : 2 ^ 51 * (2 : ℚ) ^ e ≤ 2 ^ 22 * 2 ^ j := by linarith
        linarith
      exact ((zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℚ) < 2)).mp this).le
    have error := abs_roundTo_sub_le_half_ulp 53 (-1022) z
    change |format.round z - z| ≤ _ at error
    rw [unit] at error
    have value : format.round z - y = ((roundEven (z / 2 ^ e) - Y * 2 ^ (j - e).toNat : ℤ) : ℚ) * 2 ^ e := by
      rw [format_round, roundTo, unit, hy]
      push_cast
      rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), sub_mul, mul_assoc, ← zpow_add₀ two_ne_zero, mul_comm]
      congr 3; ring
    have size : |format.round z - y| ≤ 2 ^ 53 * 2 ^ e := by
      have : format.round z - y = (format.round z - z) + x := by rw [sum]; ring
      rw [this]
      refine (abs_add_le _ _).trans ?_
      linarith
    rw [value] at size ⊢
    refine ⟨_, e, ?_, by omega, rfl⟩
    rw [abs_mul, abs_of_pos uPos, ← Int.cast_abs] at size
    have := le_of_mul_le_mul_right size uPos
    exact_mod_cast this

/-- The two differences find the side of the exact sum. -/
theorem sum_side {x y : ℚ} (hx : Brief x) (hy : Brief y) :
    let s := format.round (x + y)
    ((format.round (s - y) < x ∨ format.round (s - x) < y) ↔ s < x + y) ∧
      ((x < format.round (s - y) ∨ y < format.round (s - x)) ↔ x + y < s) := by
  intro s
  have side {u v : ℚ} (short : Short v) : (format.round (u) < v → u < v) ∧ (v < format.round u → v < u) :=
    ⟨fun h => by by_contra other; exact absurd (round_ge short (not_lt.mp other)) (not_le.mpr h),
      fun h => by by_contra other; exact absurd (round_le short (not_lt.mp other)) (not_le.mpr h)⟩
  have first := side (u := s - y) hx.short
  have second := side (u := s - x) hy.short
  have exact_ : s = x + y ∨ format.round (s - y) = s - y ∨ format.round (s - x) = s - x := by
    obtain ⟨X, i, X₁, low, vx⟩ := hx
    obtain ⟨Y, j, Y₁, low', vy⟩ := hy
    rcases le_total i j with h | h
    · rcases brief_difference vx vy X₁ Y₁ low h with h | h
      · exact .inl h
      · exact .inr (.inl (round_short h))
    · rcases brief_difference vy vx Y₁ X₁ low' h with h | h
      · rw [add_comm y x] at h; exact .inl h
      · rw [add_comm y x] at h; exact .inr (.inr (round_short h))
  constructor <;> constructor
  · rintro (h | h)
    · linarith [first.1 h]
    · linarith [second.1 h]
  · intro h
    rcases exact_ with e | e | e
    · exact absurd h (by rw [e]; exact lt_irrefl _)
    · left; rw [e]; linarith
    · right; rw [e]; linarith
  · rintro (h | h)
    · linarith [first.2 h]
    · linarith [second.2 h]
  · intro h
    rcases exact_ with e | e | e
    · exact absurd h (by rw [e]; exact lt_irrefl _)
    · left; rw [e]; linarith
    · right; rw [e]; linarith

/-- A quotient of numbers of 24 bits stays on its side of every number of 25 bits. -/
theorem quotient_side {a b n : ℕ} {k j : ℤ} (a₁ : a < 2 ^ 24) (b₀ : 0 < b) (b₁ : b < 2 ^ 24) (a₀ : 0 < a) (n₁ : n ≤ 2 ^ 25)
    (low : -1074 ≤ j) (range : 2 ^ (-900 : ℤ) ≤ (a : ℚ) / b * 2 ^ k) :
    let z := (a : ℚ) / b * 2 ^ k
    ((n : ℚ) * 2 ^ j ≤ z ↔ (n : ℚ) * 2 ^ j ≤ format.round z) ∧ (z ≤ n * 2 ^ j ↔ format.round z ≤ n * 2 ^ j) := by
  intro z
  have short : Short ((n : ℚ) * 2 ^ j) := ⟨n, j, by rw [abs_of_nonneg (by positivity)]; exact_mod_cast n₁.trans (by norm_num), low, by norm_num⟩
  have a₁' : (a : ℚ) < 2 ^ 24 := by exact_mod_cast a₁
  have b₁' : (b : ℚ) < 2 ^ 24 := by exact_mod_cast b₁
  have a₀' : (0 : ℚ) < a := by exact_mod_cast a₀
  have b₀' : (0 : ℚ) < b := by exact_mod_cast b₀
  have n₁' : (n : ℚ) ≤ 2 ^ 25 := by exact_mod_cast n₁
  have kPos : (0 : ℚ) < 2 ^ k := by positivity
  have jPos : (0 : ℚ) < 2 ^ j := by positivity
  have zPos : 0 < z := by positivity
  have product : z * b = a * 2 ^ k := by simp only [z]; field_simp
  have error : |format.round z - z| ≤ z / 2 ^ 53 := by
    have half := abs_roundTo_sub_le_half_ulp 53 (-1022) z
    change |format.round z - z| ≤ _ at half
    have logs : -900 ≤ Int.log 2 z := (two_zpow_le_iff zPos _).mp range
    rw [Spec.Numerics.ulp, abs_of_pos zPos, max_eq_left (by omega)] at half
    have full : (2 : ℚ) ^ Int.log 2 z ≤ z := (two_zpow_le_iff zPos _).mpr le_rfl
    have power : (2 : ℚ) ^ (Int.log 2 z - (((53 : ℕ) : ℤ) - 1)) = 2 ^ Int.log 2 z / 2 ^ 52 := by
      rw [zpow_sub₀ two_ne_zero]; norm_num
    rw [power] at half
    refine half.trans ?_
    linarith
  have bounds := abs_le.mp error
  -- Distinct numbers are far apart.
  have apart (differ : (n : ℚ) * 2 ^ j ≠ z) : min ((n : ℚ) * 2 ^ j) z / 2 ^ 50 ≤ |(n : ℚ) * 2 ^ j - z| := by
    have scaled : |(n : ℚ) * 2 ^ j - z| * b = |(n : ℚ) * b * 2 ^ j - a * 2 ^ k| := by
      rw [← abs_of_pos b₀', ← abs_mul, abs_of_pos b₀', sub_mul, product]; ring_nf
    have some_ : (n : ℚ) * b * 2 ^ j - a * 2 ^ k ≠ 0 := by
      rw [← product]
      intro h
      refine differ (mul_right_cancel₀ b₀'.ne' ?_)
      linarith
    have nNonneg : (0 : ℚ) ≤ n := by positivity
    rcases le_total j k with h | h
    · have step : (2 : ℚ) ^ j ≤ |(n : ℚ) * 2 ^ j - z| * b := by
        rw [scaled]
        have : (n : ℚ) * b * 2 ^ j - a * 2 ^ k = ((n * b - a * 2 ^ (k - j).toNat : ℤ) : ℚ) * 2 ^ j := by
          push_cast
          rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), sub_mul, mul_assoc (a : ℚ), ← zpow_add₀ two_ne_zero]
          congr 3; ring
        rw [this] at some_ ⊢
        rw [abs_mul, abs_of_pos jPos, ← Int.cast_abs]
        have : (1 : ℚ) ≤ (|(n * b - a * 2 ^ (k - j).toNat : ℤ)| : ℤ) := by
          generalize (n * b - a * 2 ^ (k - j).toNat : ℤ) = difference at some_
          have : (1 : ℤ) ≤ |difference| := Int.one_le_abs (by rintro rfl; simp at some_)
          exact_mod_cast this
        nlinarith
      have : (n : ℚ) * 2 ^ j / 2 ^ 50 ≤ |(n : ℚ) * 2 ^ j - z| := by
        refine le_of_mul_le_mul_right ?_ b₀'
        refine le_trans ?_ step
        have : (n : ℚ) * b ≤ 2 ^ 25 * 2 ^ 24 := mul_le_mul n₁' b₁'.le b₀'.le (by norm_num)
        rw [show (n : ℚ) * 2 ^ j / 2 ^ 50 * b = (n * b) * 2 ^ j / 2 ^ 50 by ring, div_le_iff₀ (by norm_num)]
        nlinarith
      exact (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)).trans this
    · have step : (2 : ℚ) ^ k ≤ |(n : ℚ) * 2 ^ j - z| * b := by
        rw [scaled]
        have : (n : ℚ) * b * 2 ^ j - a * 2 ^ k = ((n * b * 2 ^ (j - k).toNat - a : ℤ) : ℚ) * 2 ^ k := by
          push_cast
          rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), sub_mul, mul_assoc ((n : ℚ) * b), ← zpow_add₀ two_ne_zero]
          congr 3; ring
        rw [this] at some_ ⊢
        rw [abs_mul, abs_of_pos kPos, ← Int.cast_abs]
        have : (1 : ℚ) ≤ (|(n * b * 2 ^ (j - k).toNat - a : ℤ)| : ℤ) := by
          generalize (n * b * 2 ^ (j - k).toNat - a : ℤ) = difference at some_
          have : (1 : ℤ) ≤ |difference| := Int.one_le_abs (by rintro rfl; simp at some_)
          exact_mod_cast this
        nlinarith
      have : z / 2 ^ 50 ≤ |(n : ℚ) * 2 ^ j - z| := by
        refine le_of_mul_le_mul_right ?_ b₀'
        refine le_trans ?_ step
        rw [show z / 2 ^ 50 * b = z * b / 2 ^ 50 by ring, product, div_le_iff₀ (by norm_num)]
        nlinarith
      exact (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)).trans this
  have keep : ((n : ℚ) * 2 ^ j ≤ z → (n : ℚ) * 2 ^ j ≤ format.round z) ∧ (z ≤ n * 2 ^ j → format.round z ≤ n * 2 ^ j) :=
    ⟨round_ge short, round_le short⟩
  have strict : ((n : ℚ) * 2 ^ j < z → (n : ℚ) * 2 ^ j < format.round z) ∧ (z < n * 2 ^ j → format.round z < n * 2 ^ j) := by
    constructor <;> intro h
    · have gap := apart h.ne
      rw [min_eq_left h.le, abs_of_neg (by linarith)] at gap
      have : 0 ≤ (n : ℚ) * 2 ^ j := by positivity
      generalize (n : ℚ) * 2 ^ j = t at *
      linarith
    · have gap := apart h.ne'
      rw [min_eq_right h.le, abs_of_pos (by linarith)] at gap
      generalize (n : ℚ) * 2 ^ j = t at *
      linarith
  exact ⟨⟨keep.1, fun h => by by_contra other; exact absurd h (not_le.mpr (strict.2 (not_le.mp other)))⟩,
    ⟨keep.2, fun h => by by_contra other; exact absurd h (not_le.mpr (strict.1 (not_le.mp other)))⟩⟩

end AMDGPU.F64
