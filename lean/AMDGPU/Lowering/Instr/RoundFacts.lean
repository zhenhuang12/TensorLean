import AMDGPU.Lowering.Instr.RoundOnce
import AMDGPU.Lowering.Instr.DivideDouble

/-!
Facts about one rounding to binary64: what it keeps, on which side of a number it stays, and the integer that is nearest to
a scaled quotient.
-/

namespace AMDGPU.F64

open Spec.Numerics Rounding
open F32 (signed)
open Reconstruct.Numerics

/-- A number of 53 bits above the smallest denormal one. -/
def Short (x : ℚ) : Prop := ∃ z k : ℤ, |z| ≤ 2 ^ 53 ∧ -1074 ≤ k ∧ x = z * 2 ^ k

theorem Short.neg {x : ℚ} (short : Short x) : Short (-x) := by
  obtain ⟨z, k, count, low, rfl⟩ := short
  exact ⟨-z, k, by rwa [abs_neg], low, by push_cast; ring⟩

theorem short_zero : Short 0 := ⟨0, 0, by norm_num, by norm_num, by norm_num⟩

theorem short_power (k : ℤ) (low : -1074 ≤ k) : Short (2 ^ k) := ⟨1, k, by norm_num, low, by norm_num⟩

theorem Short.positive {x : ℚ} (short : Short x) (pos : 0 < x) : ∃ (n : ℕ) (k : ℤ), n < 2 ^ 53 ∧ -1074 ≤ k ∧ x = n * 2 ^ k := by
  obtain ⟨z, k, count, low, rfl⟩ := short
  have zPos : 0 < z := by
    have : (0 : ℚ) < z := pos_of_mul_pos_left pos (by positivity)
    exact_mod_cast this
  lift z to ℕ using zPos.le
  rw [abs_of_pos zPos] at count
  rcases lt_or_eq_of_le count with small | full
  · exact ⟨z, k, by exact_mod_cast small, low, by rw [Int.cast_natCast]⟩
  · refine ⟨2 ^ 52, k + 1, by norm_num, by omega, ?_⟩
    rw [full, zpow_add_one₀ two_ne_zero]
    push_cast
    ring

/-- Rounding does not pass a number of the format. -/
theorem round_ge {r x : ℚ} (short : Short r) (le : r ≤ x) : r ≤ format.round x := by
  rcases lt_trichotomy x 0 with negative | rfl | positive
  · have rNeg : 0 < -r := by linarith
    obtain ⟨n, k, count, low, value⟩ := short.neg.positive rNeg
    have side := (F32.round_side (p := 53) (emin := -1022) (by norm_num) n k count (by norm_num; exact low)
      (x := -x) (by linarith)).2 (by rw [← value]; linarith)
    change format.round (-x) ≤ _ at side
    rw [round_neg, ← value] at side
    linarith
  · rwa [round_zero]
  · rcases le_or_gt r 0 with low | rPos
    · exact low.trans (round_nonneg positive.le)
    · obtain ⟨n, k, count, low, rfl⟩ := short.positive rPos
      rw [format_round]
      exact (F32.round_side (p := 53) (emin := -1022) (by norm_num) n k count (by norm_num; exact low) positive).1 le

theorem round_le {r x : ℚ} (short : Short r) (le : x ≤ r) : format.round x ≤ r := by
  have := round_ge short.neg (neg_le_neg le)
  rw [round_neg] at this
  linarith

theorem round_short {x : ℚ} (short : Short x) : format.round x = x := le_antisymm (round_le short le_rfl) (round_ge short le_rfl)

theorem round_is_short (x : ℚ) : Short (format.round x) := by
  have grid : ∃ z : ℤ, |z| ≤ 2 ^ 53 ∧ format.round x = z * Spec.Numerics.ulp 53 (-1022) x := by
    obtain ⟨n, count, value⟩ := abs_roundTo_grid 53 (-1022) x
    rw [← format_round] at value
    rcases abs_choice (format.round x) with same | same
    · exact ⟨n, by rw [abs_of_nonneg (by positivity)]; exact_mod_cast count, by rw [← same, value]; push_cast; rfl⟩
    · refine ⟨-n, by rw [abs_neg, abs_of_nonneg (by positivity)]; exact_mod_cast count, ?_⟩
      rw [same] at value
      push_cast
      linarith
  obtain ⟨z, count, value⟩ := grid
  refine ⟨z, _, count, ?_, value⟩
  have := le_max_right (Int.log 2 |x|) (-1022)
  push_cast
  omega

/-- A number this close to one of the format rounds to it. -/
theorem round_close {B w : ℚ} (short : Short B) (pos : 0 < B) (normal : 2 ^ (-900 : ℤ) ≤ B) (near : |w - B| ≤ 2 ^ (-100 : ℤ) * B) :
    format.round w = B := by
  have near : |w - B| ≤ B / 2 ^ 100 := near.trans_eq (by
    rw [show (2 : ℚ) ^ (-100 : ℤ) = 1 / 2 ^ 100 by norm_num, one_div_mul_eq_div])
  have bounds := abs_le.mp near
  have wPos : 0 < w := by linarith
  obtain ⟨n, k, count, low, value⟩ := short.positive pos
  obtain ⟨m, small, same, -⟩ := normalize (mbits := 52) (emin := -1022) (k := k + 52) pos count.le (by omega) (by rw [value]; congr 2; push_cast; ring)
  have logB : -900 ≤ Int.log 2 B := (two_zpow_le_iff pos _).mp normal
  rw [max_eq_left (by omega)] at same
  have logW : -902 ≤ Int.log 2 w := (two_zpow_le_iff wPos _).mp (by
    have : (2 : ℚ) ^ (-900 : ℤ) = 2 ^ (2 : ℤ) * 2 ^ (-902 : ℤ) := by rw [two_join]; norm_num
    have power : (0 : ℚ) < 2 ^ (-902 : ℤ) := by positivity
    rw [this] at normal
    have four : (2 : ℚ) ^ (2 : ℤ) = 4 := by norm_num
    rw [four] at normal
    generalize (2 : ℚ) ^ (-902 : ℤ) = unit at *
    linarith)
  have upper : Int.log 2 w ≤ Int.log 2 B := by
    have : w < 2 ^ (Int.log 2 B + 1) := by
      have power : (2 : ℚ) ^ (Int.log 2 B + 1) = 2 ^ 53 * 2 ^ (Int.log 2 B - (52 : ℕ)) := by
        rw [← zpow_natCast, two_join]; congr 1; push_cast; ring
      have top : (m : ℚ) ≤ 2 ^ 53 - 1 := by
        have : (m : ℚ) + 1 ≤ 2 ^ 53 := by exact_mod_cast small
        linarith
      have scale : (0 : ℚ) < 2 ^ (Int.log 2 B - (52 : ℕ)) := by positivity
      have bound : B ≤ (2 ^ 53 - 1) * 2 ^ (Int.log 2 B - (52 : ℕ)) := by
        nth_rw 1 [same]
        exact mul_le_mul_of_nonneg_right top scale.le
      rw [power]
      generalize (2 : ℚ) ^ (Int.log 2 B - ((52 : ℕ) : ℤ)) = unit at *
      linarith
    have := (lt_two_zpow_iff wPos _).mp this
    omega
  have unit : Spec.Numerics.ulp 53 (-1022) w = 2 ^ (Int.log 2 w - 52) := by
    rw [Spec.Numerics.ulp, abs_of_pos wPos, max_eq_left (by omega)]
    norm_num
  have uPos : (0 : ℚ) < 2 ^ (Int.log 2 w - 52) := by positivity
  set j := (Int.log 2 B - Int.log 2 w).toNat with shift
  have multiple : B = ((m * 2 ^ j : ℕ) : ℤ) * 2 ^ (Int.log 2 w - 52) := by
    nth_rw 1 [same]
    push_cast
    rw [mul_assoc, ← zpow_natCast, two_join, shift, Int.toNat_of_nonneg (by omega)]
    congr 2
    ring
  have nearest : roundEven (w / 2 ^ (Int.log 2 w - 52)) = ((m * 2 ^ j : ℕ) : ℤ) := by
    have size : |(((m * 2 ^ j : ℕ) : ℤ) : ℚ) - w / 2 ^ (Int.log 2 w - 52)| ≤ 1 / 4 := by
      have : (((m * 2 ^ j : ℕ) : ℤ) : ℚ) - w / 2 ^ (Int.log 2 w - 52) = (B - w) / 2 ^ (Int.log 2 w - 52) := by
        rw [sub_div]
        congr 1
        exact (div_eq_of_eq_mul uPos.ne' multiple).symm
      rw [this, abs_div, abs_of_pos uPos, div_le_iff₀ uPos, abs_sub_comm]
      refine near.trans ?_
      have top : w < 2 ^ 53 * 2 ^ (Int.log 2 w - 52) := by
        have := (lt_two_zpow_iff wPos (Int.log 2 w + 1)).mpr (by omega)
        refine this.trans_eq ?_
        rw [← zpow_natCast, two_join]; congr 1; push_cast; ring
      generalize (2 : ℚ) ^ (Int.log 2 w - 52) = unit at *
      linarith
    exact roundEven_unique (size.trans (by norm_num)) fun tie => by rw [tie] at size; norm_num at size
  rw [format_round, roundTo, unit, nearest]
  rw [mul_comm]
  exact multiple.symm

/-! ### The nearest integer to a scaled quotient -/

/-- The remainder decides whether the integer moves. Rounding the remainder does not change the decision. -/
theorem remainder_side {v R : ℚ} {z : ℤ} (low : 1 ≤ v) (high : v < 2) (grid : R = z * 2 ^ (-53 : ℤ)) :
    (v / 2 < format.round R ↔ v / 2 < R) ∧ (format.round R < -(v / 2) ↔ R < -(v / 2)) := by
  rcases le_or_gt |z| (2 ^ 53) with few | many
  · rw [round_short ⟨z, -53, few, by norm_num, grid⟩]
    exact ⟨Iff.rfl, Iff.rfl⟩
  · have one : Short 1 := ⟨1, 0, by norm_num, by norm_num, by norm_num⟩
    have count : (1 : ℚ) < |R| := by
      rw [grid, abs_mul, abs_of_pos (show (0 : ℚ) < 2 ^ (-53 : ℤ) by positivity), ← Int.cast_abs]
      have : (2 ^ 53 : ℚ) < (|z| : ℤ) := by exact_mod_cast many
      norm_num at this ⊢
      linarith
    rcases lt_abs.mp count with above | below
    · have := round_ge one above.le
      exact ⟨iff_of_true (by linarith) (by linarith), iff_of_false (by linarith) (by linarith)⟩
    · have := round_le one.neg (show R ≤ -1 by linarith)
      exact ⟨iff_of_false (by linarith) (by linarith), iff_of_true (by linarith) (by linarith)⟩

/-- `i`, moved by the remainder. -/
def corrected (v r : ℚ) (i : ℤ) : ℤ := if r < -(v / 2) then i - 1 else if v / 2 < r then i + 1 else i

set_option maxHeartbeats 1000000 in
theorem quotient_integer {u v q : ℚ} {X Y : ℕ} (hu : u = X * 2 ^ (-52 : ℤ)) (hv : v = Y * 2 ^ (-52 : ℤ))
    (X₀ : 2 ^ 52 ≤ X) (X₁ : X < 2 ^ 53) (Y₀ : 2 ^ 52 ≤ Y) (Y₁ : Y < 2 ^ 53) {ε : ℚ} (small : |ε| ≤ 2 ^ (-100 : ℤ))
    (hq : q = format.round (u / v * (1 + ε))) {k : ℤ} (top : k ≤ if u < v then 53 else 52) :
    let i := roundEven (format.round (q * 2 ^ k))
    corrected v (format.round (-v * i + format.round (u * 2 ^ k))) i = roundEven (u / v * 2 ^ k) := by
  intro i
  have unit : (2 : ℚ) ^ (-52 : ℤ) = 1 / 2 ^ 52 := by norm_num
  have X₀' : (2 ^ 52 : ℚ) ≤ X := by exact_mod_cast X₀
  have X₁' : (X : ℚ) + 1 ≤ 2 ^ 53 := by exact_mod_cast X₁
  have Y₀' : (2 ^ 52 : ℚ) ≤ Y := by exact_mod_cast Y₀
  have Y₁' : (Y : ℚ) + 1 ≤ 2 ^ 53 := by exact_mod_cast Y₁
  have u₀ : 1 ≤ u := by rw [hu, unit]; linarith
  have u₁ : u ≤ 2 - 2 ^ (-52 : ℤ) := by rw [hu, unit]; linarith
  have v₀ : 1 ≤ v := by rw [hv, unit]; linarith
  have v₁ : v ≤ 2 - 2 ^ (-52 : ℤ) := by rw [hv, unit]; linarith
  have tinyUnit : (0 : ℚ) < 2 ^ (-52 : ℤ) := by positivity
  have vPos : 0 < v := by linarith
  have v₂ : v < 2 := by linarith
  have halfShort : Short (v / 2) := ⟨Y, -53, by rw [abs_of_nonneg (by positivity)]; exact_mod_cast Y₁.le, by norm_num, by
    rw [hv]; norm_num; ring⟩
  set Q := u / v with quotient
  have uq : u = Q * v := by rw [quotient]; field_simp
  have QPos : 0 < Q := by positivity
  have Q₀ : 1 / 2 ≤ Q := by rw [quotient, le_div_iff₀ vPos]; linarith
  have Q₁ : Q ≤ 2 - 2 ^ (-52 : ℤ) := by
    rw [quotient, div_le_iff₀ vPos]
    nlinarith
  have e₁ : (2 : ℚ) ^ (-100 : ℤ) ≤ 1 / 2 ^ 100 := by norm_num
  have bounds := abs_le.mp (small.trans e₁)
  have wLow : 1 / 4 ≤ Q * (1 + ε) := by nlinarith
  have wPos : 0 < Q * (1 + ε) := by linarith
  have qNonneg : 0 ≤ q := by rw [hq]; exact round_nonneg wPos.le
  have q₂ : q ≤ 2 := by
    rw [hq]
    refine round_le ⟨2, 0, by norm_num, by norm_num, by norm_num⟩ ?_
    rw [unit] at Q₁
    nlinarith
  have scale : (0 : ℚ) < 2 ^ k := by positivity
  rcases le_or_gt k (-2) with deep | shallow
  · -- The quotient is below half a unit, and so are both estimates.
    have quarter : (2 : ℚ) ^ k ≤ 1 / 4 := (two_le deep).trans (by norm_num)
    have half : Short (1 / 2) := ⟨1, -1, by norm_num, by norm_num, by norm_num⟩
    have zero : ∀ {y : ℚ}, 0 ≤ y → y ≤ 1 / 2 → roundEven y = 0 := fun {y} low high =>
      roundEven_unique (by rw [Int.cast_zero, zero_sub, abs_neg, abs_of_nonneg low]; exact high) fun _ => rfl
    have none_ : roundEven (format.round (q * 2 ^ k)) = 0 := zero (round_nonneg (by positivity)) (round_le half (by nlinarith))
    have right : roundEven (Q * 2 ^ k) = 0 := zero (by positivity) (by nlinarith)
    have rest₀ : 0 ≤ format.round (u * 2 ^ k) := round_nonneg (by positivity)
    have rest₁ : format.round (u * 2 ^ k) ≤ 1 / 2 := round_le half (by nlinarith)
    have r₀ : 0 ≤ format.round (-v * ((0 : ℤ) : ℚ) + format.round (u * 2 ^ k)) := round_nonneg (by simpa using rest₀)
    have r₁ : format.round (-v * ((0 : ℤ) : ℚ) + format.round (u * 2 ^ k)) ≤ 1 / 2 := round_le half (by simpa using rest₁)
    change corrected v (format.round (-v * ((roundEven (format.round (q * 2 ^ k)) : ℤ) : ℚ) + format.round (u * 2 ^ k)))
      (roundEven (format.round (q * 2 ^ k))) = _
    rw [none_, right, corrected, ite_eq_right (not_lt.mpr (le_trans (by linarith) r₀)), ite_eq_right (not_lt.mpr (r₁.trans (by linarith)))]
  have k₁ : -1 ≤ k := by omega
  have k₂ : k ≤ 53 := by split_ifs at top <;> omega
  -- The scaled operands are exact.
  have exactU : format.round (u * 2 ^ k) = u * 2 ^ k := round_short ⟨X, k - 52, by
    rw [abs_of_nonneg (by positivity)]; exact_mod_cast X₁.le, by omega, by
    rw [hu, mul_assoc, two_join]; push_cast; congr 2; ring⟩
  obtain ⟨n, count, gridQ⟩ := abs_roundTo_grid 53 (-1022) (Q * (1 + ε))
  change |format.round _| = _ at gridQ
  rw [← hq, abs_of_nonneg qNonneg, Spec.Numerics.ulp, abs_of_pos wPos] at gridQ
  have logLow : -2 ≤ Int.log 2 (Q * (1 + ε)) := (two_zpow_le_iff wPos _).mp (le_trans (by norm_num) wLow)
  rw [max_eq_left (by omega)] at gridQ
  have exactQ : format.round (q * 2 ^ k) = q * 2 ^ k := round_short ⟨n, Int.log 2 (Q * (1 + ε)) - (((53 : ℕ) : ℤ) - 1) + k, by
    rw [abs_of_nonneg (by positivity)]; exact_mod_cast count, by push_cast; omega, by
    rw [gridQ, mul_assoc, two_join]; push_cast; rfl⟩
  have near : |q * 2 ^ k - Q * 2 ^ k| ≤ 1 / 2 + 1 / 2 ^ 40 := by
    have ulpError := abs_roundTo_sub_le_half_ulp 53 (-1022) (Q * (1 + ε))
    change |format.round _ - _| ≤ _ at ulpError
    rw [← hq, Spec.Numerics.ulp, abs_of_pos wPos, max_eq_left (by omega)] at ulpError
    have unitK : (2 : ℚ) ^ (Int.log 2 (Q * (1 + ε)) - (((53 : ℕ) : ℤ) - 1)) * 2 ^ k ≤ 1 := by
      rw [two_join]
      refine (two_le (b := 0) ?_).trans_eq (zpow_zero _)
      split_ifs at top with less
      · have : Q * (1 + ε) < 2 ^ (0 : ℤ) := by
          have below : Q ≤ 1 - 2 ^ (-53 : ℤ) := by
            have gap : X + 1 ≤ Y := by
              rw [hu, hv, mul_lt_mul_iff_left₀ tinyUnit] at less
              exact_mod_cast less
            have gap' : (X : ℚ) + 1 ≤ Y := by exact_mod_cast gap
            have : u ≤ v - 2 ^ (-52 : ℤ) := by rw [hu, hv]; nlinarith
            rw [quotient, div_le_iff₀ vPos]
            have half : (2 : ℚ) ^ (-52 : ℤ) = 2 * 2 ^ (-53 : ℤ) := by norm_num
            have : (0 : ℚ) < 2 ^ (-53 : ℤ) := by positivity
            nlinarith
          rw [zpow_zero]
          have : (2 : ℚ) ^ (-53 : ℤ) = 1 / 2 ^ 53 := by norm_num
          rw [this] at below
          nlinarith
        have := (lt_two_zpow_iff wPos _).mp this
        push_cast
        omega
      · have : Q * (1 + ε) < 2 ^ (1 : ℤ) := by
          rw [unit] at Q₁
          rw [zpow_one]
          nlinarith
        have := (lt_two_zpow_iff wPos _).mp this
        push_cast
        omega
    have power : (2 : ℚ) ^ k ≤ 2 ^ 53 := (two_le k₂).trans_eq (by norm_num)
    have split : q * 2 ^ k - Q * 2 ^ k = (q - Q * (1 + ε)) * 2 ^ k + Q * ε * 2 ^ k := by ring
    rw [split]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_pos scale]
      refine (mul_le_mul_of_nonneg_right ulpError scale.le).trans ?_
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right unitK (by norm_num)
    · rw [abs_mul, abs_mul, abs_of_pos scale, abs_of_pos QPos]
      calc Q * |ε| * 2 ^ k ≤ 2 * (1 / 2 ^ 100) * 2 ^ 53 := by
            gcongr
            · linarith
            · exact small.trans e₁
        _ ≤ _ := by norm_num
  have i_eq : i = roundEven (q * 2 ^ k) := by rw [← exactQ]
  have iNear := abs_roundEven_sub_le (q * 2 ^ k)
  rw [← i_eq] at iNear
  have total : |(i : ℚ) - Q * 2 ^ k| ≤ 1 + 1 / 2 ^ 40 := by
    have := abs_sub_le (i : ℚ) (q * 2 ^ k) (Q * 2 ^ k)
    linarith
  rw [exactU]
  have rest : -v * (i : ℚ) + u * 2 ^ k = v * (Q * 2 ^ k - i) := by rw [uq]; ring
  have grid : -v * (i : ℚ) + u * 2 ^ k = ((X * 2 ^ (k + 1).toNat - 2 * Y * i : ℤ) : ℚ) * 2 ^ (-53 : ℤ) := by
    have double : (2 : ℚ) ^ (-52 : ℤ) = 2 * 2 ^ (-53 : ℤ) := by norm_num
    have shift : (2 : ℚ) ^ (k + 1).toNat = 2 * 2 ^ k := by
      rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_add_one₀ two_ne_zero]; ring
    rw [hu, hv]
    push_cast
    rw [shift, double]
    ring
  obtain ⟨sideHigh, sideLow⟩ := remainder_side v₀ v₂ grid
  unfold corrected
  rw [if_congr sideLow rfl (if_congr sideHigh rfl rfl)]
  rw [rest]
  set T := Q * 2 ^ k with scaled
  have high : v / 2 < v * (T - i) ↔ 1 / 2 < T - i := by
    rw [show v / 2 = v * (1 / 2) by ring, mul_lt_mul_iff_right₀ vPos]
  have low : v * (T - i) < -(v / 2) ↔ T - i < -(1 / 2) := by
    rw [show -(v / 2) = v * (-(1 / 2)) by ring, mul_lt_mul_iff_right₀ vPos]
  rw [if_congr low rfl (if_congr high rfl rfl)]
  have span := abs_le.mp total
  symm
  split_ifs with under above
  · refine roundEven_unique ?_ fun tie => ?_
    · push_cast; rw [abs_le]; constructor <;> norm_num at span ⊢ <;> linarith
    · push_cast at tie
      exfalso
      rcases abs_cases ((i : ℚ) - 1 - T) with h | h <;> norm_num at span <;> linarith
  · refine roundEven_unique ?_ fun tie => ?_
    · push_cast; rw [abs_le]; constructor <;> norm_num at span ⊢ <;> linarith
    · push_cast at tie
      exfalso
      rcases abs_cases ((i : ℚ) + 1 - T) with h | h <;> norm_num at span <;> linarith
  · rw [not_lt] at under above
    refine roundEven_unique (by rw [abs_le]; constructor <;> linarith) fun tie => ?_
    -- In the middle between two integers the quotient is a number of the format, so the estimate is exact.
    obtain ⟨N, middle⟩ : ∃ N : ℤ, 2 * T = 2 * N + 1 := by
      rcases abs_choice ((i : ℚ) - T) with h | h <;> rw [h] at tie
      · exact ⟨i - 1, by push_cast; linarith⟩
      · exact ⟨i, by linarith⟩
    have TPos : 0 < T := by positivity
    have power₁ : (2 : ℚ) ^ (k + 1) = 2 * 2 ^ k := by rw [zpow_add_one₀ two_ne_zero]; ring
    rcases le_or_gt k 51 with few | many
    · have exact : q = Q := by
        rw [hq]
        refine round_close ⟨2 * N + 1, -(k + 1), ?_, by omega, ?_⟩ QPos ((two_le (b := -1) (by norm_num)).trans (by
          rw [show (2 : ℚ) ^ (-1 : ℤ) = 1 / 2 by norm_num]; exact Q₀)) ?_
        · have size : (2 * N + 1 : ℚ) < 2 ^ 53 := by
            rw [← middle, scaled]
            have : (2 : ℚ) ^ k ≤ 2 ^ 51 := (two_le few).trans_eq (by norm_num)
            nlinarith
          have nonneg : (0 : ℚ) < 2 * N + 1 := by linarith
          have size' : (2 * N + 1 : ℤ) < 2 ^ 53 := by exact_mod_cast size
          have nonneg' : (0 : ℤ) < 2 * N + 1 := by exact_mod_cast nonneg
          rw [abs_of_pos nonneg']
          exact size'.le
        · rw [zpow_neg, power₁]
          push_cast
          rw [← middle, scaled]
          field_simp
        · rw [show Q * (1 + ε) - Q = ε * Q by ring, abs_mul, abs_of_pos QPos]
          gcongr
      have same : i = roundEven T := by rw [i_eq, exact]
      rw [same] at tie ⊢
      exact roundEven_tie T tie
    · exfalso
      have product : X * 2 ^ (k + 1).toNat = (2 * N + 1).toNat * Y := by
        have nonneg : (0 : ℚ) < 2 * N + 1 := by linarith
        have nonneg' : (0 : ℤ) < 2 * N + 1 := by exact_mod_cast nonneg
        have cast : (((2 * N + 1).toNat : ℕ) : ℚ) = 2 * N + 1 := by
          have : (((2 * N + 1).toNat : ℕ) : ℤ) = 2 * N + 1 := Int.toNat_of_nonneg nonneg'.le
          exact_mod_cast this
        have shift : (2 : ℚ) ^ (k + 1).toNat = 2 * 2 ^ k := by
          rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), power₁]
        have : (X : ℚ) * 2 ^ (k + 1).toNat = ((2 * N + 1).toNat : ℕ) * Y := by
          rw [cast, shift, ← middle, scaled, quotient, hu, hv]
          field_simp
        exact_mod_cast this
      have odd : Nat.Coprime (2 ^ 53) (2 * N + 1).toNat := by
        refine Nat.Coprime.pow_left 53 ?_
        rw [Nat.coprime_two_left, Nat.odd_iff]
        have nonneg : (0 : ℚ) < 2 * N + 1 := by linarith
        have nonneg' : (0 : ℤ) < 2 * N + 1 := by exact_mod_cast nonneg
        omega
      have divides : 2 ^ 53 ∣ (2 * N + 1).toNat * Y := by
        rw [← product]
        exact (Nat.pow_dvd_pow 2 (by omega)).mul_left X
      have := Nat.le_of_dvd (by omega) (odd.dvd_of_dvd_mul_left divides)
      omega

end AMDGPU.F64
