import AMDGPU.Reconstruct.Numerics.DyadicSpec
import AMDGPU.Reconstruct.Numerics.StandardModel

set_option linter.unusedSectionVars false

namespace AMDGPU.Reconstruct.Numerics

open Spec.Numerics

namespace Dy

section
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

@[simp] theorem toField_zero : (zero.toField : 𝕜) = 0 := by simp [toField, zero]
@[simp] theorem toField_one : (one.toField : 𝕜) = 1 := by simp [toField, one]
@[simp] theorem toField_pow2 (k : Int) : ((pow2 k).toField : 𝕜) = (2 : 𝕜) ^ k := by
  simp [toField, pow2]
@[simp] theorem toField_ofInt (n : Int) : ((ofInt n).toField : 𝕜) = (n : 𝕜) := by
  simp [toField, ofInt]
@[simp] theorem toField_neg (d : Dy) : (d.neg.toField : 𝕜) = -(d.toField : 𝕜) := by
  simp [toField, neg]

theorem toField_abs (d : Dy) : (d.abs.toField : 𝕜) = |(d.toField : 𝕜)| := by
  have hpow : (0 : 𝕜) < (2 : 𝕜) ^ d.e := zpow_pos (by norm_num) _
  simp only [toField, abs, abs_mul, abs_of_pos hpow]
  congr 1
  rw [← Int.cast_abs, Int.abs_eq_natAbs]

private theorem two_zpow_pos (k : Int) : (0 : 𝕜) < (2 : 𝕜) ^ k := zpow_pos (by norm_num) k

private theorem two_nat_pow_cast {k : Int} (hk : 0 ≤ k) :
    (((2 : Nat) ^ k.toNat : Int) : 𝕜) = (2 : 𝕜) ^ k := by
  have h1 : (((2 : Nat) ^ k.toNat : Int) : 𝕜) = ((2 : 𝕜) ^ k.toNat) := by push_cast; rfl
  rw [h1, ← zpow_natCast, Int.toNat_of_nonneg hk]

theorem toField_mul (a b : Dy) : ((a.mul b).toField : 𝕜) = (a.toField : 𝕜) * (b.toField : 𝕜) := by
  unfold mul
  split_ifs with h
  · simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with ha | hb
    · simp [toField, zero, ha]
    · simp [toField, zero, hb]
  · simp only [toField, zpow_add₀ (two_ne_zero : (2 : 𝕜) ≠ 0)]
    push_cast; ring

theorem toField_add (a b : Dy) : ((a.add b).toField : 𝕜) = (a.toField : 𝕜) + (b.toField : 𝕜) := by
  unfold add
  split_ifs with ha hb hab
  · simp only [beq_iff_eq] at ha; simp [toField, ha]
  · simp only [beq_iff_eq] at hb; simp [toField, hb]
  · have hnn : 0 ≤ b.e - a.e := by omega
    simp only [toField]
    push_cast
    rw [← zpow_natCast, Int.toNat_of_nonneg hnn]
    have hpow : (2 : 𝕜) ^ (b.e - a.e) * (2 : 𝕜) ^ a.e = (2 : 𝕜) ^ b.e := by
      rw [← zpow_add₀ two_ne_zero]; congr 1; omega
    calc ((a.m : 𝕜) + (b.m : 𝕜) * (2 : 𝕜) ^ (b.e - a.e)) * (2 : 𝕜) ^ a.e
        = (a.m : 𝕜) * (2 : 𝕜) ^ a.e + (b.m : 𝕜) * ((2 : 𝕜) ^ (b.e - a.e) * (2 : 𝕜) ^ a.e) := by ring
      _ = (a.m : 𝕜) * (2 : 𝕜) ^ a.e + (b.m : 𝕜) * (2 : 𝕜) ^ b.e := by rw [hpow]
  · have hnn : 0 ≤ a.e - b.e := by omega
    simp only [toField]
    push_cast
    rw [← zpow_natCast, Int.toNat_of_nonneg hnn]
    have hpow : (2 : 𝕜) ^ (a.e - b.e) * (2 : 𝕜) ^ b.e = (2 : 𝕜) ^ a.e := by
      rw [← zpow_add₀ two_ne_zero]; congr 1; omega
    calc ((a.m : 𝕜) * (2 : 𝕜) ^ (a.e - b.e) + (b.m : 𝕜)) * (2 : 𝕜) ^ b.e
        = (a.m : 𝕜) * ((2 : 𝕜) ^ (a.e - b.e) * (2 : 𝕜) ^ b.e) + (b.m : 𝕜) * (2 : 𝕜) ^ b.e := by ring
      _ = (a.m : 𝕜) * (2 : 𝕜) ^ a.e + (b.m : 𝕜) * (2 : 𝕜) ^ b.e := by rw [hpow]

theorem toField_sub (a b : Dy) : ((a.sub b).toField : 𝕜) = (a.toField : 𝕜) - (b.toField : 𝕜) := by
  simp [sub, toField_add, toField_neg, sub_eq_add_neg]

theorem le_sound {a b : Dy} (h : a.le b = true) : (a.toField : 𝕜) ≤ (b.toField : 𝕜) := by
  unfold le at h
  split_ifs at h with ha hb hab
  · simp only [beq_iff_eq] at ha
    simp only [decide_eq_true_eq] at h
    have hb0 : (0 : 𝕜) ≤ (b.m : 𝕜) := by exact_mod_cast h
    simp only [toField, ha, Int.cast_zero, zero_mul]
    exact mul_nonneg hb0 (two_zpow_pos b.e).le
  · simp only [beq_iff_eq] at hb
    simp only [decide_eq_true_eq] at h
    have ha0 : (a.m : 𝕜) ≤ 0 := by exact_mod_cast h
    simp only [toField, hb, Int.cast_zero, zero_mul]
    exact mul_nonpos_of_nonpos_of_nonneg ha0 (two_zpow_pos a.e).le
  · simp only [decide_eq_true_eq] at h
    have hnn : 0 ≤ b.e - a.e := by omega
    have hK : (a.m : 𝕜) ≤ (b.m : 𝕜) * (((2 : Nat) ^ (b.e - a.e).toNat : Int) : 𝕜) := by
      exact_mod_cast h
    rw [two_nat_pow_cast hnn] at hK
    have hmul := mul_le_mul_of_nonneg_right hK (two_zpow_pos a.e).le
    have hpow : (2 : 𝕜) ^ (b.e - a.e) * (2 : 𝕜) ^ a.e = (2 : 𝕜) ^ b.e := by
      rw [← zpow_add₀ two_ne_zero]; congr 1; omega
    simp only [toField]
    linarith [show (b.m : 𝕜) * (2 : 𝕜) ^ (b.e - a.e) * (2 : 𝕜) ^ a.e = (b.m : 𝕜) * (2 : 𝕜) ^ b.e by
      rw [mul_assoc, hpow]]
  · simp only [decide_eq_true_eq] at h
    have hnn : 0 ≤ a.e - b.e := by omega
    have hK : (a.m : 𝕜) * (((2 : Nat) ^ (a.e - b.e).toNat : Int) : 𝕜) ≤ (b.m : 𝕜) := by
      exact_mod_cast h
    rw [two_nat_pow_cast hnn] at hK
    have hmul := mul_le_mul_of_nonneg_right hK (two_zpow_pos b.e).le
    have hpow : (2 : 𝕜) ^ (a.e - b.e) * (2 : 𝕜) ^ b.e = (2 : 𝕜) ^ a.e := by
      rw [← zpow_add₀ two_ne_zero]; congr 1; omega
    simp only [toField]
    linarith [show (a.m : 𝕜) * (2 : 𝕜) ^ (a.e - b.e) * (2 : 𝕜) ^ b.e = (a.m : 𝕜) * (2 : 𝕜) ^ a.e by
      rw [mul_assoc, hpow]]

theorem lt_sound {a b : Dy} (h : a.lt b = true) : (a.toField : 𝕜) < (b.toField : 𝕜) := by
  unfold lt at h
  split_ifs at h with ha hb hab
  · simp only [beq_iff_eq] at ha
    simp only [decide_eq_true_eq] at h
    have hb0 : (0 : 𝕜) < (b.m : 𝕜) := by exact_mod_cast h
    simp only [toField, ha, Int.cast_zero, zero_mul]
    exact mul_pos hb0 (two_zpow_pos b.e)
  · simp only [beq_iff_eq] at hb
    simp only [decide_eq_true_eq] at h
    have ha0 : (a.m : 𝕜) < 0 := by exact_mod_cast h
    simp only [toField, hb, Int.cast_zero, zero_mul]
    exact mul_neg_of_neg_of_pos ha0 (two_zpow_pos a.e)
  · simp only [decide_eq_true_eq] at h
    have hnn : 0 ≤ b.e - a.e := by omega
    have hK : (a.m : 𝕜) < (b.m : 𝕜) * (((2 : Nat) ^ (b.e - a.e).toNat : Int) : 𝕜) := by
      exact_mod_cast h
    rw [two_nat_pow_cast hnn] at hK
    have hmul := mul_lt_mul_of_pos_right hK (two_zpow_pos a.e)
    have hpow : (2 : 𝕜) ^ (b.e - a.e) * (2 : 𝕜) ^ a.e = (2 : 𝕜) ^ b.e := by
      rw [← zpow_add₀ two_ne_zero]; congr 1; omega
    simp only [toField]
    linarith [show (b.m : 𝕜) * (2 : 𝕜) ^ (b.e - a.e) * (2 : 𝕜) ^ a.e = (b.m : 𝕜) * (2 : 𝕜) ^ b.e by
      rw [mul_assoc, hpow]]
  · simp only [decide_eq_true_eq] at h
    have hnn : 0 ≤ a.e - b.e := by omega
    have hK : (a.m : 𝕜) * (((2 : Nat) ^ (a.e - b.e).toNat : Int) : 𝕜) < (b.m : 𝕜) := by
      exact_mod_cast h
    rw [two_nat_pow_cast hnn] at hK
    have hmul := mul_lt_mul_of_pos_right hK (two_zpow_pos b.e)
    have hpow : (2 : 𝕜) ^ (a.e - b.e) * (2 : 𝕜) ^ b.e = (2 : 𝕜) ^ a.e := by
      rw [← zpow_add₀ two_ne_zero]; congr 1; omega
    simp only [toField]
    linarith [show (a.m : 𝕜) * (2 : 𝕜) ^ (a.e - b.e) * (2 : 𝕜) ^ b.e = (a.m : 𝕜) * (2 : 𝕜) ^ a.e by
      rw [mul_assoc, hpow]]

theorem nonneg_sound {a : Dy} (h : a.nonneg = true) : (0 : 𝕜) ≤ (a.toField : 𝕜) := by
  simp only [nonneg, decide_eq_true_eq] at h
  have hK : (0 : 𝕜) ≤ (a.m : 𝕜) := by exact_mod_cast h
  exact mul_nonneg hK (two_zpow_pos a.e).le

theorem pos_sound {a : Dy} (h : a.pos = true) : (0 : 𝕜) < (a.toField : 𝕜) := by
  simp only [pos, decide_eq_true_eq] at h
  have hK : (0 : 𝕜) < (a.m : 𝕜) := by exact_mod_cast h
  exact mul_pos hK (two_zpow_pos a.e)

theorem le_false_sound {a b : Dy} (h : a.le b = false) : (b.toField : 𝕜) < (a.toField : 𝕜) := by
  unfold le at h
  split_ifs at h with ha hb hab
  · simp only [beq_iff_eq] at ha
    simp only [decide_eq_false_iff_not, not_le] at h
    have hb0 : (b.m : 𝕜) < 0 := by exact_mod_cast h
    simp only [toField, ha, Int.cast_zero, zero_mul]
    exact mul_neg_of_neg_of_pos hb0 (two_zpow_pos b.e)
  · simp only [beq_iff_eq] at hb
    simp only [decide_eq_false_iff_not, not_le] at h
    have ha0 : (0 : 𝕜) < (a.m : 𝕜) := by exact_mod_cast h
    simp only [toField, hb, Int.cast_zero, zero_mul]
    exact mul_pos ha0 (two_zpow_pos a.e)
  · simp only [decide_eq_false_iff_not, not_le] at h
    have hnn : 0 ≤ b.e - a.e := by omega
    have hK : (b.m : 𝕜) * (((2 : Nat) ^ (b.e - a.e).toNat : Int) : 𝕜) < (a.m : 𝕜) := by
      exact_mod_cast h
    rw [two_nat_pow_cast hnn] at hK
    have hmul := mul_lt_mul_of_pos_right hK (two_zpow_pos a.e)
    have hpow : (2 : 𝕜) ^ (b.e - a.e) * (2 : 𝕜) ^ a.e = (2 : 𝕜) ^ b.e := by
      rw [← zpow_add₀ two_ne_zero]; congr 1; omega
    simp only [toField]
    linarith [show (b.m : 𝕜) * (2 : 𝕜) ^ (b.e - a.e) * (2 : 𝕜) ^ a.e = (b.m : 𝕜) * (2 : 𝕜) ^ b.e by
      rw [mul_assoc, hpow]]
  · simp only [decide_eq_false_iff_not, not_le] at h
    have hnn : 0 ≤ a.e - b.e := by omega
    have hK : (b.m : 𝕜) < (a.m : 𝕜) * (((2 : Nat) ^ (a.e - b.e).toNat : Int) : 𝕜) := by
      exact_mod_cast h
    rw [two_nat_pow_cast hnn] at hK
    have hmul := mul_lt_mul_of_pos_right hK (two_zpow_pos b.e)
    have hpow : (2 : 𝕜) ^ (a.e - b.e) * (2 : 𝕜) ^ b.e = (2 : 𝕜) ^ a.e := by
      rw [← zpow_add₀ two_ne_zero]; congr 1; omega
    simp only [toField]
    linarith [show (a.m : 𝕜) * (2 : 𝕜) ^ (a.e - b.e) * (2 : 𝕜) ^ b.e = (a.m : 𝕜) * (2 : 𝕜) ^ a.e by
      rw [mul_assoc, hpow]]

theorem toField_max (a b : Dy) : ((a.max b).toField : 𝕜) = Max.max (a.toField : 𝕜) (b.toField : 𝕜) := by
  unfold max
  cases h : a.le b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact (max_eq_left (le_false_sound h).le).symm
  · simp only [↓reduceIte]
    exact (max_eq_right (le_sound h)).symm

theorem toField_min (a b : Dy) : ((a.min b).toField : 𝕜) = Min.min (a.toField : 𝕜) (b.toField : 𝕜) := by
  unfold min
  cases h : a.le b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact (min_eq_right (le_false_sound h).le).symm
  · simp only [↓reduceIte]
    exact (min_eq_left (le_sound h)).symm

theorem leRat_sound {a : Dy} {q : ℚ} (h : a.leRat q = true) : (a.toField : 𝕜) ≤ (q : 𝕜) := by
  have hdenPos : (0 : 𝕜) < (q.den : 𝕜) := Nat.cast_pos.mpr q.pos
  have hqCast : (q : 𝕜) = (q.num : 𝕜) / (q.den : 𝕜) := Rat.cast_def q
  rw [hqCast, le_div_iff₀ hdenPos]
  unfold leRat at h
  split_ifs at h with he
  · simp only [decide_eq_true_eq] at h
    have hK : (a.m : 𝕜) * (((2 : Nat) ^ a.e.toNat : Int) : 𝕜) * (q.den : 𝕜) ≤ (q.num : 𝕜) := by
      exact_mod_cast h
    rw [two_nat_pow_cast he] at hK
    simpa [toField] using hK
  · simp only [decide_eq_true_eq] at h
    have hnn : 0 ≤ -a.e := by omega
    have hK : (a.m : 𝕜) * (q.den : 𝕜) ≤ (q.num : 𝕜) * (((2 : Nat) ^ (-a.e).toNat : Int) : 𝕜) := by
      exact_mod_cast h
    rw [two_nat_pow_cast hnn] at hK
    have hmul := mul_le_mul_of_nonneg_right hK (two_zpow_pos a.e).le
    have hpow : (2 : 𝕜) ^ (-a.e) * (2 : 𝕜) ^ a.e = 1 := by
      rw [← zpow_add₀ two_ne_zero, neg_add_cancel, zpow_zero]
    simp only [toField]
    calc (a.m : 𝕜) * (2 : 𝕜) ^ a.e * (q.den : 𝕜)
        = (a.m : 𝕜) * (q.den : 𝕜) * (2 : 𝕜) ^ a.e := by ring
      _ ≤ (q.num : 𝕜) * (2 : 𝕜) ^ (-a.e) * (2 : 𝕜) ^ a.e := hmul
      _ = (q.num : 𝕜) := by rw [mul_assoc, hpow, mul_one]

theorem ratLe_sound {q : ℚ} {a : Dy} (h : ratLe q a = true) : (q : 𝕜) ≤ (a.toField : 𝕜) := by
  have hdenPos : (0 : 𝕜) < (q.den : 𝕜) := Nat.cast_pos.mpr q.pos
  have hqCast : (q : 𝕜) = (q.num : 𝕜) / (q.den : 𝕜) := Rat.cast_def q
  rw [hqCast, div_le_iff₀ hdenPos]
  unfold ratLe at h
  split_ifs at h with he
  · simp only [decide_eq_true_eq] at h
    have hK : (q.num : 𝕜) ≤ (a.m : 𝕜) * (((2 : Nat) ^ a.e.toNat : Int) : 𝕜) * (q.den : 𝕜) := by
      exact_mod_cast h
    rw [two_nat_pow_cast he] at hK
    simpa [toField] using hK
  · simp only [decide_eq_true_eq] at h
    have hnn : 0 ≤ -a.e := by omega
    have hK : (q.num : 𝕜) * (((2 : Nat) ^ (-a.e).toNat : Int) : 𝕜) ≤ (a.m : 𝕜) * (q.den : 𝕜) := by
      exact_mod_cast h
    rw [two_nat_pow_cast hnn] at hK
    have hmul := mul_le_mul_of_nonneg_right hK (two_zpow_pos a.e).le
    have hpow : (2 : 𝕜) ^ (-a.e) * (2 : 𝕜) ^ a.e = 1 := by
      rw [← zpow_add₀ two_ne_zero, neg_add_cancel, zpow_zero]
    simp only [toField]
    calc (q.num : 𝕜) = (q.num : 𝕜) * (2 : 𝕜) ^ (-a.e) * (2 : 𝕜) ^ a.e := by rw [mul_assoc, hpow, mul_one]
      _ ≤ (a.m : 𝕜) * (q.den : 𝕜) * (2 : 𝕜) ^ a.e := hmul
      _ = (a.m : 𝕜) * (2 : 𝕜) ^ a.e * (q.den : 𝕜) := by ring

theorem leRatLinear_sound {lhs mag : Dy} {atol rtol : ℚ} (h : leRatLinear lhs mag atol rtol = true) :
    (lhs.toField : 𝕜) ≤ (atol : 𝕜) + (rtol : 𝕜) * (mag.toField : 𝕜) := by
  unfold leRatLinear at h
  dsimp only at h
  simp only [decide_eq_true_eq] at h
  set eMin : Int := if lhs.e ≤ mag.e then (if lhs.e ≤ 0 then lhs.e else 0) else (if mag.e ≤ 0 then mag.e else 0)
  have heL : 0 ≤ lhs.e - eMin := by dsimp only [eMin]; split_ifs <;> omega
  have heM : 0 ≤ mag.e - eMin := by dsimp only [eMin]; split_ifs <;> omega
  have he0 : 0 ≤ -eMin := by dsimp only [eMin]; split_ifs <;> omega
  have hdA : (0 : 𝕜) < (atol.den : 𝕜) := Nat.cast_pos.mpr atol.pos
  have hdR : (0 : 𝕜) < (rtol.den : 𝕜) := Nat.cast_pos.mpr rtol.pos
  have hK : (lhs.m : 𝕜) * (((2 : Nat) ^ (lhs.e - eMin).toNat : Int) : 𝕜) * (atol.den : 𝕜) * (rtol.den : 𝕜) ≤
      (atol.num : 𝕜) * (rtol.den : 𝕜) * (((2 : Nat) ^ (-eMin).toNat : Int) : 𝕜) +
      (rtol.num : 𝕜) * (atol.den : 𝕜) * (mag.m : 𝕜) * (((2 : Nat) ^ (mag.e - eMin).toNat : Int) : 𝕜) := by
    exact_mod_cast h
  rw [two_nat_pow_cast heL, two_nat_pow_cast he0, two_nat_pow_cast heM] at hK
  have hmul := mul_le_mul_of_nonneg_right hK (two_zpow_pos eMin).le
  have hL : (2 : 𝕜) ^ (lhs.e - eMin) * (2 : 𝕜) ^ eMin = (2 : 𝕜) ^ lhs.e := by
    rw [← zpow_add₀ two_ne_zero]; congr 1; omega
  have hM : (2 : 𝕜) ^ (mag.e - eMin) * (2 : 𝕜) ^ eMin = (2 : 𝕜) ^ mag.e := by
    rw [← zpow_add₀ two_ne_zero]; congr 1; omega
  have h0 : (2 : 𝕜) ^ (-eMin) * (2 : 𝕜) ^ eMin = 1 := by
    rw [← zpow_add₀ two_ne_zero, neg_add_cancel, zpow_zero]
  have hscaled : (lhs.toField : 𝕜) * ((atol.den : 𝕜) * (rtol.den : 𝕜)) ≤
      ((atol : 𝕜) + (rtol : 𝕜) * (mag.toField : 𝕜)) * ((atol.den : 𝕜) * (rtol.den : 𝕜)) := by
    have hA : (atol : 𝕜) * (atol.den : 𝕜) = (atol.num : 𝕜) := by
      rw [Rat.cast_def, div_mul_cancel₀ _ hdA.ne']
    have hR : (rtol : 𝕜) * (rtol.den : 𝕜) = (rtol.num : 𝕜) := by
      rw [Rat.cast_def, div_mul_cancel₀ _ hdR.ne']
    have hLHS : (lhs.toField : 𝕜) * ((atol.den : 𝕜) * (rtol.den : 𝕜)) =
        (lhs.m : 𝕜) * (2 : 𝕜) ^ (lhs.e - eMin) * (atol.den : 𝕜) * (rtol.den : 𝕜) * (2 : 𝕜) ^ eMin := by
      simp only [toField]; rw [← hL]; ring
    have hRHS : ((atol : 𝕜) + (rtol : 𝕜) * (mag.toField : 𝕜)) * ((atol.den : 𝕜) * (rtol.den : 𝕜)) =
        ((atol.num : 𝕜) * (rtol.den : 𝕜) * (2 : 𝕜) ^ (-eMin) +
          (rtol.num : 𝕜) * (atol.den : 𝕜) * (mag.m : 𝕜) * (2 : 𝕜) ^ (mag.e - eMin)) * (2 : 𝕜) ^ eMin := by
      calc ((atol : 𝕜) + (rtol : 𝕜) * (mag.toField : 𝕜)) * ((atol.den : 𝕜) * (rtol.den : 𝕜))
          = ((atol : 𝕜) * (atol.den : 𝕜)) * (rtol.den : 𝕜) +
            ((rtol : 𝕜) * (rtol.den : 𝕜)) * (atol.den : 𝕜) * (mag.toField : 𝕜) := by ring
        _ = (atol.num : 𝕜) * (rtol.den : 𝕜) * 1 +
            (rtol.num : 𝕜) * (atol.den : 𝕜) * ((mag.m : 𝕜) * (2 : 𝕜) ^ mag.e) := by
            rw [hA, hR, mul_one]; simp [toField]
        _ = (atol.num : 𝕜) * (rtol.den : 𝕜) * ((2 : 𝕜) ^ (-eMin) * (2 : 𝕜) ^ eMin) +
            (rtol.num : 𝕜) * (atol.den : 𝕜) * ((mag.m : 𝕜) * ((2 : 𝕜) ^ (mag.e - eMin) * (2 : 𝕜) ^ eMin)) := by
            rw [h0, hM]
        _ = _ := by ring
    rw [hLHS, hRHS]; exact hmul
  exact le_of_mul_le_mul_right hscaled (mul_pos hdA hdR)

theorem nearestUnit_toField (F : FloatFormat) :
    ((nearestUnit F).toField : 𝕜) = (2 : 𝕜) ^ (-(F.p : ℤ)) := by
  simp [nearestUnit, toField]

theorem subnormal_toField (F : FloatFormat) :
    ((subnormal F).toField : 𝕜) = (2 : 𝕜) ^ (F.emin - F.p + 1) := by
  simp [subnormal, toField]

theorem flushUnit_toField (F : FloatFormat) (ftz : Bool) :
    ((flushUnit F ftz).toField : 𝕜) = if ftz then (2 : 𝕜) ^ F.emin else 0 := by
  cases ftz <;> simp [flushUnit, toField, zero]

theorem flushEta_toField (F : FloatFormat) (ftz : Bool) :
    ((flushEta F ftz).toField : 𝕜) = (2 : 𝕜) ^ (F.emin - F.p + 1) + (if ftz then (2 : 𝕜) ^ F.emin else 0) := by
  simp [flushEta, toField_add, subnormal_toField, flushUnit_toField]

theorem maxFinite_toField [FloorRing 𝕜] (F : FloatFormat) :
    ((maxFinite F).toField : 𝕜) = F.maxFinite := by
  unfold maxFinite FloatFormat.maxFinite toField
  have hmb : (2 : 𝕜) ^ (F.mbits + 1 : ℕ) * (2 : 𝕜) ^ (-(F.mbits : ℤ)) = 2 := by
    rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]
    push_cast
    rw [show (F.mbits : ℤ) + 1 + -(F.mbits : ℤ) = 1 by ring, zpow_one]
  have hexp : (2 : 𝕜) ^ (F.emax - (F.mbits : ℤ)) = (2 : 𝕜) ^ (-(F.mbits : ℤ)) * (2 : 𝕜) ^ F.emax := by
    rw [← zpow_add₀ two_ne_zero]; congr 1; ring
  rw [hexp]
  cases hnf : F.nonFinite <;> simp only [beq_self_eq_true, reduceCtorEq, beq_iff_eq, ↓reduceIte] <;>
    push_cast <;> linear_combination (2 : 𝕜) ^ F.emax * hmb

end

end Dy

theorem dyadic_arithmetic_expected : DyadicArithmeticExpected := by
  intro 𝕜 _ _ _ a b k
  exact ⟨Dy.toField_zero, Dy.toField_one, Dy.toField_pow2 k, Dy.toField_ofInt k, Dy.toField_neg a,
    Dy.toField_abs a, Dy.toField_mul a b, Dy.toField_add a b, Dy.toField_sub a b,
    Dy.toField_max a b, Dy.toField_min a b⟩

theorem Dy.le_iff {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] (a b : Dy) :
    a.le b = true ↔ (a.toField : 𝕜) ≤ b.toField := by
  refine ⟨Dy.le_sound, fun le => ?_⟩
  by_contra no
  exact absurd (Dy.le_false_sound (𝕜 := 𝕜) (Bool.eq_false_iff.mpr no)) (not_lt.mpr le)

theorem Dy.lt_eq_not_le (a b : Dy) : a.lt b = !b.le a := by
  unfold Dy.lt Dy.le
  by_cases ha : a.m = 0 <;> by_cases hb : b.m = 0 <;> simp [ha, hb, ← decide_not, not_le]
  rcases lt_trichotomy a.e b.e with lt | eq | gt
  · simp only [lt.le, not_le.mpr lt, ite_true, ite_false, ← not_le, decide_not]
  · simp only [eq, le_refl, ite_true, sub_self, Int.toNat_zero, pow_zero, mul_one, ← not_le,
      decide_not]
  · simp only [gt.le, not_le.mpr gt, ite_true, ite_false, ← not_le, decide_not]

theorem dyadic_order_expected : DyadicOrderExpected := by
  intro 𝕜 _ _ _ a b
  have power := Dy.two_zpow_pos (𝕜 := 𝕜) a.e
  refine ⟨Dy.le_iff a b, ?_, ?_, ?_, ?_⟩
  · rw [Dy.lt_eq_not_le, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, Dy.le_iff (𝕜 := 𝕜), not_le]
  · rw [Dy.eqVal, Bool.and_eq_true, Dy.le_iff (𝕜 := 𝕜), Dy.le_iff (𝕜 := 𝕜), le_antisymm_iff]
  · rw [Dy.nonneg, decide_eq_true_eq, Dy.toField, mul_nonneg_iff_of_pos_right power]
    exact_mod_cast Iff.rfl
  · rw [Dy.pos, decide_eq_true_eq, Dy.toField, mul_pos_iff_of_pos_right power]
    exact_mod_cast Iff.rfl

theorem dyadic_rational_expected : DyadicRationalExpected := by
  intro 𝕜 _ _ _ a mag q atol rtol
  exact ⟨Dy.leRat_sound, Dy.ratLe_sound, Dy.leRatLinear_sound⟩

theorem dyadic_format_expected : DyadicFormatExpected := by
  intro 𝕜 _ _ _ _ F flush
  exact ⟨Dy.nearestUnit_toField F, Dy.subnormal_toField F, Dy.flushUnit_toField F flush,
    Dy.flushEta_toField F flush, Dy.maxFinite_toField F⟩

theorem dyadic_register_expected : DyadicRegisterExpected := by
  intro bits
  unfold F32.number? F32.decode Dy.ofWord?
  dsimp only
  generalize (bits.extractLsb' 23 8).toNat = exponent
  generalize (bits.extractLsb' 0 23).toNat = fraction
  generalize bits.getLsbD 31 = negative
  by_cases top : exponent = 255
  · by_cases zero : fraction = 0 <;> simp [top, zero]
  rw [ite_eq_right top, ite_eq_right top]
  by_cases bottom : exponent = 0
  · rw [ite_eq_left bottom, ite_eq_left bottom]
    cases negative <;> simp [F32.signed, Dy.toField]
  · rw [ite_eq_right bottom, ite_eq_right bottom]
    cases negative <;> simp only [F32.signed, Dy.toField, Option.map_some, Bool.false_eq_true,
      ite_true, ite_false] <;> push_cast <;> congr 1 <;> ring

theorem dyadic_model_expected : DyadicModelExpected := by
  constructor
  · norm_num [Dy.toField, Dy.nearestUnit, FloatFormat.p, FloatFormat.fp32, unit32]
  · norm_num [Dy.toField, eta32]

end AMDGPU.Reconstruct.Numerics
