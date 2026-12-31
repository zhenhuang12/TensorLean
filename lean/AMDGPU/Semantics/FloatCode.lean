import AMDGPU.Semantics.FloatCodeSpec
import AMDGPU.Semantics.FloatArith
import Mathlib.Tactic.LinearCombination

namespace AMDGPU.FloatCode

open Spec.Numerics Rounding

/-! ### Fields -/

theorem width_eq (F : FloatFormat) : width F = F.mbits + F.ebits + 1 := by unfold width; omega

theorem ofFields_toNat (F : FloatFormat) (negative : Bool) {exponent fraction : ℕ}
    (he : exponent < 2 ^ F.ebits) (hf : fraction < 2 ^ F.mbits) :
    (ofFields F negative exponent fraction).toNat =
      (if negative then 1 else 0) * 2 ^ (F.mbits + F.ebits) + (exponent * 2 ^ F.mbits + fraction) ∧
    exponent * 2 ^ F.mbits + fraction < 2 ^ (F.mbits + F.ebits) := by
  have inner : exponent * 2 ^ F.mbits + fraction < 2 ^ (F.mbits + F.ebits) := by
    calc _ < (exponent + 1) * 2 ^ F.mbits := by rw [add_mul, one_mul]; omega
      _ ≤ 2 ^ F.ebits * 2 ^ F.mbits := Nat.mul_le_mul_right _ he
      _ = _ := by rw [mul_comm, ← pow_add]
  refine ⟨?_, inner⟩
  rw [ofFields, BitVec.toNat_ofNat, add_assoc, Nat.mod_eq_of_lt]
  rw [width_eq, pow_succ]
  cases negative <;> simp <;> omega

theorem decode_ofFields (F : FloatFormat) (negative : Bool) {exponent fraction : ℕ}
    (he : exponent < 2 ^ F.ebits) (hf : fraction < 2 ^ F.mbits) :
    decode F (ofFields F negative exponent fraction) = valueOf F negative exponent fraction := by
  obtain ⟨value, inner⟩ := ofFields_toNat F negative he hf
  have pos : 0 < 2 ^ F.mbits := by positivity
  have sign : (ofFields F negative exponent fraction).toNat / 2 ^ (F.mbits + F.ebits) =
      if negative then 1 else 0 := by
    rw [value, mul_comm, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt inner, add_zero]
  have whole : (if negative then 1 else 0) * 2 ^ (F.mbits + F.ebits) +
      (exponent * 2 ^ F.mbits + fraction) =
      ((if negative then 1 else 0) * 2 ^ F.ebits + exponent) * 2 ^ F.mbits + fraction := by
    rw [pow_add]; ring
  have low : (ofFields F negative exponent fraction).toNat % 2 ^ F.mbits = fraction := by
    rw [value, whole, Nat.mul_add_mod', Nat.mod_eq_of_lt hf]
  have middle : (ofFields F negative exponent fraction).toNat / 2 ^ F.mbits % 2 ^ F.ebits =
      exponent := by
    rw [value, whole, mul_comm _ (2 ^ F.mbits), Nat.mul_add_div pos, Nat.div_eq_of_lt hf, add_zero,
      Nat.mul_add_mod', Nat.mod_eq_of_lt he]
  rw [decode, sign, low, middle]
  cases negative <;> simp

/-- Every code is the code of its fields. -/
theorem exists_fields (F : FloatFormat) (code : BitVec (width F)) :
    ∃ negative exponent fraction, exponent < 2 ^ F.ebits ∧ fraction < 2 ^ F.mbits ∧
      code = ofFields F negative exponent fraction := by
  have bound : code.toNat < 2 ^ (F.mbits + F.ebits + 1) :=
    lt_of_lt_of_eq code.isLt (by rw [width_eq])
  rw [pow_succ] at bound
  refine ⟨decide (code.toNat / 2 ^ (F.mbits + F.ebits) = 1),
    code.toNat / 2 ^ F.mbits % 2 ^ F.ebits, code.toNat % 2 ^ F.mbits,
    Nat.mod_lt _ (by positivity), Nat.mod_lt _ (by positivity), ?_⟩
  have high : code.toNat / 2 ^ (F.mbits + F.ebits) < 2 := Nat.div_lt_of_lt_mul bound
  have sign : (if decide (code.toNat / 2 ^ (F.mbits + F.ebits) = 1) then 1 else 0) =
      code.toNat / 2 ^ (F.mbits + F.ebits) := by
    generalize code.toNat / 2 ^ (F.mbits + F.ebits) = s at high ⊢
    rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;> rfl
  apply BitVec.eq_of_toNat_eq
  rw [(ofFields_toNat F _ (Nat.mod_lt _ (by positivity)) (Nat.mod_lt _ (by positivity))).1, sign,
    pow_add, ← Nat.div_div_eq_div_mul]
  have outer := Nat.div_add_mod (code.toNat / 2 ^ F.mbits) (2 ^ F.ebits)
  have inner := Nat.div_add_mod code.toNat (2 ^ F.mbits)
  generalize code.toNat / 2 ^ F.mbits / 2 ^ F.ebits = s at *
  generalize code.toNat / 2 ^ F.mbits % 2 ^ F.ebits = e at *
  generalize code.toNat % 2 ^ F.mbits = f at *
  rw [← inner, ← outer]
  ring

/-! ### Finite values -/

theorem valueOf_finite {F : FloatFormat} {negative s : Bool} {exponent fraction : ℕ} {q : ℚ}
    (h : valueOf F negative exponent fraction = .finite s q) :
    s = negative ∧ q = magnitudeOf F exponent fraction ∧
      ¬(F.nonFinite = .fnuz ∧ negative ∧ exponent = 0 ∧ fraction = 0) := by
  have shape : valueOf F negative exponent fraction = .finite s q →
      s = negative ∧ q = magnitudeOf F exponent fraction := by
    simp only [valueOf]
    split <;> (try split_ifs) <;> simp_all [eq_comm]
  refine ⟨(shape h).1, (shape h).2, ?_⟩
  rintro ⟨kind, sign, rfl, rfl⟩
  simp [valueOf, kind, sign] at h

theorem floor_div (n : ℕ) (k : ℤ) : ⌊(n : ℚ) * 2 ^ k / 2 ^ k⌋.toNat = n := by
  rw [mul_div_cancel_right₀ _ (two_zpow_pos k).ne', Int.floor_natCast, Int.toNat_natCast]

theorem encode_magnitudeOf (F : FloatFormat) (negative : Bool) {exponent fraction : ℕ}
    (hf : fraction < 2 ^ F.mbits)
    (zero : ¬(F.nonFinite = .fnuz ∧ negative ∧ exponent = 0 ∧ fraction = 0)) :
    encode F negative (magnitudeOf F exponent fraction) = ofFields F negative exponent fraction := by
  have hf' : (fraction : ℚ) < 2 ^ F.mbits := by exact_mod_cast hf
  have power (k : ℤ) : (2 : ℚ) ^ F.mbits * 2 ^ (k - F.mbits) = 2 ^ k := by
    rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]
    congr 1
    ring
  unfold magnitudeOf
  by_cases bottom : exponent = 0
  · subst bottom
    rw [ite_eq_left rfl, encode]
    by_cases none : fraction = 0
    · subst none
      simp only [Nat.cast_zero, zero_mul, ite_true]
      congr 1
      cases negative <;> simp_all
    · have pos : 0 < fraction := Nat.pos_of_ne_zero none
      have nonzero : (fraction : ℚ) * 2 ^ (F.emin - F.mbits) ≠ 0 := by positivity
      have small : (fraction : ℚ) * 2 ^ (F.emin - F.mbits) < 2 ^ F.emin := by
        rw [← power F.emin]
        exact mul_lt_mul_of_pos_right hf' (two_zpow_pos _)
      rw [ite_eq_right nonzero, ite_eq_left small, floor_div]
  · rw [ite_eq_right bottom]
    set k : ℤ := (exponent : ℤ) - F.bias with hk
    have q : ((fraction : ℚ) + 2 ^ F.mbits) * 2 ^ (k - F.mbits) =
        ((fraction + 2 ^ F.mbits : ℕ) : ℚ) * 2 ^ (k - F.mbits) := by push_cast; ring
    have pos : 0 < ((fraction : ℚ) + 2 ^ F.mbits) * 2 ^ (k - F.mbits) := by positivity
    have low : 2 ^ k ≤ ((fraction : ℚ) + 2 ^ F.mbits) * 2 ^ (k - F.mbits) := by
      rw [← power k]
      gcongr
      simp
    have high : ((fraction : ℚ) + 2 ^ F.mbits) * 2 ^ (k - F.mbits) < 2 ^ (k + 1) := by
      rw [zpow_add_one₀ two_ne_zero, ← power k]
      nlinarith [two_zpow_pos (𝕜 := ℚ) (k - F.mbits)]
    have log : Int.log 2 (((fraction : ℚ) + 2 ^ F.mbits) * 2 ^ (k - F.mbits)) = k := by
      have := (two_zpow_le_iff pos k).mp low
      have := (lt_two_zpow_iff pos (k + 1)).mp high
      omega
    have normal : ¬ ((fraction : ℚ) + 2 ^ F.mbits) * 2 ^ (k - F.mbits) < 2 ^ F.emin := by
      refine not_lt.mpr (le_trans (zpow_le_zpow_right₀ (by norm_num) ?_) low)
      unfold FloatFormat.emin
      omega
    rw [encode, ite_eq_right pos.ne', ite_eq_right normal]
    simp only [log]
    rw [q, floor_div, Nat.add_sub_cancel, show (k + F.bias).toNat = exponent by omega]

theorem round_trip_expected : RoundTripExpected := by
  intro F code negative magnitude h
  obtain ⟨s, e, f, he, hf, rfl⟩ := exists_fields F code
  rw [decode_ofFields F s he hf] at h
  obtain ⟨rfl, rfl, zero⟩ := valueOf_finite h
  exact encode_magnitudeOf F _ hf zero

/-! ### Rounded numbers -/

/-- A value on the grid and in range is the magnitude of finite fields. -/
theorem exists_magnitude {F : FloatFormat} (range : F.emin ≤ F.emax)
    (fn : F.nonFinite = .fn → 1 ≤ F.mbits) {n : ℕ} {k : ℤ} {q : ℚ} (pos : 0 < q)
    (short : n ≤ 2 ^ (F.mbits + 1)) (grid : F.emin ≤ k) (value : q = n * 2 ^ (k - F.mbits))
    (top : q ≤ F.maxFinite) (negative : Bool) :
    ∃ exponent fraction, exponent < 2 ^ F.ebits ∧ fraction < 2 ^ F.mbits ∧
      valueOf F negative exponent fraction = .finite negative q := by
  obtain ⟨m, mShort, significand, subnormal⟩ := normalize pos short grid value
  set e := max (Int.log 2 q) F.emin with exponent
  have mPos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · simp only [Nat.cast_zero, zero_mul] at significand
      exact absurd significand pos.ne'
    · exact h
  have fields : (2 : ℤ) ^ F.ebits = ((2 ^ F.ebits : ℕ) : ℤ) := by push_cast; rfl
  -- The largest finite value in units of the top spacing.
  have maximum : (F.maxFinite : ℚ) =
      (2 ^ (F.mbits + 1) - if F.nonFinite = .fn then 2 else 1) * 2 ^ (F.emax - F.mbits) := by
    have split : (2 : ℚ) ^ F.emax = 2 ^ F.mbits * 2 ^ (F.emax - F.mbits) := by
      rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]
      congr 1
      ring
    have inverse : (2 : ℚ) ^ (-(F.mbits : ℤ)) * 2 ^ F.mbits = 1 := by
      rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity)]
    rw [FloatFormat.maxFinite, split, pow_succ]
    linear_combination (-(if F.nonFinite = .fn then 2 else 1) * 2 ^ (F.emax - F.mbits)) * inverse
  have below : q < 2 ^ (F.emax + 1) := by
    refine lt_of_le_of_lt top ?_
    rw [maximum, show F.emax + 1 = (F.emax - F.mbits) + ((F.mbits + 1 : ℕ) : ℤ) by push_cast; ring,
      zpow_add₀ two_ne_zero, zpow_natCast, mul_comm (2 ^ (F.emax - F.mbits) : ℚ)]
    apply mul_lt_mul_of_pos_right _ (two_zpow_pos _)
    split_ifs <;> linarith
  have exponentTop : e ≤ F.emax := by
    have := (lt_two_zpow_iff pos _).mp below
    omega
  have sized : 2 ^ F.ebits ≠ 0 := by positivity
  rcases lt_or_ge m (2 ^ F.mbits) with small | large
  · have bottom := subnormal small
    refine ⟨0, m, by positivity, small, ?_⟩
    have magnitude : (m : ℚ) * 2 ^ (F.emin - F.mbits) = q := by rw [← bottom]; exact significand.symm
    have wide : (0 : ℕ) ≠ 2 ^ F.ebits - 1 := by
      have : (1 : ℤ) < 2 ^ F.ebits := by
        unfold FloatFormat.emin FloatFormat.emax at range
        split at range <;> omega
      omega
    simp only [valueOf, magnitudeOf, ite_true, magnitude]
    cases F.nonFinite <;> simp [wide, mPos.ne']
  · have biased : 1 ≤ e + F.bias := by
      have : F.emin ≤ e := le_max_right _ _
      unfold FloatFormat.emin at this
      omega
    have fit : m - 2 ^ F.mbits < 2 ^ F.mbits := by
      rw [pow_succ] at mShort
      omega
    refine ⟨(e + F.bias).toNat, m - 2 ^ F.mbits, ?_, fit, ?_⟩
    · unfold FloatFormat.emax at exponentTop
      split at exponentTop <;> omega
    have nonzero : (e + F.bias).toNat ≠ 0 := by omega
    have magnitude : (((m - 2 ^ F.mbits : ℕ) : ℚ) + 2 ^ F.mbits) *
        2 ^ (((e + F.bias).toNat : ℤ) - F.bias - F.mbits) = q := by
      rw [Int.toNat_of_nonneg (by omega), Nat.cast_sub large, add_sub_cancel_right]
      push_cast
      rw [sub_add_cancel]
      exact significand.symm
    simp only [valueOf, magnitudeOf, ite_eq_right nonzero, magnitude]
    cases kind : F.nonFinite
    · have : (e + F.bias).toNat ≠ 2 ^ F.ebits - 1 := by
        simp only [FloatFormat.emax, kind] at exponentTop
        omega
      simp [this]
    · have : ¬((e + F.bias).toNat = 2 ^ F.ebits - 1 ∧ m - 2 ^ F.mbits = 2 ^ F.mbits - 1) := by
        rintro ⟨atTop, full⟩
        have eTop : e = F.emax := by
          simp only [FloatFormat.emax, kind]
          omega
        rw [maximum, ite_eq_left kind] at top
        rw [significand, eTop, mul_le_mul_iff_left₀ (two_zpow_pos _)] at top
        have bound : (m : ℚ) + 2 ≤ ((2 ^ (F.mbits + 1) : ℕ) : ℚ) := by push_cast; linarith
        have bound : m + 2 ≤ 2 ^ (F.mbits + 1) := by exact_mod_cast bound
        have : 2 ≤ 2 ^ F.mbits := Nat.pow_le_pow_right (n := 2) (by norm_num) (fn kind)
        rw [pow_succ] at bound
        omega
      simp [this]
    · simp [nonzero]
    · simp

theorem rounded_has_code_expected : RoundedHasCodeExpected := by
  intro F range fn negative x top
  rcases eq_or_ne (F.round x) 0 with zero | nonzero
  · have wide : (0 : ℕ) ≠ 2 ^ F.ebits - 1 := by
      have : (1 : ℤ) < 2 ^ F.ebits := by
        unfold FloatFormat.emin FloatFormat.emax at range
        split at range <;> omega
      have : ((2 ^ F.ebits : ℕ) : ℤ) = 2 ^ F.ebits := by push_cast; rfl
      omega
    rw [zero, abs_zero, encode, ite_eq_left rfl,
      decode_ofFields F _ (by positivity) (by positivity)]
    cases kind : F.nonFinite <;> simp [valueOf, magnitudeOf, kind, wide]
  · have pos : 0 < |F.round x| := abs_pos.mpr nonzero
    obtain ⟨n, short, value⟩ := abs_roundTo_grid F.p F.emin x
    have value : |F.round x| = n * 2 ^ (max (Int.log 2 |x|) F.emin - F.mbits) := by
      rw [FloatFormat.round, value, ulp]
      congr 2
      simp [FloatFormat.p]
    obtain ⟨e, f, he, hf, finite⟩ :=
      exists_magnitude range fn pos short (le_max_right _ _) value top negative
    have decoded := (decode_ofFields F negative he hf).trans finite
    rw [round_trip_expected F _ _ _ decoded, decoded]
    simp [nonzero]

/-! ### Particular formats -/

theorem register_formats_expected : RegisterFormatsExpected := by
  constructor <;> intro code
  · have sign : decide (code.toNat / 2 ^ 31 = 1) = code.getLsbD 31 := by
      rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
      have := code.isLt
      congr 1
      apply propext
      omega
    have exponent : code.toNat / 2 ^ 23 % 2 ^ 8 = (code.extractLsb' 23 8).toNat := by
      rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    have fraction : code.toNat % 2 ^ 23 = (code.extractLsb' 0 23).toNat := by
      rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
    change valueOf .fp32 (decide (code.toNat / 2 ^ 31 = 1)) (code.toNat / 2 ^ 23 % 2 ^ 8)
      (code.toNat % 2 ^ 23) = _
    rw [sign, exponent, fraction]
    simp only [valueOf, magnitudeOf, F32.decode, FloatFormat.fp32, FloatFormat.emin]
    norm_num
    split_ifs <;> simp_all [sub_sub]
  · have sign : decide (code.toNat / 2 ^ 15 = 1) = code.getLsbD 15 := by
      rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
      have := code.isLt
      congr 1
      apply propext
      omega
    have exponent : code.toNat / 2 ^ 7 % 2 ^ 8 = (code.extractLsb' 7 8).toNat := by
      rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    have fraction : code.toNat % 2 ^ 7 = (code.extractLsb' 0 7).toNat := by
      rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
    change valueOf .bf16 (decide (code.toNat / 2 ^ 15 = 1)) (code.toNat / 2 ^ 7 % 2 ^ 8)
      (code.toNat % 2 ^ 7) = _
    rw [sign, exponent, fraction]
    simp only [valueOf, magnitudeOf, F32.decodeBf16, FloatFormat.bf16, FloatFormat.emin]
    norm_num
    split_ifs <;> simp_all [sub_sub]

theorem targets_differ_expected : TargetsDifferExpected := by
  unfold TargetsDifferExpected
  decide +kernel

/-- Whether a value is a number, as a check the kernel can evaluate. -/
def isFinite : Value → Bool
  | .finite _ _ => true
  | _ => false

theorem not_finite_iff (value : Value) :
    (∀ s m, value ≠ .finite s m) ↔ isFinite value = false := by
  cases value <;> simp [isFinite]

/-- An IEEE code is no number exactly when its exponent field is full. -/
theorem ieee_finite {F : FloatFormat} (kind : F.nonFinite = .ieee) (code : BitVec (width F)) :
    isFinite (decode F code) = false ↔
      code.toNat / 2 ^ F.mbits % 2 ^ F.ebits = 2 ^ F.ebits - 1 := by
  simp only [decode, valueOf, kind]
  split_ifs <;> simp_all [isFinite]

/-- Masking a bit field keeps it in place. -/
theorem and_field (n low size : ℕ) :
    n &&& (2 ^ size - 1) * 2 ^ low = n / 2 ^ low % 2 ^ size * 2 ^ low := by
  apply Nat.eq_of_testBit_eq
  intro bit
  simp only [Nat.testBit_and, Nat.testBit_mul_two_pow, Nat.testBit_two_pow_sub_one,
    Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases above : low ≤ bit
  · simp [above, Nat.sub_add_cancel above, Bool.and_comm]
  · simp [above]

theorem non_finite_codes_expected : NonFiniteCodesExpected := by
  simp only [NonFiniteCodesExpected, not_finite_iff]
  refine ⟨fun code => (ieee_finite (F := .fp16) rfl code).trans ?_,
    fun code => (ieee_finite (F := .bf16) rfl code).trans ?_,
    ?_, ?_, ?_, ?_⟩
  · change code.toNat / 2 ^ 10 % 2 ^ 5 = 31 ↔ _
    have mask : code.toNat &&& 0x7c00 = _ := and_field code.toNat 10 5
    rw [← BitVec.toNat_inj, BitVec.toNat_and]
    change _ ↔ code.toNat &&& 0x7c00 = 0x7c00
    omega
  · change code.toNat / 2 ^ 7 % 2 ^ 8 = 255 ↔ _
    have mask : code.toNat &&& 0x7f80 = _ := and_field code.toNat 7 8
    rw [← BitVec.toNat_inj, BitVec.toNat_and]
    change _ ↔ code.toNat &&& 0x7f80 = 0x7f80
    omega
  all_goals decide +kernel

end AMDGPU.FloatCode
