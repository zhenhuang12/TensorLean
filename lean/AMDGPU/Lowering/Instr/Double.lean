import AMDGPU.Lowering.Instr.DoubleSpec
import AMDGPU.Lowering.Instr.Half

/-! Proofs for binary64: the encoder, rounding, and the rows built on them. -/

namespace AMDGPU.F64

open Spec.Numerics Rounding

private def signBit (negative : Bool) : Double := if negative then 0x8000000000000000 else 0

theorem decode_fields (negative : Bool) (exponent fraction : ℕ)
    (he : exponent < 2048) (hf : fraction < 2 ^ 52) :
    decode (signBit negative ||| BitVec.ofNat 64 (exponent * 2 ^ 52 + fraction)) =
      if exponent = 2047 then if fraction = 0 then .inf negative else .nan
      else if exponent = 0 then .finite negative (fraction * (2 : ℚ) ^ (-1074 : ℤ))
      else .finite negative ((fraction + 2 ^ 52) * (2 : ℚ) ^ ((exponent : ℤ) - 1075)) := by
  have sign : (signBit negative ||| BitVec.ofNat 64 (exponent * 2 ^ 52 + fraction)).getLsbD 63 = negative := by
    rw [BitVec.getLsbD_or, BitVec.getLsbD_ofNat, Nat.testBit_lt_two_pow (by omega), Bool.and_false]
    cases negative <;> simp [signBit]
  have high : ((signBit negative ||| BitVec.ofNat 64 (exponent * 2 ^ 52 + fraction)).extractLsb' 52 11).toNat =
      exponent := by
    have clear : (signBit negative).extractLsb' 52 11 = 0#11 := by cases negative <;> decide
    rw [BitVec.extractLsb'_or, clear, BitVec.zero_or, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow]
    omega
  have low : ((signBit negative ||| BitVec.ofNat 64 (exponent * 2 ^ 52 + fraction)).extractLsb' 0 52).toNat =
      fraction := by
    have clear : (signBit negative).extractLsb' 0 52 = 0#52 := by cases negative <;> decide
    rw [BitVec.extractLsb'_or, clear, BitVec.zero_or, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow]
    omega
  simp only [decode, F64.exponent, sign, high, low]

theorem maxFinite_eq : (format.maxFinite : ℚ) = (2 ^ 53 - 1) * 2 ^ (971 : ℤ) := by
  have split : (2 : ℚ) ^ (1023 : ℤ) = 2 ^ (52 : ℕ) * 2 ^ (971 : ℤ) := by
    rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]
    norm_num
  have top : format.emax = 1023 := by decide
  rw [FloatFormat.maxFinite, top, split]
  simp only [format, reduceCtorEq, ite_false, one_mul]
  rw [zpow_neg, zpow_natCast]
  generalize (2 : ℚ) ^ (971 : ℤ) = scale
  norm_num
  ring

theorem decode_infinity (negative : Bool) : decode (infinity negative) = .inf negative := by
  cases negative <;> simp [decode, infinity, F64.exponent]

theorem decode_canonicalNaN : decode canonicalNaN = .nan := by
  simp [decode, F64.exponent, canonicalNaN]

theorem decode_encode_overflow (negative : Bool) {magnitude : ℚ} (large : format.maxFinite < magnitude) :
    decode (encode negative magnitude) = .inf negative := by
  have code : encode negative magnitude = infinity negative := by
    simp only [encode, ite_eq_left large, infinity]
    cases negative <;> rfl
  rw [code, decode_infinity]

theorem maxFinite_pos : (0 : ℚ) < format.maxFinite := by
  rw [maxFinite_eq]
  exact mul_pos (by norm_num) (two_zpow_pos _)

theorem decode_encode_zero (negative : Bool) : decode (encode negative 0) = .finite negative 0 := by
  have code : encode negative 0 = signBit negative ||| BitVec.ofNat 64 (0 * 2 ^ 52 + 0) := by
    simp only [encode, ite_eq_right (not_lt.mpr maxFinite_pos.le), zero_div, signBit]
    simp [Rat.floor]
  rw [code, decode_fields negative 0 0 (by norm_num) (by norm_num)]
  norm_num

theorem decode_encode (negative : Bool) (n : ℕ) (k : ℤ) (short : n ≤ 2 ^ 53) (grid : -1022 ≤ k)
    (range : (n : ℚ) * 2 ^ (k - 52) ≤ format.maxFinite) :
    decode (encode negative (n * 2 ^ (k - 52))) = .finite negative (n * 2 ^ (k - 52)) := by
  rcases Nat.eq_zero_or_pos n with rfl | positive
  · rw [Nat.cast_zero, zero_mul]
    exact decode_encode_zero negative
  generalize value : (n : ℚ) * 2 ^ (k - 52) = q at range
  have qPos : 0 < q := by rw [← value]; positivity
  set e := max (Int.log 2 q) (-1022) with exponent
  have top : e ≤ 1023 := by
    have : q < 2 ^ (1024 : ℤ) := by
      refine lt_of_le_of_lt range ?_
      have split : (2 : ℚ) ^ (1024 : ℤ) = 2 ^ (53 : ℕ) * 2 ^ (971 : ℤ) := by
        rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]
        norm_num
      rw [maxFinite_eq, split]
      exact mul_lt_mul_of_pos_right (by norm_num) (two_zpow_pos _)
    have := (lt_two_zpow_iff qPos _).mp this
    omega
  obtain ⟨m, mShort, significand, subnormal⟩ :=
    normalize (mbits := 52) (emin := -1022) qPos short grid value.symm
  rw [← exponent] at subnormal
  replace significand : q = m * 2 ^ (e - 52) := significand
  have quotient : (q / 2 ^ (e - 52)).floor.toNat = m := by
    rw [significand, mul_div_cancel_right₀ _ (two_zpow_pos _).ne']
    exact F32.floor_natCast m
  rcases lt_or_ge m (2 ^ 52) with small | large
  · have bottom := subnormal small
    have code : encode negative q = signBit negative ||| BitVec.ofNat 64 (0 * 2 ^ 52 + m) := by
      simp only [encode, ite_eq_right (not_lt.mpr range), signBit, ← exponent, quotient, ite_eq_left small]
      simp
    rw [code, decode_fields negative 0 m (by norm_num) small, significand, bottom]
    simp
  · have code : encode negative q =
        signBit negative ||| BitVec.ofNat 64 ((e + 1023).toNat * 2 ^ 52 + (m - 2 ^ 52)) := by
      simp only [encode, ite_eq_right (not_lt.mpr range), signBit, ← exponent, quotient, ite_eq_right (not_lt.mpr large)]
      rw [show (e + 1022).toNat * 2 ^ 52 + m = (e + 1023).toNat * 2 ^ 52 + (m - 2 ^ 52) by omega]
    rw [code, decode_fields negative _ _ (by omega) (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      significand, Nat.cast_sub large, Int.toNat_of_nonneg (by omega)]
    congr 1
    push_cast
    rw [show e + 1023 - 1075 = e - 52 by ring]
    ring

theorem decode_ofExact (exact : ℚ) (zeroNegative : Bool) :
    decode (ofExact exact zeroNegative) = rounded exact zeroNegative := by
  unfold ofExact rounded
  split_ifs with zero large
  · exact decode_encode_zero zeroNegative
  · exact decode_encode_overflow _ large
  · obtain ⟨n, short, value⟩ := abs_roundTo_grid 53 (-1022) exact
    have grid : |format.round exact| = n * 2 ^ (max (Int.log 2 |exact|) (-1022) - 52) := value
    rw [grid] at large ⊢
    exact decode_encode _ n _ short (le_max_right _ _) (not_lt.mp large)

theorem decode_withNaN (target : Target) (op : F64Op) (operands : List Double) (result : Double) :
    decode (withNaN target op operands result) = decode result := by
  unfold withNaN
  split_ifs with nan
  · rw [nan]
    exact ((device target).nan64 op operands).property
  · rfl

theorem decode_ofValue (value : Value) : decode (ofValue value) = (Exact.of value).round rounded := by
  cases value <;> simp only [ofValue, Exact.of, Exact.round, decode_canonicalNaN, decode_infinity, decode_ofExact]

theorem decode_addValue (a b : Value) : decode (addValue a b) = (Exact.add a b).round rounded := by
  cases a <;> cases b <;>
    simp only [addValue, Exact.add, Exact.round, decode_canonicalNaN, decode_infinity, decode_ofExact]
  split_ifs <;> simp only [decode_canonicalNaN, decode_infinity]

theorem exact_mul (a b : Value) : Exact.of (F32.exactMul a b) = Exact.mul a b := by
  cases a <;> cases b <;> simp only [F32.exactMul, Exact.of, Exact.mul, F32.signed_mul] <;> split_ifs <;> rfl

theorem exact_fma (a b c : Value) : Exact.add (F32.exactMul a b) c = Exact.fma a b c := by
  cases a <;> cases b <;> cases c <;> simp only [F32.exactMul, Exact.add, Exact.fma, Exact.fma.infPlus, F32.signed_mul] <;>
    split_ifs <;> simp_all [Exact.add]

theorem exact_word_expected : ExactWordExpected := by
  refine ⟨fun a b => ?_, fun a b => ?_, fun a b c => ?_⟩
  · cases a <;> cases b <;> simp only [F32.addExpected, Exact.add, Exact.round]
    split_ifs <;> rfl
  · cases a <;> cases b <;> simp only [F32.mulExpected, Exact.mul, Exact.round] <;> split_ifs <;> rfl
  · cases a <;> cases b <;> cases c <;>
      simp only [F32.fmaExpected, F32.fmaExpected.infPlus, Exact.fma, Exact.fma.infPlus, Exact.round] <;>
      split_ifs <;> rfl

/-- A binary32 number is a binary64 number. -/
theorem word_grid (word : Word) (negative : Bool) (magnitude : ℚ) (value : F32.decode word = .finite negative magnitude) :
    ∃ (n : ℕ) (k : ℤ), n < 2 ^ 24 ∧ -126 ≤ k ∧ k ≤ 127 ∧ magnitude = n * 2 ^ (k - 23) := by
  have exponent := (word.extractLsb' 23 8).isLt
  have fraction := (word.extractLsb' 0 23).isLt
  simp only [F32.decode] at value
  split_ifs at value with top inf small
  · cases value
    exact ⟨(word.extractLsb' 0 23).toNat, -126, by omega, le_rfl, by omega, by norm_num⟩
  · cases value
    refine ⟨(word.extractLsb' 0 23).toNat + 2 ^ 23, (word.extractLsb' 23 8).toNat - 127, by omega, by omega, by omega, ?_⟩
    rw [show ((word.extractLsb' 23 8).toNat : ℤ) - 127 - 23 = (word.extractLsb' 23 8).toNat - 150 by ring,
      Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]

/-- Rounding keeps a number whose significand is short. -/
theorem rounded_exact (negative : Bool) (n : ℕ) (k : ℤ) (short : n < 2 ^ 24) (low : -126 ≤ k) (high : k ≤ 127) :
    rounded (F32.signed negative (n * 2 ^ (k - 23))) negative = .finite negative (n * 2 ^ (k - 23)) := by
  rcases Nat.eq_zero_or_pos n with rfl | positive
  · cases negative <;> simp [rounded, F32.signed]
  generalize value : (n : ℚ) * 2 ^ (k - 23) = q
  have pos : 0 < q := by rw [← value]; positivity
  have power (j : ℕ) (x : ℤ) : (2 : ℚ) ^ j * 2 ^ x = 2 ^ (x + j) := by
    rw [← zpow_natCast, ← zpow_add₀ two_ne_zero, add_comm]
  have wide : q = (n * 2 ^ 29 : ℕ) * 2 ^ (k - (52 : ℕ)) := by
    rw [← value, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc, power]
    congr 2
    push_cast
    ring
  obtain ⟨m, -, significand, -⟩ := normalize (mbits := 52) (emin := -1022) pos (n := n * 2 ^ 29) (k := k)
    (by omega) (by omega) wide
  have magnitude (sign : Bool) : |F32.signed sign q| = q := by
    cases sign <;> simp [F32.signed, abs_of_pos pos]
  have fixed (x : ℚ) (abs : |x| = q) : |format.round x| = q := by
    have grid : roundTo 53 (-1022) q = q := by
      refine roundTo_of_multiple (n := m) ?_
      nth_rw 1 [significand]
      have spacing : Spec.Numerics.ulp 53 (-1022) q = 2 ^ (max (Int.log 2 q) (-1022) - (52 : ℕ)) := by
        simp only [Spec.Numerics.ulp, abs_of_pos pos]
        norm_num
      rw [spacing, mul_comm, Int.cast_natCast]
    change |roundTo 53 (-1022) x| = q
    rw [abs_roundTo, abs, grid]
  have range : q ≤ format.maxFinite := by
    rw [maxFinite_eq, ← value]
    have first : (n : ℚ) ≤ 2 ^ 24 := by exact_mod_cast short.le
    have second : (2 : ℚ) ^ (k - 23) ≤ 2 ^ (104 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have third : (2 : ℚ) ^ (104 : ℤ) ≤ 2 ^ (971 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    calc (n : ℚ) * 2 ^ (k - 23) ≤ 2 ^ 24 * 2 ^ (971 : ℤ) :=
          mul_le_mul first (second.trans third) (two_zpow_pos _).le (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (two_zpow_pos _).le
  have nonzero : F32.signed negative q ≠ 0 := by
    intro zero
    have := magnitude negative
    rw [zero, abs_zero] at this
    exact pos.ne this
  rw [rounded, ite_eq_right nonzero, fixed _ (magnitude negative), ite_eq_right (not_lt.mpr range)]
  congr 1
  cases negative
  · simp [F32.signed, pos.le]
  · simp [F32.signed, pos]

theorem double_expected : DoubleExpected := by
  refine ⟨fun target a b c => ?_, fun target a b c => ?_, fun target a b c => ?_, fun target word => ?_, fun target bits => ?_⟩
  · simp only [F64Op.eval, decode_withNaN, decode_addValue]
  · simp only [F64Op.eval, decode_withNaN, decode_ofValue, exact_mul]
  · simp only [F64Op.eval, decode_withNaN, fma, decode_addValue, exact_fma]
  · rw [ofF32, decode_withNaN, decode_ofValue]
    cases value : F32.decode word with
    | nan => rfl
    | inf => rfl
    | finite negative magnitude =>
      obtain ⟨n, k, short, low, high, rfl⟩ := word_grid word negative magnitude value
      exact rounded_exact negative n k short low high
  · unfold toF32
    split_ifs with nan
    · rw [nan]
      exact ((device target).nan64To32 bits).property
    · cases value : decode bits with
      | nan => exact absurd value nan
      | inf => exact F32.decode_encode_inf _
      | finite negative magnitude => exact F32.decode_ofExact _ _

end AMDGPU.F64
