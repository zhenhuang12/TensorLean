import AMDGPU.Semantics.DevicePremises
import AMDGPU.Semantics.FloatArith

/-!
One device meets all premises of `DevicePremises.lean` at once (`docs/amdgpu/differences/device-premises.md`), so the
error bounds that assume them are not empty. The device is a mathematical one: it truncates the exact results of
`V_EXP_F32`, `V_LOG_F32` and `V_RCP_F32` to 24 bits. Nothing here says that gfx942 or gfx950 is this device.
-/

noncomputable section

namespace AMDGPU.DevicePremises

open Spec.Numerics (FloatFormat)

/-- Every real number has a code within 1 ULP: it is cut to 24 bits, flushed below the normal range, and infinite
beyond the finite range. -/
theorem exists_withinUlp (exact : ℝ) : ∃ bits, WithinUlp exact bits := by
  by_cases small : |exact| < (2 : ℝ) ^ (-126 : ℤ)
  · refine ⟨0, ?_⟩
    have zero : F32.decode 0 = .finite false 0 := by decide +kernel
    simp only [WithinUlp, zero]
    exact Or.inr ⟨small, trivial⟩
  push Not at small
  set negative : Bool := decide (exact < 0) with sign
  have signed : (if negative then -exact else exact) = |exact| := by
    by_cases h : exact < 0
    · simp [sign, h, abs_of_neg h]
    · simp [sign, h, abs_of_nonneg (not_lt.mp h)]
  by_cases large : (2 : ℝ) ^ (128 : ℤ) - (2 : ℝ) ^ (104 : ℤ) ≤ |exact|
  · refine ⟨F32.encode negative (2 ^ 128), ?_⟩
    simp only [WithinUlp, F32.decode_encode_inf]
    rw [signed]
    exact large
  push Not at large
  have positive : 0 < |exact| := lt_of_lt_of_le (by positivity) small
  set e := Int.log 2 |exact| with exponent
  have below : (2 : ℝ) ^ e ≤ |exact| := by
    simpa using Int.zpow_log_le_self (b := 2) (by norm_num) positive
  have above : |exact| < (2 : ℝ) ^ (e + 1) := by
    simpa using Int.lt_zpow_succ_log_self (b := 2) (by norm_num) |exact|
  have grid : -126 ≤ e := by
    have := lt_of_le_of_lt small above
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp this
    omega
  have unit : (0 : ℝ) < (2 : ℝ) ^ (e - 23) := by positivity
  set n := ⌊|exact| / (2 : ℝ) ^ (e - 23)⌋₊ with significand
  have cut : (n : ℝ) * (2 : ℝ) ^ (e - 23) ≤ |exact| :=
    (le_div_iff₀ unit).mp (Nat.floor_le (by positivity))
  have close : |exact| < (n : ℝ) * (2 : ℝ) ^ (e - 23) + (2 : ℝ) ^ (e - 23) := by
    have := (div_lt_iff₀ unit).mp (Nat.lt_floor_add_one (|exact| / (2 : ℝ) ^ (e - 23)))
    linarith
  have short : n ≤ 2 ^ 24 := by
    have split : (2 : ℝ) ^ (e + 1) = 2 ^ 24 * (2 : ℝ) ^ (e - 23) := by
      rw [show e + 1 = 24 + (e - 23) by ring, zpow_add₀ (by norm_num)]
      norm_num
    have : (n : ℝ) ≤ 2 ^ 24 := by
      have bound := lt_of_le_of_lt cut above
      rw [split] at bound
      exact (lt_of_mul_lt_mul_right bound unit.le).le
    exact_mod_cast this
  have range : (n : ℚ) * 2 ^ (e - 23) ≤ FloatFormat.fp32.maxFinite := by
    rw [F32.maxFinite_eq, ← Rat.cast_le (K := ℝ), Rat.cast_mul, Rat.cast_mul, Rat.cast_zpow, Rat.cast_zpow]
    push_cast
    refine (cut.trans large.le).trans (le_of_eq ?_)
    norm_num
  refine ⟨F32.encode negative (n * 2 ^ (e - 23)), ?_⟩
  simp only [WithinUlp, F32.decode_encode negative n e short grid range]
  left
  refine le_trans ?_ (le_max_left _ _)
  have value : |((F32.signed negative ((n : ℚ) * 2 ^ (e - 23)) : ℚ) : ℝ) - exact| =
      abs ((n : ℝ) * (2 : ℝ) ^ (e - 23) - abs exact) := by
    by_cases h : exact < 0
    · simp only [F32.signed, sign, h, decide_true, ite_true, abs_of_neg h]
      push_cast
      rw [← abs_neg]
      congr 1
      ring
    · simp only [F32.signed, sign, h, decide_false, Bool.false_eq_true, ite_false, abs_of_nonneg (not_lt.mp h)]
      push_cast
      rfl
  rw [value, ulp, ← exponent, abs_le]
  constructor <;> linarith

/-- The code that `exists_withinUlp` gives. -/
def nearby (exact : ℝ) : Word := (exists_withinUlp exact).choose

theorem nearby_within (exact : ℝ) : WithinUlp exact (nearby exact) := (exists_withinUlp exact).choose_spec

/-- The number of an operand, 0 if it has none. -/
def number (bits : Word) : ℝ := (((F32.decode bits).number?.getD 0 : ℚ) : ℝ)

/-- A device that returns `nearby` for the exact results, the listed codes for zeros, denormals and infinities, and
adds and transposes as measured. An exponent field of 0 marks zeros and denormals. -/
def model : Device :=
  { (default : Device) with
    exp2 := fun bits =>
      if F32.isNaN bits then F32.canonicalNaN
      else if F32.exponent bits = 0 then 0x3f800000
      else if bits = 0xff800000 then 0
      else if bits = 0x7f800000 then 0x7f800000
      else nearby ((2 : ℝ) ^ number bits)
    log2 := fun bits =>
      if F32.isNaN bits then F32.canonicalNaN
      else if F32.exponent bits = 0 then 0xff800000
      else if bits.getLsbD 31 then F32.canonicalNaN
      else if bits = 0x7f800000 then 0x7f800000
      else if bits = 0x3f800000 then 0
      else nearby (Real.logb 2 (number bits))
    recip := fun bits =>
      if F32.isNaN bits then F32.canonicalNaN
      else if F32.exponent bits = 0 then flushed bits ||| 0x7f800000
      else if bits = 0xff800000 then 0x80000000
      else if bits = 0x7f800000 then 0
      else nearby (1 / number bits)
    dot := alignedDot
    transpose16 := transposedItem }

theorem isNaN_canonical : F32.isNaN F32.canonicalNaN = true := by decide +kernel

/-- A zero or a denormal is no NaN. -/
theorem not_nan_of_exponent {bits : Word} (low : F32.exponent bits = 0) : F32.isNaN bits = false := by
  have low' : (bits.extractLsb' 23 8).toNat = 0 := low
  simp [F32.isNaN, F32.decode, low']

theorem exponent_of_denormal {bits : Word} (denormal : F32.isDenormal bits) : F32.exponent bits = 0 := by
  simp only [F32.isDenormal, Bool.and_eq_true, beq_iff_eq] at denormal
  exact denormal.1

theorem exponent_flushed (bits : Word) : F32.exponent (flushed bits) = 0 := by
  simp [F32.exponent, flushed, BitVec.extractLsb'_and]

theorem flushed_flushed (bits : Word) : flushed (flushed bits) = flushed bits := by
  simp [flushed, BitVec.and_assoc]

/-- What the definitions of `model` ask about an operand with a normal number. -/
theorem normal_facts {bits : Word} {value : ℚ} (normal : NormalValue bits value) :
    F32.isNaN bits = false ∧ F32.exponent bits ≠ 0 ∧ bits ≠ 0xff800000 ∧ bits ≠ 0x7f800000 ∧
      number bits = ((value : ℚ) : ℝ) ∧ (bits.getLsbD 31 = true ↔ value < 0) := by
  obtain ⟨negative, magnitude, decoded, large, rfl⟩ := normal
  have positive : 0 < magnitude := lt_of_lt_of_le (by positivity) large
  refine ⟨by simp [F32.isNaN, decoded], ?_, ?_, ?_, by simp [number, decoded, Value.number?], ?_⟩
  · intro low
    have low' : (bits.extractLsb' 23 8).toNat = 0 := low
    simp only [F32.decode, low', ite_true, ite_false, show ((0 : ℕ) = 255) = False by norm_num,
      Value.finite.injEq] at decoded
    have short : (((bits.extractLsb' 0 23).toNat : ℕ) : ℚ) < 2 ^ 23 := by exact_mod_cast (bits.extractLsb' 0 23).isLt
    rw [← decoded.2] at large
    have : (2 : ℚ) ^ (-126 : ℤ) = 2 ^ 23 * (2 : ℚ) ^ (-149 : ℤ) := by norm_num
    rw [this] at large
    exact absurd (le_of_mul_le_mul_right large (by positivity)) (not_le.mpr short)
  · rintro rfl
    rw [show F32.decode 0xff800000 = .inf true by decide +kernel] at decoded
    cases decoded
  · rintro rfl
    rw [show F32.decode 0x7f800000 = .inf false by decide +kernel] at decoded
    cases decoded
  · have same : bits.getLsbD 31 = negative := by
      simp only [F32.decode] at decoded
      split_ifs at decoded <;> simp_all
    rw [same]
    cases negative <;> simp [F32.signed, positive, positive.le]

/-! The operands of the listed examples. -/

theorem low_operand : ¬F32.isNaN 0xff800000 = true ∧ ¬F32.exponent 0xff800000 = 0 ∧
    (0xff800000 : Word).getLsbD 31 = true := by decide +kernel

theorem high_operand : ¬F32.isNaN 0x7f800000 = true ∧ ¬F32.exponent 0x7f800000 = 0 ∧
    ¬(0x7f800000 : Word).getLsbD 31 = true ∧ ¬(0x7f800000 : Word) = 0xff800000 := by decide +kernel

theorem one_operand : ¬F32.isNaN 0x3f800000 = true ∧ ¬F32.exponent 0x3f800000 = 0 ∧
    ¬(0x3f800000 : Word).getLsbD 31 = true ∧ ¬(0x3f800000 : Word) = 0x7f800000 := by decide +kernel

theorem zero_operands : ¬F32.isNaN 0x80000000 = true ∧ F32.exponent 0x80000000 = 0 ∧
    ¬F32.isNaN 0 = true ∧ F32.exponent 0 = 0 := by decide +kernel

theorem zero_reciprocals : flushed 0x80000000 ||| 0x7f800000 = 0xff800000 ∧
    flushed 0 ||| 0x7f800000 = 0x7f800000 := by decide +kernel

/-- The premises about the three approximate instructions hold of `model`. -/
theorem approximate : Approximate model where
  exp bits value normal := by
    obtain ⟨nan, exponent, low, high, same, -⟩ := normal_facts normal
    simp only [model, nan, exponent, low, high, same, Bool.false_eq_true, ite_false]
    exact nearby_within _
  log bits value normal positive other := by
    obtain ⟨nan, exponent, -, high, same, sign⟩ := normal_facts normal
    have plus : bits.getLsbD 31 = false := by
      rw [← Bool.not_eq_true, sign]
      exact not_lt.mpr positive.le
    have one : bits ≠ 0x3f800000 := by
      rintro rfl
      obtain ⟨negative, magnitude, decoded, -, rfl⟩ := normal
      rw [show F32.decode 0x3f800000 = .finite false 1 by decide +kernel] at decoded
      cases decoded
      exact other rfl
    simp only [model, nan, exponent, plus, high, one, same, Bool.false_eq_true, ite_false]
    exact nearby_within _
  rcp bits value normal := by
    obtain ⟨nan, exponent, low, high, same, -⟩ := normal_facts normal
    simp only [model, nan, exponent, low, high, same, Bool.false_eq_true, ite_false]
    exact nearby_within _
  exp_denormal bits denormal := by
    have low := exponent_of_denormal denormal
    simp [model, low, exponent_flushed, not_nan_of_exponent]
  log_denormal bits denormal := by
    have low := exponent_of_denormal denormal
    simp [model, low, exponent_flushed, not_nan_of_exponent]
  rcp_denormal bits denormal := by
    have low := exponent_of_denormal denormal
    simp [model, low, exponent_flushed, not_nan_of_exponent, flushed_flushed]
  exp_nan bits nan := by simp [model, nan, isNaN_canonical]
  log_nan bits nan := by simp [model, nan, isNaN_canonical]
  rcp_nan bits nan := by simp [model, nan, isNaN_canonical]
  exp_examples := by
    unfold model
    dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [ite_eq_right low_operand.1, ite_eq_right low_operand.2.1, ite_eq_left rfl]
    · rw [ite_eq_right zero_operands.1, ite_eq_left zero_operands.2.1]
    · rw [ite_eq_right zero_operands.2.2.1, ite_eq_left zero_operands.2.2.2]
    · rw [ite_eq_right high_operand.1, ite_eq_right high_operand.2.1, ite_eq_right high_operand.2.2.2, ite_eq_left rfl]
  log_examples := by
    unfold model
    dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [ite_eq_right low_operand.1, ite_eq_right low_operand.2.1, ite_eq_left low_operand.2.2]
      exact isNaN_canonical
    · rw [ite_eq_right zero_operands.1, ite_eq_left zero_operands.2.1]
    · rw [ite_eq_right zero_operands.2.2.1, ite_eq_left zero_operands.2.2.2]
    · rw [ite_eq_right one_operand.1, ite_eq_right one_operand.2.1, ite_eq_right one_operand.2.2.1, ite_eq_right one_operand.2.2.2, ite_eq_left rfl]
    · rw [ite_eq_right high_operand.1, ite_eq_right high_operand.2.1, ite_eq_right high_operand.2.2.1, ite_eq_left rfl]
  log_negative bits value normal negative := by
    obtain ⟨nan, exponent, -, -, -, sign⟩ := normal_facts normal
    simp [model, nan, exponent, sign.mpr negative, isNaN_canonical]
  rcp_examples := by
    unfold model
    dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [ite_eq_right low_operand.1, ite_eq_right low_operand.2.1, ite_eq_left rfl]
    · rw [ite_eq_right zero_operands.1, ite_eq_left zero_operands.2.1, zero_reciprocals.1]
    · rw [ite_eq_right zero_operands.2.2.1, ite_eq_left zero_operands.2.2.2, zero_reciprocals.2]
    · rw [ite_eq_right high_operand.1, ite_eq_right high_operand.2.1, ite_eq_right high_operand.2.2.2, ite_eq_left rfl]

/-- The premises of the attention certificates can hold together. -/
theorem satisfiable : ∃ device : Device, Approximate device ∧ AlignedDot device ∧ BlockTranspose device :=
  ⟨model, approximate, fun _ _ _ => rfl, fun _ _ => rfl⟩

end AMDGPU.DevicePremises

end
