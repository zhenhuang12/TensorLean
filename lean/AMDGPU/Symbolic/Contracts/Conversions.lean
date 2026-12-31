import AMDGPU.Symbolic.Contracts.ConversionsSpec
import AMDGPU.Symbolic.MetaTheory.MathAccuracy

namespace AMDGPU.Symbolic.Contracts

theorem integral_expected : IntegralExpected := fun target a =>
  ⟨floor_exact target a, ceil_exact target a, trunc_exact target a, rndne_exact target a⟩

theorem integral_reading_expected : IntegralReadingExpected := by
  intro target a values x value
  simp only [LaneOp.exact, value, Exact.integral, Exact.truncate, and_self]

theorem float_to_integer_expected : FloatToIntegerExpected := by
  intro target a signed unsigned
  have first : signed = (Exact.ofBits a).toInteger (-2 ^ 31) (2 ^ 31 - 1) := by
    obtain ⟨low, high⟩ := Exact.toInteger_range (low := -2 ^ 31) (high := 2 ^ 31 - 1) (by norm_num) (by norm_num)
      (Exact.ofBits a)
    change (F32.toInteger _ _ a).toInt = _
    rw [toInteger_eq, BitVec.toInt_ofInt]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  have second : (unsigned : ℤ) = (Exact.ofBits a).toInteger 0 (2 ^ 32 - 1) := by
    obtain ⟨low, high⟩ := Exact.toInteger_range (low := 0) (high := 2 ^ 32 - 1) le_rfl (by norm_num)
      (Exact.ofBits a)
    change ((F32.toInteger _ _ a).toNat : ℤ) = _
    rw [toInteger_eq, BitVec.toNat_ofInt, Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))]
    exact Int.emod_eq_of_lt low (Int.lt_of_le_sub_one high)
  refine ⟨fun x value => ?_, fun value => ?_, fun value => ?_, fun value => ?_⟩ <;>
    rw [value] at first second
  · exact ⟨first, second⟩
  · exact ⟨first, Int.ofNat_eq_zero.mp second⟩
  · refine ⟨first, ?_⟩
    have : (unsigned : ℤ) = 2 ^ 32 - 1 := second
    omega
  · exact ⟨first, Int.ofNat_eq_zero.mp second⟩

theorem half_conversion_expected : HalfConversionExpected := fun target a =>
  ⟨cvtF32F16_exact target a, cvtF16F32_rounds target a, join_high _ _⟩

theorem half_reading_expected : HalfReadingExpected := fun _ _ _ _ _ => rfl

theorem division_steps_expected : DivisionStepsExpected := fun target a b c =>
  ⟨divScale_rounds target a b c, divFmas_rounds target a b c,
    fun nonzero exponents _ number => divFixup_exact target a b c nonzero exponents number⟩

theorem division_reading_expected : DivisionReadingExpected :=
  fun _ _ _ _ _ _ _ _ _ hn hd nonzero denominator numerator =>
    quotientTerm_exact hn hd nonzero denominator numerator

end AMDGPU.Symbolic.Contracts
