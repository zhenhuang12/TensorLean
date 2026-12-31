import AMDGPU.Symbolic.Contracts.ValueReadingSpec
import AMDGPU.Symbolic.MetaTheory.Cells
import AMDGPU.Symbolic.MetaTheory.ValueEval
import AMDGPU.Symbolic.MetaTheory.IntReading

namespace AMDGPU.Symbolic.Contracts

theorem round_once_expected : RoundOnceExpected := fun target a b c value =>
  ⟨add_rounds target a b, mul_rounds target a b, fma_rounds target a b c, ldexp_rounds target a c,
    ofInt_rounds value⟩

theorem exact_tree_expected : ExactTreeExpected := fun env _ wf => Graph.exact_term env wf

theorem integer_value_expected : IntegerValueExpected := by
  intro env value lane term r found
  have bits := Term.toInt?_eval found
  have reads : Cell.Reads 32 (term.eval env value lane) (.int r) := bits.symm
  exact ⟨reads, Cell.fits_of_reads reads⟩

theorem pair_conversion_expected : PairConversionExpected := cvtPk_halves

theorem widen_expected : WidenExpected := by
  intro bits
  rw [shl16, and_high]
  simp only [Exact.ofBits, Exact.ofCode, decode_bf16, and_self]

theorem register_reading_expected : RegisterReadingExpected := by
  intro bits
  rw [ofBits_eq]
  exact ⟨⟨rfl, rfl⟩, 16, rfl, ⟨rfl, rfl⟩, rfl, rfl⟩

theorem bits_agree_expected : BitsAgreeExpected := by
  intro width bits u v reads reads' related
  refine ⟨?_, Cell.fits_of_reads reads, Cell.fits_of_reads reads'⟩
  rcases related with rfl | ⟨rfl, integral⟩
  · exact .refl _ _
  · exact Cell.agree_of_reads reads' integral

theorem bits_have_values_expected : BitsHaveValuesExpected := by
  intro h bits low high
  refine ⟨rfl, fun lower upper => ⟨h, rfl, lower, upper⟩, ?_⟩
  rintro ⟨h', same, lower, upper⟩
  obtain rfl : h' = h := by omega
  exact ⟨lower, upper⟩

end AMDGPU.Symbolic.Contracts
