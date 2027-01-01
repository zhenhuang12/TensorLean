import AMDGPU.Reconstruct.Numerics.GemmSpec
import AMDGPU.Reconstruct.Numerics.TensorCore
import AMDGPU.Semantics.FloatOps

namespace AMDGPU.Reconstruct.Numerics

open Spec.Numerics

/-- The conversion of a number to bf16, as an error. -/
theorem to_bf16_error (target : Target) {bits : Word} {x : ℚ} (h : F32.number? bits = some x)
    (range : |x| < FloatFormat.bf16.maxFinite + 2 ^ (119 : ℤ)) :
    F32.number? (F32.ofBf16 (F32.toBf16 target bits)) = some (FloatFormat.bf16.round x) ∧
      |FloatFormat.bf16.round x - x| ≤ bf16Unit * |x| + bf16Eta := by
  obtain ⟨s, m, value, rfl⟩ := F32.number?_eq_some h
  have nonneg := (F32.finite_nonneg value).1
  have top : FloatFormat.bf16.emax - (FloatFormat.bf16.p : ℤ) = 119 := by
    norm_num [FloatFormat.bf16, FloatFormat.emax, FloatFormat.p]
  have order : FloatFormat.bf16.emin ≤ FloatFormat.bf16.emax := by
    norm_num [FloatFormat.bf16, FloatFormat.emax, FloatFormat.emin]
  have fits : F32.FitsBf16 (F32.signed s m) := by
    refine format_range_expected ℚ .bf16 order (fun kind => by cases kind) _ ?_
    rw [top]
    exact range
  have code := (F32.to_bf16_expected.2.2 target bits s m value).1 fits
  refine ⟨?_, format_error_expected ℚ .bf16 _⟩
  rw [F32.number?, F32.decode_ofBf16, code]
  simp only [Option.some.injEq]
  have rounded : 0 ≤ FloatFormat.bf16.round m := Rounding.roundTo_nonneg nonneg
  cases s
  · simp only [F32.signed, Bool.false_eq_true, ite_false]
    exact abs_of_nonneg rounded
  · have negated : FloatFormat.bf16.round (-m) = -FloatFormat.bf16.round m := Rounding.roundTo_neg _ _ _
    simp only [F32.signed, ite_true, negated, abs_neg, abs_of_nonneg rounded]

/-- The conversion of an accumulated value. -/
theorem converted_error (target : Target) {bits : Word} {exact size tolerance floor : ℚ}
    (exactLe : |exact| ≤ size)
    (range : (1 + tolerance) * size + floor < FloatFormat.bf16.maxFinite + 2 ^ (119 : ℤ))
    (value : ∃ r, F32.number? bits = some r ∧ |r - exact| ≤ tolerance * size + floor) :
    ∃ r, F32.number? (F32.ofBf16 (F32.toBf16 target bits)) = some r ∧
      |r - exact| ≤ (bf16Unit + (1 + bf16Unit) * tolerance) * size + ((1 + bf16Unit) * floor + bf16Eta) := by
  obtain ⟨sum, number, error⟩ := value
  have sumLe : |sum| ≤ (1 + tolerance) * size + floor := by
    have := abs_sub_abs_le_abs_sub sum exact
    linarith
  obtain ⟨code, rounding⟩ := to_bf16_error target number (sumLe.trans_lt range)
  refine ⟨_, code, ?_⟩
  have unitNonneg : 0 ≤ bf16Unit := by unfold bf16Unit; positivity
  have scaled := mul_le_mul_of_nonneg_left sumLe unitNonneg
  have split := abs_sub_le (FloatFormat.bf16.round sum) sum exact
  linarith

/-- A result within bf16's range is within that of binary32. -/
theorem noOverflow_of_bf16 {x : ℚ} (nonneg : 0 ≤ x)
    (range : x < FloatFormat.bf16.maxFinite + 2 ^ (119 : ℤ)) : F32.NoOverflow x := by
  unfold F32.NoOverflow
  rw [abs_of_nonneg nonneg]
  refine range.trans ?_
  rw [F32.bf16_maxFinite, F32.maxFinite_eq]
  norm_num

theorem abs_sum_le_sizes {α : Type} (value size : α → ℚ) (items : List α)
    (bounded : ∀ item ∈ items, |value item| ≤ size item) :
    |(items.map value).sum| ≤ (items.map size).sum := by
  induction items with
  | nil => simp
  | cons item rest ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    exact (abs_add_le _ _).trans (add_le_add (bounded item List.mem_cons_self)
      (ih fun other member => bounded other (List.mem_cons_of_mem _ member)))

theorem gemmFp32Bound_nonneg (grouping : Option Grouping) (count : ℕ) :
    0 ≤ (gemmFp32Bound grouping count).1 ∧ 0 ≤ (gemmFp32Bound grouping count).2 := by
  have := eta32_pos
  cases grouping with
  | none =>
    have growth : 1 ≤ roundings count := one_le_pow₀ (by linarith [unit32_pos])
    exact ⟨by simp only [gemmFp32Bound]; linarith, by simp only [gemmFp32Bound]; positivity⟩
  | some grouping =>
    have growth : 1 ≤ addendGrowth ^ (count / grouping.size) := one_le_pow₀ addendGrowth_ge
    have product := productGrowth_ge grouping
    exact ⟨by simp only [gemmFp32Bound]; nlinarith, by simp only [gemmFp32Bound]; positivity⟩

/-- The error of the groups, with one tolerance for the start and the products. -/
theorem alignedError_le (grouping : Grouping) (count : ℕ) {start products : ℚ} (startNonneg : 0 ≤ start) :
    alignedError grouping (count / grouping.size) start products ≤
      (gemmFp32Bound (some grouping) count).1 * (start + products) +
        (gemmFp32Bound (some grouping) count).2 := by
  have growth : 1 ≤ addendGrowth ^ (count / grouping.size) := one_le_pow₀ addendGrowth_ge
  have product := productGrowth_ge grouping
  have : 0 ≤ (productGrowth grouping - 1) * addendGrowth ^ (count / grouping.size) * start :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) startNonneg
  simp only [alignedError, gemmFp32Bound]
  linarith

theorem gemm_fp32_expected : GemmFp32Expected := by
  intro device aligned steps init old count pairs size bound lengths hinit finite range
  have sizeNonneg : 0 ≤ sizeSum pairs := sizeSum_nonneg pairs
  have error := alignedError_le .whole pairs.length (products := sizeSum pairs) (abs_nonneg old)
  obtain ⟨r, value, close⟩ := chain_expected device aligned steps init old count lengths hinit finite
    (noOverflow_mono range (by
      unfold halvesError
      rw [abs_of_nonneg (add_nonneg (add_nonneg (abs_nonneg _) sizeNonneg)
        (alignedError_nonneg _ _ (abs_nonneg _) sizeNonneg))]
      simp only [size, bound]
      linarith))
  exact ⟨r, value, close.trans error⟩

theorem gemm_bf16_expected : GemmBf16Expected := by
  intro target aligned steps init old count pairs size bound result lengths hinit finite range
  have sizeNonneg : 0 ≤ size := add_nonneg (abs_nonneg _) (sizeSum_nonneg pairs)
  obtain ⟨tolerance, floor⟩ := gemmFp32Bound_nonneg (some .whole) pairs.length
  refine converted_error target ?_ range (gemm_fp32_expected (device target) aligned steps init old count
    lengths hinit finite (noOverflow_of_bf16 (by positivity) range))
  refine (abs_add_le _ _).trans (add_le_add le_rfl (abs_sum_le_sizes _ _ _ fun pair member => ?_))
  rw [← halfProduct_eq]
  exact abs_le_termSize (term .bf16 .bf16 (pair.1.toNat, pair.2.toNat))

theorem gemm_format_fp32_expected : GemmFormatFp32Expected := by
  intro target aligned form kept real steps init old count pairs size bound lengths hinit finite range
  have sizeNonneg : 0 ≤ Factors.sizeSum target form.format pairs := Factors.sizeSum_nonneg ..
  have error : Factors.error target form.format pairs.length |old| (Factors.sizeSum target form.format pairs) ≤
      bound.1 * size + bound.2 := by
    simp only [Factors.error, bound, size]
    cases Factors.grouping target form.format with
    | none => exact le_rfl
    | some grouping => exact alignedError_le grouping _ (abs_nonneg _)
  obtain ⟨r, value, close⟩ := format_chain_expected target aligned form kept real steps init old count lengths hinit
    finite (noOverflow_mono range (by
      rw [abs_of_nonneg (add_nonneg (add_nonneg (abs_nonneg _) sizeNonneg)
        (Factors.error_nonneg _ _ _ (abs_nonneg _) sizeNonneg))]
      linarith))
  exact ⟨r, value, close.trans error⟩

theorem gemm_format_bf16_expected : GemmFormatBf16Expected := by
  intro target aligned form kept real steps init old count pairs size grouping bound result lengths hinit finite range
  have sizeNonneg : 0 ≤ size := add_nonneg (abs_nonneg _) (Factors.sizeSum_nonneg ..)
  obtain ⟨tolerance, floor⟩ := gemmFp32Bound_nonneg grouping pairs.length
  refine converted_error target ?_ range (gemm_format_fp32_expected target aligned form kept real steps init old count
    lengths hinit finite (noOverflow_of_bf16 (by positivity) range))
  exact (abs_add_le _ _).trans (add_le_add le_rfl
    (abs_sum_le_sizes _ _ _ fun pair _ => Factors.abs_product_le_size target form.format pair))

end AMDGPU.Reconstruct.Numerics
