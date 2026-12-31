import AMDGPU.Reconstruct.Numerics.GemmSpec
import AMDGPU.Reconstruct.Numerics.TensorCore
import AMDGPU.Semantics.FloatOps

namespace AMDGPU.Reconstruct.Numerics

open Spec.Numerics

theorem gemm_fp32_expected : GemmFp32Expected := chain_expected

/-- The conversion of a number to bf16, as an error. -/
theorem to_bf16_error {bits : Word} {x : ℚ} (h : F32.number? bits = some x)
    (range : |x| < FloatFormat.bf16.maxFinite + 2 ^ (119 : ℤ)) :
    F32.number? (F32.ofBf16 (F32.toBf16 bits)) = some (FloatFormat.bf16.round x) ∧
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
  have code := (F32.to_bf16_expected.2.2 bits s m value).1 fits
  refine ⟨?_, format_error_expected ℚ .bf16 _⟩
  rw [F32.number?, (F32.of_bf16_expected _).1, code]
  simp only [Option.some.injEq]
  have rounded : 0 ≤ FloatFormat.bf16.round m := Rounding.roundTo_nonneg nonneg
  cases s
  · simp only [F32.signed, Bool.false_eq_true, ite_false]
    exact abs_of_nonneg rounded
  · have negated : FloatFormat.bf16.round (-m) = -FloatFormat.bf16.round m := Rounding.roundTo_neg _ _ _
    simp only [F32.signed, ite_true, negated, abs_neg, abs_of_nonneg rounded]

theorem abs_exactSum_le (pairs : List (Half × Half)) : |exactSum pairs| ≤ magnitudeSum pairs := by
  induction pairs with
  | nil => simp [exactSum, magnitudeSum]
  | cons pair rest ih =>
    simp only [exactSum, magnitudeSum, List.map_cons, List.sum_cons] at ih ⊢
    exact (abs_add_le _ _).trans (add_le_add le_rfl ih)

theorem gemm_bf16_expected : GemmBf16Expected := by
  intro device fused steps init old count pairs hinit finite range
  set size := |old| + magnitudeSum pairs with hsize
  have sizeNonneg : 0 ≤ size := by
    refine add_nonneg (abs_nonneg _) (List.sum_nonneg fun x member => ?_)
    obtain ⟨pair, _, rfl⟩ := List.mem_map.mp member
    exact abs_nonneg _
  have growth : 1 ≤ roundings pairs.length := one_le_pow₀ (by linarith [unit32_pos])
  have absNonneg : 0 ≤ (pairs.length : ℚ) * roundings pairs.length * eta32 := by
    have := eta32_pos
    positivity
  have totalNonneg : 0 ≤ accumulationSize pairs.length size := by
    unfold accumulationSize
    positivity
  obtain ⟨acc, value, error⟩ := chain_expected device fused steps init old count hinit finite (by
    unfold F32.NoOverflow
    rw [abs_of_nonneg totalNonneg]
    refine range.trans ?_
    rw [F32.bf16_maxFinite, F32.maxFinite_eq]
    norm_num)
  have exactLe : |old + exactSum pairs| ≤ size := by
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    exact abs_exactSum_le pairs
  change |acc - _| ≤ accumulationError pairs.length size at error
  have accLe : |acc| ≤ accumulationSize pairs.length size := by
    have := abs_sub_abs_le_abs_sub acc (old + exactSum pairs)
    unfold accumulationError at error
    unfold accumulationSize
    linarith
  obtain ⟨code, rounding⟩ := to_bf16_error value (accLe.trans_lt range)
  refine ⟨_, code, ?_⟩
  have unitNonneg : 0 ≤ bf16Unit := by unfold bf16Unit; positivity
  have scaled := mul_le_mul_of_nonneg_left accLe unitNonneg
  have split := abs_sub_le (FloatFormat.bf16.round acc) acc (old + exactSum pairs)
  unfold accumulationError at error
  unfold accumulationSize at scaled
  simp only [gemmBf16Bound]
  linarith

end AMDGPU.Reconstruct.Numerics
