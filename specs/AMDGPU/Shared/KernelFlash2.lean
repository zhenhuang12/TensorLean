import AMDGPU.Shared.KernelFlash2Spec
import AMDGPU.Shared.KernelAttention

noncomputable section

namespace AMDGPU.Shared.Flash2

open Spec CUDA.flash_attention_2.src.csrc.flash_attn.src

theorem scores_expected : ScoresExpected := by
  intro Hk G D Lq Lk params h i j
  obtain ⟨q, k, v, scale, left, right, cap, slopes⟩ := params
  by_cases uncapped : cap = 0 <;> cases slopes <;>
    simp [flash.scores, score, softcapped, alibiBias, uncapped] <;> rfl

theorem scores_formula_expected : ScoresFormulaExpected := by
  intro 𝕜 _ _ _ Hk G D Lq Lk params h i j
  obtain ⟨q, k, v, scale, left, right, cap, slopes⟩ := params
  by_cases uncapped : cap = 0 <;> cases slopes <;>
    simp only [flash.scores, uncapped, ite_true, ite_false] <;> rfl

theorem dscores_formula_expected : DscoresFormulaExpected := by
  intro 𝕜 _ _ _ Hk G D Lq Lk params h i j
  obtain ⟨q, k, v, scale, left, right, cap, slopes⟩ := params
  by_cases uncapped : cap = 0
  · simp [flash.dscores, uncapped]
  · simp only [flash.dscores, uncapped, ite_false]
    rfl

theorem dscores_expected : DscoresExpected := by
  intro Hk G D Lq Lk params h i j
  obtain ⟨q, k, v, scale, left, right, cap, slopes⟩ := params
  apply HasDerivAt.sub_const
  by_cases uncapped : cap = 0
  · have value : flash.dscores ⟨q, k, v, scale, left, right, cap, slopes⟩ h i j = scale := by
      simp [flash.dscores, uncapped]
    rw [value]
    simpa [softcapped, uncapped] using
      (hasDerivAt_id (dotProduct ⟨q, k, v, scale, left, right, cap, slopes⟩ h i j)).const_mul scale
  · set product := dotProduct ⟨q, k, v, scale, left, right, cap, slopes⟩ h i j with product_def
    have value : flash.dscores ⟨q, k, v, scale, left, right, cap, slopes⟩ h i j =
        scale * (1 - Real.tanh (scale * product / cap) ^ 2) := by
      simp only [flash.dscores, uncapped, ite_false]
      rfl
    rw [value]
    have inner : HasDerivAt (fun x => scale * x / cap) (scale / cap) product := by
      simpa using ((hasDerivAt_id product).const_mul scale).div_const cap
    have outer := ((hasDerivAt_tanh _).comp product inner).const_mul cap
    simp only [softcapped, uncapped, ite_false]
    refine outer.congr_deriv ?_
    field_simp

theorem visible_expected : VisibleExpected := by
  intro 𝕜 _ _ _ Hk G D Lq Lk params h i j
  simp only [flash.visible, Sees, decide_eq_true_eq]
  omega

theorem batch_problem_expected : BatchProblemExpected := by
  intro 𝕜 _ _ _ B Hk G D seqlen_q seqlen_k batch b
  refine ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro absent
    simp [flash.BatchAttn.problem, absent]
  · intro slopes present
    simp only [flash.BatchAttn.problem, present, Option.map_some]
    rfl

end AMDGPU.Shared.Flash2
