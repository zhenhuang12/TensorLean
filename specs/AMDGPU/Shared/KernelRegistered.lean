import AMDGPU.AITER.AttentionSelectProof
import AMDGPU.AITER.AttnFwdSatisfiable
import AMDGPU.AITER.BwdNoncausalSatisfiable
import AMDGPU.Shared.KernelBuffers
import AMDGPU.Shared.KernelFlash2
import AMDGPU.Shared.KernelFlash2Bwd
import AMDGPU.Shared.KernelFlash2Fwd
import AMDGPU.Shared.KernelFlash3
import AMDGPU.Shared.KernelFlash3Bwd
import AMDGPU.Shared.KernelFlash3Fwd
import AMDGPU.Shared.KernelGemm
import AMDGPU.Shared.KernelGemmBatched
import AMDGPU.Shared.KernelGemmLogits
import AMDGPU.Shared.KernelGemmPrenorm
import AMDGPU.Shared.KernelGemmSm100
import AMDGPU.Shared.KernelGemmSm90

/-!
One theorem for each statement of a PTX specification file. Several files share a statement, and the
sign-off counts a theorem for one row only, so each row states its own. The statements of the two official
AITER kernels are with the FlashAttention-2 files whose mathematics they compute.
-/

namespace AMDGPU.Shared.Rows

-- `deepgemm/src/deep_gemm/include/deep_gemm/common/types.lean`
namespace GemmTypes
theorem gemm_type_expected : Shared.Gemm.GemmTypeExpected := Shared.Gemm.gemm_type_expected
theorem gemm_expected : Shared.Gemm.GemmExpected := Shared.Gemm.gemm_expected
theorem written_expected : Shared.Gemm.WrittenExpected := Shared.Gemm.written_expected
theorem stored_expected : Shared.Gemm.StoredExpected := Shared.Gemm.stored_expected
theorem group_start_expected : Shared.Gemm.GroupStartExpected := Shared.Gemm.group_start_expected
theorem valid_expected : Shared.Gemm.ValidExpected := Shared.Gemm.valid_expected
theorem within_expected : Shared.Gemm.WithinExpected := Shared.Gemm.within_expected
theorem magnitudes_expected : Shared.Gemm.MagnitudesExpected := Shared.Gemm.magnitudes_expected
theorem if_accum_expected : Shared.Gemm.IfAccumExpected := Shared.Gemm.if_accum_expected
end GemmTypes

-- `deepgemm/src/deep_gemm/include/deep_gemm/epilogue/operators.lean`
namespace Epilogue
theorem epilogue_expected : Shared.Gemm.EpilogueExpected := Shared.Gemm.epilogue_expected
theorem sm100_operands_expected : Shared.Gemm.Sm100OperandsExpected :=
  Shared.Gemm.sm100_operands_expected
end Epilogue

-- `deepgemm/src/deep_gemm/include/deep_gemm/impls/sm100_bf16_gemm.lean`
namespace Sm100Bf16Gemm
theorem sm100_bf16_expected : Shared.Gemm.Sm100Bf16Expected := Shared.Gemm.sm100_bf16_expected
theorem sm100_bf16_pre_expected : Shared.Gemm.Sm100Bf16PreExpected := Shared.Gemm.sm100_bf16_pre_expected
theorem sm100_bf16_launch_expected : Shared.Gemm.Sm100Bf16LaunchExpected :=
  Shared.Gemm.sm100_bf16_launch_expected
theorem sm100_bf16_layout_expected : Shared.Gemm.Sm100Bf16LayoutExpected :=
  Shared.Gemm.sm100_bf16_layout_expected
theorem mgrouped_psum_expected : Shared.Gemm.MGroupedPsumExpected := Shared.Gemm.mgrouped_psum_expected
theorem kgrouped_psum_expected : Shared.Gemm.KGroupedPsumExpected := Shared.Gemm.kgrouped_psum_expected
theorem psum_pre_expected : Shared.Gemm.PsumPreExpected := Shared.Gemm.psum_pre_expected
theorem psum_launch_expected : Shared.Gemm.PsumLaunchExpected := Shared.Gemm.psum_launch_expected
theorem psum_layout_expected : Shared.Gemm.PsumLayoutExpected := Shared.Gemm.psum_layout_expected
theorem gemm_buffers_expected : Shared.GemmBuffersExpected := Shared.gemm_buffers_expected
end Sm100Bf16Gemm

-- `deepgemm/src/deep_gemm/include/deep_gemm/impls/sm100_fp8_fp4_gemm_1d1d.lean`
namespace Sm100Fp8Fp4Gemm1d1d
theorem sm100_fp8_expected : Shared.Gemm.Sm100Fp8Expected := Shared.Gemm.sm100_fp8_expected
theorem sm100_fp8_scales_expected : Shared.Gemm.Sm100Fp8ScalesExpected :=
  Shared.Gemm.sm100_fp8_scales_expected
theorem sm100_fp8_pre_expected : Shared.Gemm.Sm100Fp8PreExpected := Shared.Gemm.sm100_fp8_pre_expected
theorem sm100_fp8_launch_expected : Shared.Gemm.Sm100Fp8LaunchExpected :=
  Shared.Gemm.sm100_fp8_launch_expected
theorem sm100_fp8_layout_expected : Shared.Gemm.Sm100Fp8LayoutExpected :=
  Shared.Gemm.sm100_fp8_layout_expected
theorem sm100_operands_expected : Shared.Gemm.Sm100OperandsExpected :=
  Shared.Gemm.sm100_operands_expected
theorem gemm_buffers_expected : Shared.GemmBuffersExpected := Shared.gemm_buffers_expected
end Sm100Fp8Fp4Gemm1d1d

-- `deepgemm/src/deep_gemm/include/deep_gemm/impls/sm100_mqa_logits.lean`
namespace Sm100MqaLogits
theorem sm100_logits_expected : Shared.Gemm.Sm100LogitsExpected := Shared.Gemm.sm100_logits_expected
theorem sm100_paged_logits_expected : Shared.Gemm.Sm100PagedLogitsExpected :=
  Shared.Gemm.sm100_paged_logits_expected
theorem sm100_logits_pre_expected : Shared.Gemm.Sm100LogitsPreExpected :=
  Shared.Gemm.sm100_logits_pre_expected
theorem sm100_paged_logits_pre_expected : Shared.Gemm.Sm100PagedLogitsPreExpected :=
  Shared.Gemm.sm100_paged_logits_pre_expected
theorem sm100_logits_launch_expected : Shared.Gemm.Sm100LogitsLaunchExpected :=
  Shared.Gemm.sm100_logits_launch_expected
theorem sm100_paged_logits_launch_expected : Shared.Gemm.Sm100PagedLogitsLaunchExpected :=
  Shared.Gemm.sm100_paged_logits_launch_expected
theorem sm100_logits_layout_expected : Shared.Gemm.Sm100LogitsLayoutExpected :=
  Shared.Gemm.sm100_logits_layout_expected
theorem sm100_paged_logits_layout_expected : Shared.Gemm.Sm100PagedLogitsLayoutExpected :=
  Shared.Gemm.sm100_paged_logits_layout_expected
theorem logits_buffers_expected : Shared.LogitsBuffersExpected := Shared.logits_buffers_expected
end Sm100MqaLogits

-- `deepgemm/src/deep_gemm/include/deep_gemm/impls/sm100_tf32_hc_prenorm_gemm.lean`
namespace Sm100Tf32HcPrenormGemm
theorem prenorm_expected : Shared.Gemm.PrenormExpected := Shared.Gemm.prenorm_expected
theorem prenorm_cover_expected : Shared.Gemm.PrenormCoverExpected := Shared.Gemm.prenorm_cover_expected
theorem prenorm_input_expected : Shared.Gemm.PrenormInputExpected := Shared.Gemm.prenorm_input_expected
theorem prenorm_layout_expected : Shared.Gemm.PrenormLayoutExpected :=
  Shared.Gemm.prenorm_layout_expected
theorem prenorm_launch_expected : Shared.Gemm.PrenormLaunchExpected :=
  Shared.Gemm.prenorm_launch_expected
theorem logits_buffers_expected : Shared.LogitsBuffersExpected := Shared.logits_buffers_expected
end Sm100Tf32HcPrenormGemm

-- `deepgemm/src/deep_gemm/include/deep_gemm/impls/sm90_bf16_gemm.lean`
namespace Sm90Bf16Gemm
theorem sm90_bf16_expected : Shared.Gemm.Sm90Bf16Expected := Shared.Gemm.sm90_bf16_expected
theorem sm90_bf16_pre_expected : Shared.Gemm.Sm90Bf16PreExpected := Shared.Gemm.sm90_bf16_pre_expected
theorem sm90_bf16_launch_expected : Shared.Gemm.Sm90Bf16LaunchExpected :=
  Shared.Gemm.sm90_bf16_launch_expected
theorem sm90_bf16_layout_expected : Shared.Gemm.Sm90Bf16LayoutExpected :=
  Shared.Gemm.sm90_bf16_layout_expected
theorem gemm_buffers_expected : Shared.GemmBuffersExpected := Shared.gemm_buffers_expected
end Sm90Bf16Gemm

-- `deepgemm/src/deep_gemm/include/deep_gemm/impls/sm90_fp8_gemm_1d1d.lean`
namespace Sm90Fp8Gemm1d1d
theorem sm90_fp8_1d1d_expected : Shared.Gemm.Sm90Fp81d1dExpected := Shared.Gemm.sm90_fp8_1d1d_expected
theorem sm90_fp8_1d1d_scales_expected : Shared.Gemm.Sm90Fp81d1dScalesExpected :=
  Shared.Gemm.sm90_fp8_1d1d_scales_expected
theorem sm90_fp8_1d1d_pre_expected : Shared.Gemm.Sm90Fp81d1dPreExpected :=
  Shared.Gemm.sm90_fp8_1d1d_pre_expected
theorem sm90_fp8_1d1d_launch_expected : Shared.Gemm.Sm90Fp81d1dLaunchExpected :=
  Shared.Gemm.sm90_fp8_1d1d_launch_expected
theorem sm90_fp8_1d1d_layout_expected : Shared.Gemm.Sm90Fp81d1dLayoutExpected :=
  Shared.Gemm.sm90_fp8_1d1d_layout_expected
theorem gemm_buffers_expected : Shared.GemmBuffersExpected := Shared.gemm_buffers_expected
end Sm90Fp8Gemm1d1d

-- `deepgemm/src/deep_gemm/include/deep_gemm/impls/sm90_fp8_gemm_1d2d.lean`
namespace Sm90Fp8Gemm1d2d
theorem sm90_fp8_1d2d_expected : Shared.Gemm.Sm90Fp81d2dExpected := Shared.Gemm.sm90_fp8_1d2d_expected
theorem sm90_fp8_1d2d_scales_expected : Shared.Gemm.Sm90Fp81d2dScalesExpected :=
  Shared.Gemm.sm90_fp8_1d2d_scales_expected
theorem sm90_fp8_1d2d_pre_expected : Shared.Gemm.Sm90Fp81d2dPreExpected :=
  Shared.Gemm.sm90_fp8_1d2d_pre_expected
theorem sm90_fp8_1d2d_launch_expected : Shared.Gemm.Sm90Fp81d2dLaunchExpected :=
  Shared.Gemm.sm90_fp8_1d2d_launch_expected
theorem sm90_fp8_1d2d_layout_expected : Shared.Gemm.Sm90Fp81d2dLayoutExpected :=
  Shared.Gemm.sm90_fp8_1d2d_layout_expected
theorem gemm_buffers_expected : Shared.GemmBuffersExpected := Shared.gemm_buffers_expected
end Sm90Fp8Gemm1d2d

-- `deepgemm/src/deep_gemm/include/deep_gemm/impls/sm90_fp8_mqa_logits.lean`
namespace Sm90Fp8MqaLogits
theorem logits_expected : Shared.Gemm.LogitsExpected := Shared.Gemm.logits_expected
theorem logits_pre_expected : Shared.Gemm.LogitsPreExpected := Shared.Gemm.logits_pre_expected
theorem logits_launch_expected : Shared.Gemm.LogitsLaunchExpected := Shared.Gemm.logits_launch_expected
theorem logits_layout_expected : Shared.Gemm.LogitsLayoutExpected := Shared.Gemm.logits_layout_expected
theorem logits_buffers_expected : Shared.LogitsBuffersExpected := Shared.logits_buffers_expected
end Sm90Fp8MqaLogits

-- `deepgemm/src/deep_gemm/include/deep_gemm/impls/sm90_fp8_paged_mqa_logits.lean`
namespace Sm90Fp8PagedMqaLogits
theorem paged_logits_expected : Shared.Gemm.PagedLogitsExpected := Shared.Gemm.paged_logits_expected
theorem paged_logits_pre_expected : Shared.Gemm.PagedLogitsPreExpected :=
  Shared.Gemm.paged_logits_pre_expected
theorem paged_logits_launch_expected : Shared.Gemm.PagedLogitsLaunchExpected :=
  Shared.Gemm.paged_logits_launch_expected
theorem paged_logits_layout_expected : Shared.Gemm.PagedLogitsLayoutExpected :=
  Shared.Gemm.paged_logits_layout_expected
theorem logits_buffers_expected : Shared.LogitsBuffersExpected := Shared.logits_buffers_expected
end Sm90Fp8PagedMqaLogits

-- `deepgemm/src/deep_gemm/include/deep_gemm/impls/sm90_tf32_hc_prenorm_gemm.lean`
namespace Sm90Tf32HcPrenormGemm
theorem prenorm_expected : Shared.Gemm.PrenormExpected := Shared.Gemm.prenorm_expected
theorem prenorm_cover_expected : Shared.Gemm.PrenormCoverExpected := Shared.Gemm.prenorm_cover_expected
theorem prenorm_input_expected : Shared.Gemm.PrenormInputExpected := Shared.Gemm.prenorm_input_expected
theorem prenorm_layout_expected : Shared.Gemm.PrenormLayoutExpected :=
  Shared.Gemm.prenorm_layout_expected
theorem prenorm_launch_expected : Shared.Gemm.PrenormLaunchExpected :=
  Shared.Gemm.prenorm_launch_expected
theorem logits_buffers_expected : Shared.LogitsBuffersExpected := Shared.logits_buffers_expected
end Sm90Tf32HcPrenormGemm

-- `deepgemm/src/deep_gemm/include/deep_gemm/impls/sm100_bmk_bnk_mn.lean`
namespace Sm100BmkBnkMn
theorem batched_expected : Shared.Gemm.BatchedExpected := Shared.Gemm.batched_expected
theorem batched_pre_expected : Shared.Gemm.BatchedPreExpected := Shared.Gemm.batched_pre_expected
theorem batched_launch_expected : Shared.Gemm.BatchedLaunchExpected := Shared.Gemm.batched_launch_expected
theorem batched_layout_expected : Shared.Gemm.BatchedLayoutExpected := Shared.Gemm.batched_layout_expected
theorem batched_buffers_expected : Shared.Gemm.BatchedBuffersExpected := Shared.Gemm.batched_buffers_expected
end Sm100BmkBnkMn

-- `deepgemm/src/deep_gemm/include/deep_gemm/impls/sm90_bmk_bnk_mn.lean`
namespace Sm90BmkBnkMn
theorem batched_expected : Shared.Gemm.BatchedExpected := Shared.Gemm.batched_expected
theorem batched_pre_expected : Shared.Gemm.BatchedPreExpected := Shared.Gemm.batched_pre_expected
theorem batched_launch_expected : Shared.Gemm.BatchedLaunchExpected := Shared.Gemm.batched_launch_expected
theorem batched_layout_expected : Shared.Gemm.BatchedLayoutExpected := Shared.Gemm.batched_layout_expected
theorem batched_buffers_expected : Shared.Gemm.BatchedBuffersExpected := Shared.Gemm.batched_buffers_expected
end Sm90BmkBnkMn

-- `flash_attention_2/src/csrc/flash_attn/src/flash.lean`
namespace Flash2Problem
theorem scores_expected : Shared.Flash2.ScoresExpected := Shared.Flash2.scores_expected
theorem scores_formula_expected : Shared.Flash2.ScoresFormulaExpected :=
  Shared.Flash2.scores_formula_expected
theorem dscores_formula_expected : Shared.Flash2.DscoresFormulaExpected :=
  Shared.Flash2.dscores_formula_expected
theorem dscores_expected : Shared.Flash2.DscoresExpected := Shared.Flash2.dscores_expected
theorem visible_expected : Shared.Flash2.VisibleExpected := Shared.Flash2.visible_expected
theorem batch_problem_expected : Shared.Flash2.BatchProblemExpected :=
  Shared.Flash2.batch_problem_expected
end Flash2Problem

-- `flash_attention_2/src/csrc/flash_attn/src/flash_bwd_launch_template.lean`
namespace Flash2Backward
theorem accum_place_expected : Shared.Flash2.AccumPlaceExpected := Shared.Flash2.accum_place_expected
theorem dot_do_o_expected : Shared.Flash2.DotDoOExpected := Shared.Flash2.dot_do_o_expected
theorem dot_do_o_state_expected : Shared.Flash2.DotDoOStateExpected :=
  Shared.Flash2.dot_do_o_state_expected
theorem dot_do_o_pre_expected : Shared.Flash2.DotDoOPreExpected := Shared.Flash2.dot_do_o_pre_expected
theorem dot_do_o_launch_expected : Shared.Flash2.DotDoOLaunchExpected :=
  Shared.Flash2.dot_do_o_launch_expected
theorem dot_do_o_layout_expected : Shared.Flash2.DotDoOLayoutExpected :=
  Shared.Flash2.dot_do_o_layout_expected
theorem dq_accum_expected : Shared.Flash2.DqAccumExpected := Shared.Flash2.dq_accum_expected
theorem dk_dv_expected : Shared.Flash2.DkDvExpected := Shared.Flash2.dk_dv_expected
theorem dq_dk_dv_pre_expected : Shared.Flash2.DqDkDvPreExpected := Shared.Flash2.dq_dk_dv_pre_expected
theorem dq_dk_dv_launch_expected : Shared.Flash2.DqDkDvLaunchExpected :=
  Shared.Flash2.dq_dk_dv_launch_expected
theorem dq_dk_dv_layout_expected : Shared.Flash2.DqDkDvLayoutExpected :=
  Shared.Flash2.dq_dk_dv_layout_expected
theorem convert_dq_expected : Shared.Flash2.ConvertDqExpected := Shared.Flash2.convert_dq_expected
theorem convert_dq_pre_expected : Shared.Flash2.ConvertDqPreExpected :=
  Shared.Flash2.convert_dq_pre_expected
theorem convert_dq_launch_expected : Shared.Flash2.ConvertDqLaunchExpected :=
  Shared.Flash2.convert_dq_launch_expected
theorem convert_dq_layout_expected : Shared.Flash2.ConvertDqLayoutExpected :=
  Shared.Flash2.convert_dq_layout_expected
theorem flash2_buffers_expected : Shared.Flash2BuffersExpected := Shared.flash2_buffers_expected

namespace BwdNoncausal
theorem descriptor_expected : AITER.BwdNoncausal.DescriptorExpected :=
  AITER.BwdNoncausal.descriptor_expected
theorem vars_fit : AITER.BwdNoncausal.VarsFit := AITER.BwdNoncausal.vars_fit
theorem binding_expected : AITER.BwdNoncausal.BindingExpected := AITER.BwdNoncausal.binding_expected
theorem divisibility_expected : AITER.BwdNoncausal.DivisibilityExpected :=
  AITER.BwdNoncausal.divisibility_expected
theorem build_expected : AITER.BwdNoncausal.BuildExpected := AITER.BwdNoncausal.build_expected
theorem supported_expected : AITER.BwdNoncausal.SupportedExpected :=
  AITER.BwdNoncausal.supported_expected
theorem result_expected : AITER.BwdNoncausal.ResultExpected := AITER.BwdNoncausal.result_expected
theorem pre_expected : AITER.BwdNoncausal.PreExpected := AITER.BwdNoncausal.pre_expected
theorem domain_expected : AITER.BwdNoncausal.DomainExpected := AITER.BwdNoncausal.domain_expected
theorem tolerance_domain_expected : AITER.BwdNoncausal.ToleranceDomainExpected :=
  AITER.BwdNoncausal.tolerance_domain_expected
theorem lse_range_alone : AITER.BwdNoncausal.LseRangeAlone := AITER.BwdNoncausal.lse_range_alone
theorem launch_expected : AITER.BwdNoncausal.LaunchExpected := AITER.BwdNoncausal.launch_expected
theorem launch_exists : AITER.BwdNoncausal.LaunchExists := AITER.BwdNoncausal.launch_exists
theorem layout_expected : AITER.BwdNoncausal.LayoutExpected := AITER.BwdNoncausal.layout_expected
theorem buffers_expected : AITER.BwdNoncausal.BuffersExpected := AITER.BwdNoncausal.buffers_expected
theorem satisfiable_expected : AITER.BwdNoncausal.SatisfiableExpected :=
  AITER.BwdNoncausal.satisfiable_expected
theorem tolerance_satisfiable_expected : AITER.BwdNoncausal.ToleranceSatisfiableExpected :=
  AITER.BwdNoncausal.tolerance_satisfiable_expected
theorem mem_spec_expected : AITER.BwdNoncausal.MemSpecExpected := AITER.BwdNoncausal.mem_spec_expected
theorem sizes_expected : AITER.BwdNoncausal.SizesExpected := AITER.BwdNoncausal.sizes_expected
theorem backward_covers_expected : AITER.AttentionSelect.BackwardCoversExpected :=
  AITER.AttentionSelect.backward_covers_expected
theorem backward_served_expected : AITER.AttentionSelect.BackwardServedExpected :=
  AITER.AttentionSelect.backward_served_expected
theorem backward_contract_expected : AITER.AttentionSelect.BackwardContractExpected :=
  AITER.AttentionSelect.backward_contract_expected
theorem backward_boundary_expected : AITER.AttentionSelect.BackwardBoundaryExpected :=
  AITER.AttentionSelect.backward_boundary_expected
end BwdNoncausal
end Flash2Backward

-- `flash_attention_2/src/csrc/flash_attn/src/flash_fwd_launch_template.lean`
namespace Flash2Forward
theorem forward_expected : Shared.Flash2.ForwardExpected := Shared.Flash2.forward_expected
theorem forward_pre_expected : Shared.Flash2.ForwardPreExpected := Shared.Flash2.forward_pre_expected
theorem forward_launch_expected : Shared.Flash2.ForwardLaunchExpected :=
  Shared.Flash2.forward_launch_expected
theorem forward_layout_expected : Shared.Flash2.ForwardLayoutExpected :=
  Shared.Flash2.forward_layout_expected
theorem cache_append_expected : Shared.Flash2.CacheAppendExpected := Shared.Flash2.cache_append_expected
theorem cache_keep_expected : Shared.Flash2.CacheKeepExpected := Shared.Flash2.cache_keep_expected
theorem split_forward_expected : Shared.Flash2.SplitForwardExpected :=
  Shared.Flash2.split_forward_expected
theorem split_forward_pre_expected : Shared.Flash2.SplitForwardPreExpected :=
  Shared.Flash2.split_forward_pre_expected
theorem split_forward_launch_expected : Shared.Flash2.SplitForwardLaunchExpected :=
  Shared.Flash2.split_forward_launch_expected
theorem split_forward_layout_expected : Shared.Flash2.SplitForwardLayoutExpected :=
  Shared.Flash2.split_forward_layout_expected
theorem combine_expected : Shared.Flash2.CombineExpected := Shared.Flash2.combine_expected
theorem combine_pre_expected : Shared.Flash2.CombinePreExpected := Shared.Flash2.combine_pre_expected
theorem combine_launch_expected : Shared.Flash2.CombineLaunchExpected :=
  Shared.Flash2.combine_launch_expected
theorem combine_layout_expected : Shared.Flash2.CombineLayoutExpected :=
  Shared.Flash2.combine_layout_expected
theorem flash2_buffers_expected : Shared.Flash2BuffersExpected := Shared.flash2_buffers_expected

namespace AttnFwd
theorem descriptor_expected : AITER.AttnFwd.DescriptorExpected := AITER.AttnFwd.descriptor_expected
theorem target_descriptor_expected : AITER.AttnFwd.TargetDescriptorExpected :=
  AITER.AttnFwd.target_descriptor_expected
theorem vars_fit : AITER.AttnFwd.VarsFit := AITER.AttnFwd.vars_fit
theorem binding_expected : AITER.AttnFwd.BindingExpected := AITER.AttnFwd.binding_expected
theorem divisibility_expected : AITER.AttnFwd.DivisibilityExpected := AITER.AttnFwd.divisibility_expected
theorem build_expected : AITER.AttnFwd.BuildExpected := AITER.AttnFwd.build_expected
theorem supported_expected : AITER.AttnFwd.SupportedExpected := AITER.AttnFwd.supported_expected
theorem result_expected : AITER.AttnFwd.ResultExpected := AITER.AttnFwd.result_expected
theorem pre_expected : AITER.AttnFwd.PreExpected := AITER.AttnFwd.pre_expected
theorem launch_expected : AITER.AttnFwd.LaunchExpected := AITER.AttnFwd.launch_expected
theorem launch_exists : AITER.AttnFwd.LaunchExists := AITER.AttnFwd.launch_exists
theorem layout_expected : AITER.AttnFwd.LayoutExpected := AITER.AttnFwd.layout_expected
theorem buffers_expected : AITER.AttnFwd.BuffersExpected := AITER.AttnFwd.buffers_expected
theorem satisfiable_expected : AITER.AttnFwd.SatisfiableExpected := AITER.AttnFwd.satisfiable_expected
theorem target_satisfiable_expected : AITER.AttnFwd.TargetSatisfiableExpected :=
  AITER.AttnFwd.target_satisfiable_expected
theorem mem_spec_expected : AITER.AttnFwd.MemSpecExpected := AITER.AttnFwd.mem_spec_expected
theorem sizes_expected : AITER.AttnFwd.SizesExpected := AITER.AttnFwd.sizes_expected
theorem domain_expected : AITER.AttnFwd.DomainExpected := AITER.AttnFwd.domain_expected
theorem forward_covers_expected : AITER.AttentionSelect.ForwardCoversExpected :=
  AITER.AttentionSelect.forward_covers_expected
theorem forward_served_expected : AITER.AttentionSelect.ForwardServedExpected :=
  AITER.AttentionSelect.forward_served_expected
theorem forward_contract_expected : AITER.AttentionSelect.ForwardContractExpected :=
  AITER.AttentionSelect.forward_contract_expected
theorem forward_boundary_expected : AITER.AttentionSelect.ForwardBoundaryExpected :=
  AITER.AttentionSelect.forward_boundary_expected
theorem configs_expected : AITER.AttentionSelect.ConfigsExpected := AITER.AttentionSelect.configs_expected
end AttnFwd
end Flash2Forward

-- `flash_attention_3/src/hopper/flash.lean`
namespace Flash3Problem
theorem scores_expected : Shared.Flash3.ScoresExpected := Shared.Flash3.scores_expected
theorem host_scale_expected : Shared.Flash3.HostScaleExpected := Shared.Flash3.host_scale_expected
theorem dscores_value_expected : Shared.Flash3.DscoresValueExpected :=
  Shared.Flash3.dscores_value_expected
theorem dscores_expected : Shared.Flash3.DscoresExpected := Shared.Flash3.dscores_expected
theorem visible_expected : Shared.Flash3.VisibleExpected := Shared.Flash3.visible_expected
theorem forward_expected : Shared.Flash3.ForwardExpected := Shared.Flash3.forward_expected
theorem batch_forward_expected : Shared.Flash3.BatchForwardExpected :=
  Shared.Flash3.batch_forward_expected
theorem forward_magnitude_expected : Shared.Flash3.ForwardMagnitudeExpected :=
  Shared.Flash3.forward_magnitude_expected
theorem batch_forward_magnitude_expected : Shared.Flash3.BatchForwardMagnitudeExpected :=
  Shared.Flash3.batch_forward_magnitude_expected
theorem forward_valid_expected : Shared.Flash3.ForwardValidExpected :=
  Shared.Flash3.forward_valid_expected
theorem rotary_fields_expected : Shared.Flash3.RotaryFieldsExpected :=
  Shared.Flash3.rotary_fields_expected
theorem grads_expected : Shared.Flash3.GradsExpected := Shared.Flash3.grads_expected
theorem grads_magnitude_expected : Shared.Flash3.GradsMagnitudeExpected :=
  Shared.Flash3.grads_magnitude_expected
theorem backward_expected : Shared.Flash3.BackwardExpected := Shared.Flash3.backward_expected
theorem backward_magnitude_expected : Shared.Flash3.BackwardMagnitudeExpected :=
  Shared.Flash3.backward_magnitude_expected
theorem backward_valid_expected : Shared.Flash3.BackwardValidExpected :=
  Shared.Flash3.backward_valid_expected
end Flash3Problem

-- `flash_attention_3/src/hopper/flash_bwd_kernel_sm90.lean`
namespace Flash3Backward
theorem gradients_state_expected : Shared.Flash3.GradientsStateExpected :=
  Shared.Flash3.gradients_state_expected
theorem gradients_pre_expected : Shared.Flash3.GradientsPreExpected :=
  Shared.Flash3.gradients_pre_expected
theorem gradients_launch_expected : Shared.Flash3.GradientsLaunchExpected :=
  Shared.Flash3.gradients_launch_expected
theorem gradients_layout_expected : Shared.Flash3.GradientsLayoutExpected :=
  Shared.Flash3.gradients_layout_expected
theorem flash3_buffers_expected : Shared.Flash3BuffersExpected := Shared.flash3_buffers_expected
end Flash3Backward

-- `flash_attention_3/src/hopper/flash_bwd_postprocess_kernel.lean`
namespace Flash3Postprocess
theorem postprocess_expected : Shared.Flash3.PostprocessExpected := Shared.Flash3.postprocess_expected
theorem postprocess_pre_expected : Shared.Flash3.PostprocessPreExpected :=
  Shared.Flash3.postprocess_pre_expected
theorem postprocess_launch_expected : Shared.Flash3.PostprocessLaunchExpected :=
  Shared.Flash3.postprocess_launch_expected
theorem postprocess_layout_expected : Shared.Flash3.PostprocessLayoutExpected :=
  Shared.Flash3.postprocess_layout_expected
theorem flash3_buffers_expected : Shared.Flash3BuffersExpected := Shared.flash3_buffers_expected
end Flash3Postprocess

-- `flash_attention_3/src/hopper/flash_bwd_preprocess_kernel.lean`
namespace Flash3Preprocess
theorem warpgroup_place_expected : Shared.Flash3.WarpgroupPlaceExpected :=
  Shared.Flash3.warpgroup_place_expected
theorem preprocess_rows_expected : Shared.Flash3.PreprocessRowsExpected :=
  Shared.Flash3.preprocess_rows_expected
theorem preprocess_padding_expected : Shared.Flash3.PreprocessPaddingExpected :=
  Shared.Flash3.preprocess_padding_expected
theorem preprocess_state_expected : Shared.Flash3.PreprocessStateExpected :=
  Shared.Flash3.preprocess_state_expected
theorem preprocess_pre_expected : Shared.Flash3.PreprocessPreExpected :=
  Shared.Flash3.preprocess_pre_expected
theorem preprocess_launch_expected : Shared.Flash3.PreprocessLaunchExpected :=
  Shared.Flash3.preprocess_launch_expected
theorem preprocess_layout_expected : Shared.Flash3.PreprocessLayoutExpected :=
  Shared.Flash3.preprocess_layout_expected
theorem flash3_buffers_expected : Shared.Flash3BuffersExpected := Shared.flash3_buffers_expected
end Flash3Preprocess

-- `flash_attention_3/src/hopper/flash_fwd_combine_kernel.lean`
namespace Flash3Combine
theorem combine_expected : Shared.Flash3.CombineExpected := Shared.Flash3.combine_expected
theorem combine_keep_expected : Shared.Flash3.CombineKeepExpected := Shared.Flash3.combine_keep_expected
theorem combine_magnitude_expected : Shared.Flash3.CombineMagnitudeExpected :=
  Shared.Flash3.combine_magnitude_expected
theorem combine_pre_expected : Shared.Flash3.CombinePreExpected := Shared.Flash3.combine_pre_expected
theorem combine_launch_expected : Shared.Flash3.CombineLaunchExpected :=
  Shared.Flash3.combine_launch_expected
theorem combine_layout_expected : Shared.Flash3.CombineLayoutExpected :=
  Shared.Flash3.combine_layout_expected
theorem flash3_buffers_expected : Shared.Flash3BuffersExpected := Shared.flash3_buffers_expected
end Flash3Combine

-- `flash_attention_3/src/hopper/flash_fwd_kernel_sm90.lean`
namespace Flash3Forward
theorem forward_state_expected : Shared.Flash3.ForwardStateExpected :=
  Shared.Flash3.forward_state_expected
theorem forward_pre_expected : Shared.Flash3.ForwardPreExpected := Shared.Flash3.forward_pre_expected
theorem forward_launch_expected : Shared.Flash3.ForwardLaunchExpected :=
  Shared.Flash3.forward_launch_expected
theorem forward_layout_expected : Shared.Flash3.ForwardLayoutExpected :=
  Shared.Flash3.forward_layout_expected
theorem flash3_buffers_expected : Shared.Flash3BuffersExpected := Shared.flash3_buffers_expected
end Flash3Forward

end AMDGPU.Shared.Rows
