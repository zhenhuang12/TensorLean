import AMDGPU.Shared.KernelBuffer
import AMDGPU.Shared.KernelFlash2BwdSpec
import AMDGPU.Shared.KernelFlash2FwdSpec
import AMDGPU.Shared.KernelFlash3BwdSpec
import AMDGPU.Shared.KernelFlash3FwdSpec
import AMDGPU.Shared.KernelGemmLogitsSpec
import AMDGPU.Shared.KernelGemmPrenormSpec
import AMDGPU.Shared.KernelGemmSm90Spec
import AMDGPU.Shared.KernelGemmSm100Spec

/-!
The buffer around each tensor of the kernels of FlashAttention and DeepGEMM: `BuffersNamed` for every
specification, in every build.
-/

noncomputable section

namespace AMDGPU.Shared

open Spec

/-! ### FlashAttention -/

open CUDA.flash_attention_2.src.csrc.flash_attn.src in
open flash_bwd_launch_template flash_fwd_launch_template in
def Flash2BuffersExpected : Prop :=
  (∀ (B H D : ℕ) (seqlen_q : Fin B → ℕ) (clear : Bool),
    BuffersNamed (flash_bwd_dot_do_o_kernel_spec (𝕜 := ℝ) B H D seqlen_q clear)) ∧
  (∀ (B Hk G D Lk Nsplit : ℕ) (seqlen_q seqlen_k : Fin B → ℕ),
    BuffersNamed (flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel_spec (𝕜 := ℝ) B Hk G D Lk Nsplit
      seqlen_q seqlen_k)) ∧
  (∀ (Nsplit B H D : ℕ) (seqlen_q : Fin B → ℕ),
    BuffersNamed (flash_bwd_convert_dq_kernel_spec (𝕜 := ℝ) Nsplit B H D seqlen_q)) ∧
  (∀ (B Hk G D : ℕ) (seqlen_q seqlen_k : Fin B → ℕ),
    BuffersNamed (flash_fwd_kernel_spec (𝕜 := ℝ) B Hk G D seqlen_q seqlen_k)) ∧
  (∀ (B Hk G D : ℕ) (seqlen_q : Fin B → ℕ) (Ln Cap Ro R2 Nsplit : ℕ) (appends : Bool),
    BuffersNamed (flash_fwd_splitkv_kernel_spec (𝕜 := ℝ) B Hk G D seqlen_q Ln Cap Ro R2 Nsplit
      appends)) ∧
  ∀ Nsplit B H D Lq : ℕ,
    BuffersNamed (flash_fwd_splitkv_combine_kernel_spec (𝕜 := ℝ) Nsplit B H D Lq)

open CUDA.flash_attention_3.src.hopper in
open flash_bwd_preprocess_kernel flash_bwd_kernel_sm90 flash_bwd_postprocess_kernel in
open flash_fwd_combine_kernel flash_fwd_kernel_sm90 in
def Flash3BuffersExpected : Prop :=
  (∀ B H D Dv Lq R NM : ℕ,
    BuffersNamed (FlashAttnBwdPreprocess_spec (𝕜 := ℝ) B H D Dv Lq R NM)) ∧
  (∀ (B Hk G D Dv NM NN : ℕ) (seqlen_q seqlen_k : Fin B → ℕ),
    BuffersNamed (FlashAttnBwdSm90_spec (𝕜 := ℝ) B Hk G D Dv NM NN seqlen_q seqlen_k)) ∧
  (∀ (B H L D : ℕ) (seqlen_q : Fin B → ℕ),
    BuffersNamed (FlashAttnBwdPostprocessConvertdQ_spec (𝕜 := ℝ) B H L D seqlen_q)) ∧
  (∀ (B H Dv : ℕ) (seqlen_q numSplits : Fin B → ℕ),
    BuffersNamed (FlashAttnFwdCombine_spec (𝕜 := ℝ) B H Dv seqlen_q numSplits)) ∧
  ∀ (B Hk G D Dv Ro R2 : ℕ) (seqlen_q seqlen_k seqlen_knew numSplits : Fin B → ℕ),
    BuffersNamed (FlashAttnFwdSm90_spec (𝕜 := ℝ) B Hk G D Dv Ro R2 seqlen_q seqlen_k seqlen_knew
      numSplits)

/-! ### DeepGEMM -/

open CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls in
open CUDA.deepgemm.src.deep_gemm.include.deep_gemm.common.types in
def GemmBuffersExpected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] (t : GemmType)
    (M N K G : ℕ) (Ks : Fin G → ℕ) (GA GB KA : ℕ) (accumulate : Bool),
    BuffersNamed (sm90_bf16_gemm.sm90_bf16_gemm_impl_spec (𝕜 := 𝕜) t M N K G Ks accumulate) ∧
    BuffersNamed (sm90_fp8_gemm_1d1d.sm90_fp8_gemm_1d1d_impl_spec (𝕜 := 𝕜) t M N K G Ks) ∧
    BuffersNamed (sm90_fp8_gemm_1d2d.sm90_fp8_gemm_1d2d_impl_spec (𝕜 := 𝕜) t M N K G) ∧
    BuffersNamed (sm100_bf16_gemm.sm100_bf16_gemm_impl_spec (𝕜 := 𝕜) t M N K G Ks accumulate) ∧
    BuffersNamed (sm100_bf16_gemm.sm100_bf16_gemm_mgrouped_psum_spec (𝕜 := 𝕜) M N K G) ∧
    BuffersNamed (sm100_bf16_gemm.sm100_bf16_gemm_kgrouped_psum_spec (𝕜 := 𝕜) M N K G accumulate) ∧
    BuffersNamed (sm100_fp8_fp4_gemm_1d1d.sm100_fp8_fp4_gemm_1d1d_impl_spec (𝕜 := 𝕜) t M N K G Ks GA
      GB KA accumulate)

open CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls in
open sm90_fp8_mqa_logits sm90_fp8_paged_mqa_logits sm100_mqa_logits in
open sm90_tf32_hc_prenorm_gemm sm100_tf32_hc_prenorm_gemm in
def LogitsBuffersExpected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜],
    (∀ Sq H D Skv L : ℕ, BuffersNamed (sm90_fp8_mqa_logits_spec (𝕜 := 𝕜) Sq H D Skv L)) ∧
    (∀ B Nn H D NP BS MB L S SPLIT : ℕ,
      BuffersNamed (sm90_fp8_paged_mqa_logits_spec (𝕜 := 𝕜) B Nn H D NP BS MB L S SPLIT)) ∧
    (∀ Sq H D Skv L S NQB R SPLIT BQ : ℕ,
      BuffersNamed (sm100_mqa_logits_spec (𝕜 := 𝕜) Sq H D Skv L S NQB R SPLIT BQ)) ∧
    (∀ Sq H D NP BS MB L S SPLIT : ℕ,
      BuffersNamed (sm100_paged_mqa_logits_spec (𝕜 := 𝕜) Sq H D NP BS MB L S SPLIT)) ∧
    ∀ M N K S : ℕ,
      BuffersNamed (sm90_tf32_hc_prenorm_gemm_impl_spec (𝕜 := 𝕜) M N K S) ∧
      BuffersNamed (sm100_tf32_hc_prenorm_gemm_impl_spec (𝕜 := 𝕜) M N K S)

end AMDGPU.Shared
