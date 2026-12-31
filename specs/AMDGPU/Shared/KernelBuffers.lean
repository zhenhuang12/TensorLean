import AMDGPU.Shared.KernelBuffersSpec

noncomputable section

namespace AMDGPU.Shared

open Spec

open CUDA.flash_attention_2.src.csrc.flash_attn.src.flash_fwd_launch_template in
theorem split_forward_buffers (B Hk G D : ℕ) (seqlen_q : Fin B → ℕ) (Ln Cap Ro R2 Nsplit : ℕ)
    (appends : Bool) : BuffersNamed (flash_fwd_splitkv_kernel_spec (𝕜 := ℝ) B Hk G D seqlen_q Ln Cap Ro
      R2 Nsplit appends) := by
  have named : ∃ layout, (flash_fwd_splitkv_kernel_spec (𝕜 := ℝ) B Hk G D seqlen_q Ln Cap Ro R2 Nsplit
      appends).Layout = some layout ∧ Every BufferNamed layout.inputs ∧
        Every BufferNamed layout.outputs := by
    cases several : decide (1 < Nsplit) <;> cases appends <;>
      refine ⟨_, by unfold flash_fwd_splitkv_kernel_spec; rw [several], ?_, ?_⟩ <;> buffers_named
  obtain ⟨layout, is, named⟩ := named
  intro other found
  obtain rfl := Option.some.inj (is.symm.trans found)
  exact named

theorem flash2_buffers_expected : Flash2BuffersExpected := by
  refine ⟨fun _ _ _ _ clear => ?_, fun _ _ _ _ _ _ _ _ => ?_, fun _ _ _ _ _ => ?_,
    fun _ _ _ _ _ _ => ?_, split_forward_buffers, fun _ _ _ _ _ => ?_⟩
  · cases clear <;> kernel_buffers
  all_goals kernel_buffers

theorem flash3_buffers_expected : Flash3BuffersExpected := by
  refine ⟨fun _ _ _ _ _ _ _ => ?_, fun _ _ _ _ _ _ _ _ _ => ?_, fun _ _ _ _ _ => ?_,
    fun _ _ _ _ _ => ?_, fun _ _ _ _ _ _ _ _ _ _ _ => ?_⟩ <;> kernel_buffers

section Gemm

open CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls
open CUDA.deepgemm.src.deep_gemm.include.deep_gemm.common.types

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] (t : GemmType) (M N K G : ℕ) (Ks : Fin G → ℕ) (GA GB KA : ℕ)
  (accumulate : Bool)

theorem sm90_bf16_buffers :
    BuffersNamed (sm90_bf16_gemm.sm90_bf16_gemm_impl_spec (𝕜 := 𝕜) t M N K G Ks accumulate) := by
  cases accumulate <;> cases t <;> kernel_buffers

theorem sm90_fp8_1d1d_buffers :
    BuffersNamed (sm90_fp8_gemm_1d1d.sm90_fp8_gemm_1d1d_impl_spec (𝕜 := 𝕜) t M N K G Ks) := by
  cases t <;> kernel_buffers

theorem sm90_fp8_1d2d_buffers :
    BuffersNamed (sm90_fp8_gemm_1d2d.sm90_fp8_gemm_1d2d_impl_spec (𝕜 := 𝕜) t M N K G) := by
  cases t <;> kernel_buffers

theorem sm100_bf16_buffers :
    BuffersNamed (sm100_bf16_gemm.sm100_bf16_gemm_impl_spec (𝕜 := 𝕜) t M N K G Ks accumulate) := by
  cases accumulate <;> cases t <;> kernel_buffers

theorem sm100_fp8_buffers :
    BuffersNamed (sm100_fp8_fp4_gemm_1d1d.sm100_fp8_fp4_gemm_1d1d_impl_spec (𝕜 := 𝕜) t M N K G Ks GA GB
      KA accumulate) := by
  cases accumulate <;> cases t <;> kernel_buffers

end Gemm

theorem gemm_buffers_expected : GemmBuffersExpected := by
  intro 𝕜 _ _ _ _ t M N K G Ks GA GB KA accumulate
  refine ⟨sm90_bf16_buffers t M N K G Ks accumulate, sm90_fp8_1d1d_buffers t M N K G Ks,
    sm90_fp8_1d2d_buffers t M N K G, sm100_bf16_buffers t M N K G Ks accumulate, ?_, ?_,
    sm100_fp8_buffers t M N K G Ks GA GB KA accumulate⟩
  · kernel_buffers
  · cases accumulate <;> kernel_buffers

theorem logits_buffers_expected : LogitsBuffersExpected := by
  intro 𝕜 _ _
  refine ⟨fun _ _ _ _ _ => ?_, fun _ _ _ _ _ _ _ _ _ _ => ?_, fun _ _ _ _ _ _ _ _ _ _ => ?_,
    fun _ _ _ _ _ _ _ _ _ => ?_, fun _ _ _ _ => ⟨?_, ?_⟩⟩ <;> kernel_buffers

end AMDGPU.Shared
