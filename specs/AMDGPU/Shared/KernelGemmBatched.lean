import AMDGPU.Shared.KernelGemmBatchedSpec
import AMDGPU.Shared.KernelLayoutTactic

noncomputable section

namespace AMDGPU.Shared.Gemm

open Spec CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls
open sm90_bmk_bnk_mn sm100_bmk_bnk_mn

/-- The sum over the batches, one entry at a time. -/
theorem batched_entry {𝕜 : Type} [Field 𝕜] {S M N K : ℕ} (d : Tensor 𝕜 [M, N]) (a : Tensor 𝕜 [S, M, K])
    (b : Tensor 𝕜 [S, N, K]) (m : Fin M) (n : Fin N) :
    (d + ∑ s, a[s] @ (b[s])ᵀ : Tensor 𝕜 [M, N]) m n = batchedEntry d a b m n := by
  refine congrArg (d m n + ·) ?_
  rw [Finset.sum_apply, Finset.sum_apply]
  rfl

theorem batched_expected : BatchedExpected := fun _ _ _ _ _ _ _ d a b m n =>
  ⟨batched_entry d a b m n, batched_entry d a b m n⟩

theorem batched_pre_expected : BatchedPreExpected := by
  intro 𝕜 _ _ S M N K d a b
  constructor <;>
    simp only [sm90_bmn_bnk_mn_gemm_impl_spec, sm100_bmn_bnk_mn_gemm_impl_spec] <;> compare_ranges

/-- The launch of either kernel. -/
macro "batched_launch" : tactic =>
  `(tactic| (
    refine ⟨_, rfl, fun env state input => ?_⟩
    expand_launch
    simp only [List.map, List.sum_cons, List.sum_nil, add_zero]
    read_conditions
    compare_conditions))

theorem batched_launch_expected : BatchedLaunchExpected := by
  intro 𝕜 _ _ S M N K
  constructor <;> batched_launch

/-- The layout of either kernel. -/
macro "batched_layout" : tactic =>
  `(tactic| (
    refine ⟨_, rfl, ⟨rfl, rfl, fun env d a b => ⟨?_, fun s m k => ?_, fun s n k => ?_⟩⟩,
      fun env d after a b m n => ⟨?_, ?_⟩⟩
    · exact ⟨by passes_at 3, by passes_at 4, by passes_at 5, by passes_at 6⟩
    · reads_at 0; rfl
    · reads_at 1; rfl
    · reads_at 2 <;> rfl
    · writes_at 0 scaled by batched_entry |d| |a| |b| m n <;> rfl))

theorem batched_layout_expected : BatchedLayoutExpected := by
  intro 𝕜 _ _ S M N K
  constructor <;> batched_layout

theorem batched_buffers_expected : BatchedBuffersExpected := by
  intro 𝕜 _ _ S M N K
  constructor <;> kernel_buffers

end AMDGPU.Shared.Gemm
