import AMDGPU.Shared.KernelGemmBatched

/-!
Layouts with a wrong view that the contracts must refuse although one dimension of the launch is `0`. A
contract that quantifies the indices of two tensors together says nothing of either one in such a launch.
-/

noncomputable section

namespace AMDGPU.Shared.Rejects

open Spec Gemm

namespace Batched

open CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm90_bmk_bnk_mn

/-- No row of `a`, and a `b` of 64 rows and 64 columns. -/
abbrev Input := sm90_bmn_bnk_mn_gemm_impl_In ℚ 1 0 64 64

def original : Spec.Layout (Tensor ℚ [0, 64]) Input Unit :=
  (sm90_bmn_bnk_mn_gemm_impl_spec (𝕜 := ℚ) 1 0 64 64).Layout.get rfl

/-- The view of `a` in the place of that of `b`. -/
def withoutB : Spec.Layout (Tensor ℚ [0, 64]) Input Unit :=
  { original with inputs := original.inputs.set 1 (original.inputs[0]'(Nat.zero_lt_succ _)) }

/-- The contract asks for entries at `tensor_map_b`, and `withoutB` has none there. -/
theorem without_b : ¬ BatchedLayout (fun a b => (⟨a, b⟩ : Input)) withoutB := by
  intro holds
  let env : SourceEnv := ⟨fun name => if name = "tensor_map_b" then 1 else 0, fun _ _ => 0⟩
  obtain ⟨view, member, base, -⟩ :=
    (holds.2.2 env (fun _ _ => 0) (fun _ _ _ => 0) fun _ _ _ => 0).2.2 0 0 0
  have elsewhere : ∀ view ∈ withoutB.inputs, baseAt env view [0, 0, 0] ≠ some 1 := by
    intro view member
    change view ∈ [_, _, _, _, _, _, _, _, _, _] at member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact fun same => nomatch same
  exact elsewhere view member base

end Batched

end AMDGPU.Shared.Rejects
