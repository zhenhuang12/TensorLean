import AMDGPU.Shared.KernelFlash2BwdSpec

/-!
The inputs of the FlashAttention-2 gradients for which the tolerance is claimed
(`docs/amdgpu/differences/probability-range.md`).
-/

namespace AMDGPU.Shared.Flash2

open CUDA.flash_attention_2.src.csrc.flash_attn.src.flash_bwd_launch_template

/-- Every attention probability, recovered from the score and the given log-sum-exp, is at most `1 + 2 ^ -10`. -/
def ProbabilityServed {B Hk G D Lk Nsplit : ℕ} {seqlen_q seqlen_k : Fin B → ℕ}
    (input : flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel_In ℝ B Hk G D Lk Nsplit seqlen_q seqlen_k) : Prop :=
  ∀ b h i j, probability input b h i j ≤ 1025 / 1024

end AMDGPU.Shared.Flash2
