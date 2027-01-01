import AMDGPU.Shared.KernelFlash2FwdSpec

/-!
The inputs of the FlashAttention-2 forward on which the official AMD kernels store the log-sum-exp of the PTX
specification, and the other ones. The PTX kernel stores `+∞` for a query that sees no key. The AMD kernels
store `0` or `-∞` there (`docs/amdgpu/differences/forward-lse.md`).
-/

namespace AMDGPU.AITER.AttnFwd.Split

open AMDGPU.Shared.Flash2 CUDA.flash_attention_2.src.csrc.flash_attn.src
open flash_fwd_launch_template

variable {B Hk G D : ℕ} {seqlen_q seqlen_k : Fin B → ℕ}

/-- Every query sees a key. -/
def Served (input : flash.BatchAttn ℝ B Hk G D seqlen_q seqlen_k) : Prop :=
  ∀ (b : Fin B) (i : Fin (seqlen_q b)), ∃ j, Sees (input.problem b) i j

/-- Some query sees no key. -/
def Exceeded (input : flash.BatchAttn ℝ B Hk G D seqlen_q seqlen_k) : Prop :=
  ∃ (b : Fin B) (i : Fin (seqlen_q b)), ∀ j, ¬Sees (input.problem b) i j

/-- Every query sees a key in the one split of a launch with `Split = false`: no log-sum-exp is `+∞`. -/
def SplitKvServed {Ln Cap Ro R2 : ℕ} (appends : Bool) (state : KVCache ℝ B Hk D Cap)
    (input : flash_fwd_splitkv_kernel_In ℝ B Hk G D Ln Cap Ro R2 seqlen_q) : Prop :=
  ∀ b h i, ((flash_fwd_splitkv_kernel_spec (𝕜 := ℝ) B Hk G D seqlen_q Ln Cap Ro R2 1 appends).f_math
    state input).softmax_lse b h i ≠ ⊤

end AMDGPU.AITER.AttnFwd.Split
