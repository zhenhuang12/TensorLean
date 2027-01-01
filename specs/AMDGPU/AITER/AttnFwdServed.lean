import AMDGPU.Shared.KernelFlash2FwdSpec

/-!
The inputs of the FlashAttention-2 forward on which the official AMD kernels store the log-sum-exp of the PTX
specification, and the other ones. The PTX kernel stores `+∞` for a query that sees no key. The AMD kernels
store `0` or `-∞` there (`docs/amdgpu/differences/forward-lse.md`).

The difference is the log-sum-exp of these rows alone (`RowServed`). Every other claim of a certificate, which
are the absence of races, termination, the accesses, the frame, `O` and the log-sum-exp of the other rows, has to
hold on every launch.
-/

namespace AMDGPU.AITER.AttnFwd.Split

open AMDGPU.Shared.Flash2 CUDA.flash_attention_2.src.csrc.flash_attn.src
open flash_fwd_launch_template

variable {B Hk G D : ℕ} {seqlen_q seqlen_k : Fin B → ℕ}

/-- Query `i` of sequence `b` sees a key. -/
def RowServed (input : flash.BatchAttn ℝ B Hk G D seqlen_q seqlen_k) (b : Fin B) (i : Fin (seqlen_q b)) : Prop :=
  ∃ j, Sees (input.problem b) i j

/-- Every query sees a key. -/
def Served (input : flash.BatchAttn ℝ B Hk G D seqlen_q seqlen_k) : Prop :=
  ∀ (b : Fin B) (i : Fin (seqlen_q b)), ∃ j, Sees (input.problem b) i j

/-- Some query sees no key. -/
def Exceeded (input : flash.BatchAttn ℝ B Hk G D seqlen_q seqlen_k) : Prop :=
  ∃ (b : Fin B) (i : Fin (seqlen_q b)), ∀ j, ¬Sees (input.problem b) i j

end AMDGPU.AITER.AttnFwd.Split
