import AMDGPU.AITER.AttnFwdGoal
import AMDGPU.AITER.BwdNoncausal

/-!
Expected statements for the five declarations that each `Goal.lean` of FA2's
`flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel` exports, about the launches that one compiled
`bwd_kernel_fused_noncausal` serves.

| PTX declaration | statement |
| --- | --- |
| `DRF.shared_drf`, `DRF.drf_holds` | `SharedDataRaceFree` |
| `DLF.dlf_all_ctas` | `Terminates` |
| `Structural.not_read_events_land_issue3162` | `ReadsLand` |
| `Concrete.sgrid_frame_and_footprint` | `FrameAndFootprint` |
| `Numerics.write_fits` | `WriteErrorsFit` |

`DRF.drf_holds` of `sm90_1eb1a555e6` and `sm90_4c8bf76e69` excludes every race, and `SharedDataRaceFree` is weaker.
`ReadsLand` is the opposite of its PTX declaration, which claims a launch that reads outside the log-sum-exp.
-/

noncomputable section

namespace AMDGPU.AITER.BwdNoncausal.Goal

open AMDGPU.Lowering

/-- The offsets and sizes of the arguments in the metadata note. -/
def argumentPlaces : List (ℕ × ℕ) := arguments.map fun argument => (argument.offset, argument.size)

section

variable (target : Target) (words descriptor : List ℕ) (kernargs : List (ℕ × ℕ)) (num_warps shared : ℕ)

/-- Waves conflict only by storing equal bytes to one LDS address with one width. -/
def SharedDataRaceFree : Prop :=
  AttentionGoal.EveryLaunch (memSpec ℝ) arguments target words descriptor kernargs num_warps shared
    (AttentionGoal.DataRaceFree (memSpec ℝ) AttentionGoal.OnlyEqualStores)

def Terminates : Prop :=
  AttentionGoal.EveryLaunch (memSpec ℝ) arguments target words descriptor kernargs num_warps shared
    (AttentionGoal.Terminates (memSpec ℝ))

def ReadsLand : Prop :=
  AttentionGoal.EveryLaunch (memSpec ℝ) arguments target words descriptor kernargs num_warps shared
    (AttentionGoal.ReadsLand (memSpec ℝ))

def FrameAndFootprint : Prop :=
  AttentionGoal.EveryLaunch (memSpec ℝ) arguments target words descriptor kernargs num_warps shared
    (AttentionGoal.FrameAndFootprint (memSpec ℝ))

/-- The gradients are within the tolerances of `spec`, for inputs whose probabilities are in range
(`Inputs.ProbabilityInRange`). -/
def WriteErrorsFit : Prop :=
  AttnFwd.Goal.DeviceFacts target →
    AttentionGoal.EveryLaunch (toleranceMemSpec ℝ) arguments target words descriptor kernargs num_warps shared
      (AttentionGoal.ResultsFit (toleranceMemSpec ℝ))

end

end AMDGPU.AITER.BwdNoncausal.Goal

end
