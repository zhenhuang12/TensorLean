import AMDGPU.Frontend.Captures
import AMDGPU.Frontend.Stages

/-! The captured gfx942 `bwd_kernel_fused_noncausal`, loaded and checked once, stage by stage,
for all certificates about it. -/

namespace AMDGPU.Frontend.Captures

set_option maxRecDepth 100000
set_option Elab.async false
set_option maxHeartbeats 1000000

def bwdNoncausal942Program : Loaded := loaded_program% "../Captures/365b305c.hsaco"

theorem bwdNoncausal942_loaded : bwdNoncausal942.load = .ok bwdNoncausal942Program :=
  load_of_stages (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end AMDGPU.Frontend.Captures
