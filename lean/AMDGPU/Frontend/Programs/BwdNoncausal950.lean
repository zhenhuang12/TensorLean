import AMDGPU.Frontend.Captures
import AMDGPU.Frontend.Stages

/-! The captured gfx950 `bwd_kernel_fused_noncausal`, loaded and checked once, stage by stage,
for all certificates about it. -/

namespace AMDGPU.Frontend.Captures

set_option maxRecDepth 100000
set_option Elab.async false

def bwdNoncausal950Program : Loaded := loaded_program% "../Captures/811b8721.hsaco"

theorem bwdNoncausal950_loaded : bwdNoncausal950.load = .ok bwdNoncausal950Program :=
  load_of_stages (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end AMDGPU.Frontend.Captures
