import AMDGPU.Frontend.Captures
import AMDGPU.Frontend.Stages

/-! The captured gfx942 `_bwd_preprocess`, loaded and checked once, stage by stage,
for all certificates about it. -/

namespace AMDGPU.Frontend.Captures

set_option maxRecDepth 100000
set_option Elab.async false

def bwdPreprocess942Program : Loaded := loaded_program% "../Captures/bcc995a5.hsaco"

theorem bwdPreprocess942_loaded : bwdPreprocess942.load = .ok bwdPreprocess942Program :=
  load_of_stages (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end AMDGPU.Frontend.Captures
