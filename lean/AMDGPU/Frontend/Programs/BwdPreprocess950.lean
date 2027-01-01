import AMDGPU.Frontend.Captures
import AMDGPU.Frontend.Stages

/-! The captured gfx950 `_bwd_preprocess`, loaded and checked once, stage by stage,
for all certificates about it. -/

namespace AMDGPU.Frontend.Captures

set_option maxRecDepth 100000
set_option Elab.async false

def bwdPreprocess950Program : Loaded := loaded_program% "../Captures/9367e91f.hsaco"

theorem bwdPreprocess950_loaded : bwdPreprocess950.load = .ok bwdPreprocess950Program :=
  load_of_stages (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end AMDGPU.Frontend.Captures
