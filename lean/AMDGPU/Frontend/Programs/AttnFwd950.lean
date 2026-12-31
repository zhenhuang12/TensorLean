import AMDGPU.Frontend.Captures
import AMDGPU.Frontend.Stages

/-! The captured gfx950 `attn_fwd`, loaded and checked once, stage by stage,
for all certificates about it. -/

namespace AMDGPU.Frontend.Captures

set_option maxRecDepth 100000
set_option Elab.async false

def attnFwd950Program : Loaded := loaded_program% "../Captures/89051081.hsaco"

theorem attnFwd950_loaded : attnFwd950.load = .ok attnFwd950Program :=
  load_of_stages (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end AMDGPU.Frontend.Captures
