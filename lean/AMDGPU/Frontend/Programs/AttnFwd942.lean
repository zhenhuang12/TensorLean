import AMDGPU.Frontend.Captures
import AMDGPU.Frontend.Stages

/-! The captured gfx942 `attn_fwd`, loaded and checked once, stage by stage,
for all certificates about it. -/

namespace AMDGPU.Frontend.Captures

set_option maxRecDepth 100000
set_option Elab.async false

def attnFwd942Program : Loaded := loaded_program% "../Captures/6a31b9f9.hsaco"

theorem attnFwd942_loaded : attnFwd942.load = .ok attnFwd942Program :=
  load_of_stages (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end AMDGPU.Frontend.Captures
