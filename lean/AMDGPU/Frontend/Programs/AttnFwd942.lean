import AMDGPU.Frontend.Captures
import AMDGPU.Frontend.Program

/-! The captured gfx942 `attn_fwd`, loaded and checked once for all certificates about it. -/

namespace AMDGPU.Frontend.Captures

set_option maxRecDepth 100000

def attnFwd942Program : Loaded := loaded_program% "../Captures/6a31b9f9.hsaco"

theorem attnFwd942_loaded : attnFwd942.load = .ok attnFwd942Program :=
  Result.eq_of_isValue (by decide +kernel)

end AMDGPU.Frontend.Captures
