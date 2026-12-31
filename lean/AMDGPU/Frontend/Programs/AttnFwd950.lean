import AMDGPU.Frontend.Captures
import AMDGPU.Frontend.Program

/-! The captured gfx950 `attn_fwd`, loaded and checked once for all certificates about it. -/

namespace AMDGPU.Frontend.Captures

set_option maxRecDepth 100000

def attnFwd950Program : Loaded := loaded_program% "../Captures/89051081.hsaco"

theorem attnFwd950_loaded : attnFwd950.load = .ok attnFwd950Program :=
  Result.eq_of_isValue (by decide +kernel)

end AMDGPU.Frontend.Captures
