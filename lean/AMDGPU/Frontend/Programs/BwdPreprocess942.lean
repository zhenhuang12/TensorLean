import AMDGPU.Frontend.Captures
import AMDGPU.Frontend.Program

/-! The captured gfx942 `_bwd_preprocess`, loaded and checked once for all certificates about it. -/

namespace AMDGPU.Frontend.Captures

set_option maxRecDepth 100000

def bwdPreprocess942Program : Loaded := loaded_program% "../Captures/bcc995a5.hsaco"

theorem bwdPreprocess942_loaded : bwdPreprocess942.load = .ok bwdPreprocess942Program :=
  Result.eq_of_isValue (by decide +kernel)

end AMDGPU.Frontend.Captures
