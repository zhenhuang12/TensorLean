import AMDGPU.Frontend.Captures
import AMDGPU.Frontend.Program

/-! The captured gfx950 `_bwd_preprocess`, loaded and checked once for all certificates about it. -/

namespace AMDGPU.Frontend.Captures

set_option maxRecDepth 100000

def bwdPreprocess950Program : Loaded := loaded_program% "../Captures/9367e91f.hsaco"

theorem bwdPreprocess950_loaded : bwdPreprocess950.load = .ok bwdPreprocess950Program :=
  Result.eq_of_isValue (by decide +kernel)

end AMDGPU.Frontend.Captures
