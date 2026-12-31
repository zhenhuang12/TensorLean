import AMDGPU.Frontend.Captures
import AMDGPU.Frontend.Program

/-! The captured gfx950 `bwd_kernel_fused_noncausal`, loaded and checked once for all certificates about it. -/

namespace AMDGPU.Frontend.Captures

set_option maxRecDepth 100000

def bwdNoncausal950Program : Loaded := loaded_program% "../Captures/811b8721.hsaco"

theorem bwdNoncausal950_loaded : bwdNoncausal950.load = .ok bwdNoncausal950Program :=
  Result.eq_of_isValue (by decide +kernel)

end AMDGPU.Frontend.Captures
