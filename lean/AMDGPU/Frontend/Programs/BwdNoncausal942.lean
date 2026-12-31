import AMDGPU.Frontend.Captures
import AMDGPU.Frontend.Program

/-! The captured gfx942 `bwd_kernel_fused_noncausal`, loaded and checked once for all certificates about it. -/

namespace AMDGPU.Frontend.Captures

set_option maxRecDepth 100000

def bwdNoncausal942Program : Loaded := loaded_program% "../Captures/365b305c.hsaco"

theorem bwdNoncausal942_loaded : bwdNoncausal942.load = .ok bwdNoncausal942Program :=
  Result.eq_of_isValue (by decide +kernel)

end AMDGPU.Frontend.Captures
