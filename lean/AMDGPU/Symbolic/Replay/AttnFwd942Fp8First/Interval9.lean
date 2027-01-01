import AMDGPU.Symbolic.Replay.AttnFwd942Fp8First.Run

/-! What interval 18 stores in LDS. -/

namespace AMDGPU.Symbolic.Replay.AttnFwd942Fp8.First

set_option maxRecDepth 1000000

set_option maxHeartbeats 1000000 in
theorem interval9 :
    ((tables.storing.drop (1 * 9)).take 1).all (tables.checkInterval graph result.2) = true := by kernel_rfl

end AMDGPU.Symbolic.Replay.AttnFwd942Fp8.First
