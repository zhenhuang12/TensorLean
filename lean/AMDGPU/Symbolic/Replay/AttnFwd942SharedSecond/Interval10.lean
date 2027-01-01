import AMDGPU.Symbolic.Replay.AttnFwd942SharedSecond.Run

/-! What interval 20 stores in LDS. -/

namespace AMDGPU.Symbolic.Replay.AttnFwd942Shared.Second

set_option maxRecDepth 1000000

set_option maxHeartbeats 1000000 in
theorem interval10 :
    ((tables.storing.drop (1 * 10)).take 1).all (tables.checkInterval graph result.2) = true := by kernel_rfl

end AMDGPU.Symbolic.Replay.AttnFwd942Shared.Second
