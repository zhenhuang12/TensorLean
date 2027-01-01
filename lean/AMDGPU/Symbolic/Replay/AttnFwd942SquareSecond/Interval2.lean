import AMDGPU.Symbolic.Replay.AttnFwd942SquareSecond.Run

/-! What interval 4 stores in LDS. -/

namespace AMDGPU.Symbolic.Replay.AttnFwd942Square.Second

set_option maxRecDepth 1000000

set_option maxHeartbeats 1000000 in
theorem interval2 :
    ((tables.storing.drop (1 * 2)).take 1).all (tables.checkInterval graph result.2) = true := by kernel_rfl

end AMDGPU.Symbolic.Replay.AttnFwd942Square.Second
