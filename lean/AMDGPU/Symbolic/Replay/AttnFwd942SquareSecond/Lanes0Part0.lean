import AMDGPU.Symbolic.Replay.AttnFwd942SquareSecond.Run

/-! The lanes of wave 0 that store one log-sum-exp store the same number, part 0. -/

namespace AMDGPU.Symbolic.Replay.AttnFwd942Square.Second

set_option maxRecDepth 1000000

theorem lanes0Part0 : tables.lanesOk graph 10 result.2 0 0 43 = true := by kernel_rfl

end AMDGPU.Symbolic.Replay.AttnFwd942Square.Second
