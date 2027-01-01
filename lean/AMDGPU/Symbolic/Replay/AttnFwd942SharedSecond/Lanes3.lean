import AMDGPU.Symbolic.Replay.AttnFwd942SharedSecond.Run

/-! The two lanes of wave 3 that store one log-sum-exp store the same number. -/

namespace AMDGPU.Symbolic.Replay.AttnFwd942Shared.Second

set_option maxRecDepth 1000000

theorem lanes3 : LdsTables.swappedOk.waveOk tables graph 26 result.2 3 = true := by kernel_rfl

end AMDGPU.Symbolic.Replay.AttnFwd942Shared.Second
