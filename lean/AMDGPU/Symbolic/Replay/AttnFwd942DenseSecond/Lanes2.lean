import AMDGPU.Symbolic.Replay.AttnFwd942DenseSecond.Run

/-! The two lanes of wave 2 that store one log-sum-exp store the same number. -/

namespace AMDGPU.Symbolic.Replay.AttnFwd942Dense.Second

set_option maxRecDepth 1000000

theorem lanes2 : LdsTables.swappedOk.waveOk tables graph 26 result.2 2 = true := by kernel_rfl

end AMDGPU.Symbolic.Replay.AttnFwd942Dense.Second
