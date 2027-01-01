import AMDGPU.Symbolic.Replay.AttnFwd942DenseFirst.Run

/-! The two lanes of wave 1 that store one log-sum-exp store the same number. -/

namespace AMDGPU.Symbolic.Replay.AttnFwd942Dense.First

set_option maxRecDepth 1000000

theorem lanes1 : LdsTables.swappedOk.waveOk tables graph 26 result.2 1 = true := by kernel_rfl

end AMDGPU.Symbolic.Replay.AttnFwd942Dense.First
