import AMDGPU.Symbolic.Replay.AttnFwd942Fp8First.Run

/-! The two lanes of wave 0 that store one log-sum-exp store the same number. -/

namespace AMDGPU.Symbolic.Replay.AttnFwd942Fp8.First

set_option maxRecDepth 1000000

theorem lanes0 : LdsTables.swappedOk.waveOk tables graph 26 result.2 0 = true := by kernel_rfl

end AMDGPU.Symbolic.Replay.AttnFwd942Fp8.First
