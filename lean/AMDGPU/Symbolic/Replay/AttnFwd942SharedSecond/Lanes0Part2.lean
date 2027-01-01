import AMDGPU.Symbolic.Replay.AttnFwd942SharedSecond.Run

/-! The lanes of wave 0 that store one log-sum-exp store the same number, part 2. -/

namespace AMDGPU.Symbolic.Replay.AttnFwd942Shared.Second

set_option maxRecDepth 1000000

theorem lanes0Part2 : tables.lanesOk graph 26 result.2 0 54 10 = true :=
  LdsTables.lanesOk_append (m := 5) (n := 5) (by kernel_rfl) (by kernel_rfl)

end AMDGPU.Symbolic.Replay.AttnFwd942Shared.Second
