import AMDGPU.Symbolic.Replay.AttnFwd942SquareSecond.Run

/-! The lanes of wave 3 that store one log-sum-exp store the same number, part 2. -/

namespace AMDGPU.Symbolic.Replay.AttnFwd942Square.Second

set_option maxRecDepth 1000000

theorem lanes3Part2 : tables.lanesOk graph 10 result.2 3 54 10 = true :=
  LdsTables.lanesOk_append (m := 5) (n := 5) (by kernel_rfl) (by kernel_rfl)

end AMDGPU.Symbolic.Replay.AttnFwd942Square.Second
