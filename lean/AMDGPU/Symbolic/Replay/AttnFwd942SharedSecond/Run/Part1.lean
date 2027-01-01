import AMDGPU.Symbolic.Replay.AttnFwd942SharedSecond.Run.Part0

/-! Part 1 of the run, 1700 instructions. -/

namespace AMDGPU.Symbolic.Replay.AttnFwd942Shared.Second

set_option maxRecDepth 1000000

evaluate_def part1 := advance code 1700 part0.2.1 part0.1

theorem part1_ran : advance code 1700 part0.2.1 part0.1 = .ok (part1.1, part1.2.1, part1.2.2) := by
  kernel_rfl

end AMDGPU.Symbolic.Replay.AttnFwd942Shared.Second
