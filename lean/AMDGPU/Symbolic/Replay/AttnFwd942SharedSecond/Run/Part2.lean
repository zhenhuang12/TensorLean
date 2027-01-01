import AMDGPU.Symbolic.Replay.AttnFwd942SharedSecond.Run.Part1

/-! The last part of the run. -/

namespace AMDGPU.Symbolic.Replay.AttnFwd942Shared.Second

set_option maxRecDepth 1000000

evaluate_def part2 := run code [] 56600 part1.2.1 part1.1

theorem part2_ran : run code [] 56600 part1.2.1 part1.1 = .ok (part2.1, part2.2) := by kernel_rfl

end AMDGPU.Symbolic.Replay.AttnFwd942Shared.Second
