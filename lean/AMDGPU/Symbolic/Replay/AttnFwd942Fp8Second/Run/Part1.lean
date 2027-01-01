import AMDGPU.Symbolic.Replay.AttnFwd942Fp8Second.Run.Part0

/-! The last part of the run. -/

namespace AMDGPU.Symbolic.Replay.AttnFwd942Fp8.Second

set_option maxRecDepth 1000000

evaluate_def part1 := run code [] 58000 part0.2.1 part0.1

theorem part1_ran : run code [] 58000 part0.2.1 part0.1 = .ok (part1.1, part1.2) := by kernel_rfl

end AMDGPU.Symbolic.Replay.AttnFwd942Fp8.Second
