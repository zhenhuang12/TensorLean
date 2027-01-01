import AMDGPU.Symbolic.LdsUseStart
import AMDGPU.Symbolic.Replay.Code.AttnFwd942Shared
import AMDGPU.Symbolic.RunParts

/-! Part 0 of the run, 1700 instructions. -/

namespace AMDGPU.Symbolic.Replay.AttnFwd942Shared.Second

set_option maxRecDepth 1000000

def decisions : List Bool := [false]

evaluate_def part0 := advance code 1700 decisions Contracts.LdsUse.start

theorem part0_ran : advance code 1700 decisions Contracts.LdsUse.start = .ok (part0.1, part0.2.1, part0.2.2) := by
  kernel_rfl

end AMDGPU.Symbolic.Replay.AttnFwd942Shared.Second
