import AMDGPU.Symbolic.LdsUseStart
import AMDGPU.Symbolic.Replay.Code.AttnFwd942Fp8
import AMDGPU.Symbolic.RunParts

/-! Part 0 of the run, 2000 instructions. -/

namespace AMDGPU.Symbolic.Replay.AttnFwd942Fp8.Second

set_option maxRecDepth 1000000

def decisions : List Bool := [false, true, true]

evaluate_def part0 := advance code 2000 decisions Contracts.LdsUse.start

theorem part0_ran : advance code 2000 decisions Contracts.LdsUse.start = .ok (part0.1, part0.2.1, part0.2.2) := by
  kernel_rfl

end AMDGPU.Symbolic.Replay.AttnFwd942Fp8.Second
