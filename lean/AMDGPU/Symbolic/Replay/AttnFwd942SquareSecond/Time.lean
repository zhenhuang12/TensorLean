import AMDGPU.Symbolic.Replay.AttnFwd942SquareSecond.Run

/-! When the values of the run are known. -/

namespace AMDGPU.Symbolic.Replay.AttnFwd942Square.Second

set_option maxRecDepth 1000000

theorem finished : result.1.finished = true := by kernel_rfl

theorem wf : graph.Wf := Graph.check_sound (by kernel_rfl)

evaluate_def bounds := (.ok (Contracts.LdsUse.bounds result.2 12) : Except Unit (List Nat))

theorem time : timely graph bounds result.2 = true := by kernel_rfl

end AMDGPU.Symbolic.Replay.AttnFwd942Square.Second
