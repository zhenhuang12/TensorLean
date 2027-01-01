import AMDGPU.Symbolic.Replay.AttnFwd942SharedSecond.Run

/-! Accesses of LDS, part 0. -/

namespace AMDGPU.Symbolic.Replay.AttnFwd942Shared.Second

set_option maxRecDepth 1000000

set_option maxHeartbeats 1000000 in
theorem accesses0 :
    tables.accessesOk graph ((result.2.drop (600 * 0)).take 600) = true := by kernel_rfl

end AMDGPU.Symbolic.Replay.AttnFwd942Shared.Second
