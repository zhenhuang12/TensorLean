import AMDGPU.Symbolic.Replay.AttnFwd942SharedSecond.Lanes0Part0
import AMDGPU.Symbolic.Replay.AttnFwd942SharedSecond.Lanes0Part1
import AMDGPU.Symbolic.Replay.AttnFwd942SharedSecond.Lanes0Part2
import AMDGPU.Symbolic.Replay.AttnFwd942SharedSecond.Lanes1Part0
import AMDGPU.Symbolic.Replay.AttnFwd942SharedSecond.Lanes1Part1
import AMDGPU.Symbolic.Replay.AttnFwd942SharedSecond.Lanes1Part2
import AMDGPU.Symbolic.Replay.AttnFwd942SharedSecond.Lanes2Part0
import AMDGPU.Symbolic.Replay.AttnFwd942SharedSecond.Lanes2Part1
import AMDGPU.Symbolic.Replay.AttnFwd942SharedSecond.Lanes2Part2
import AMDGPU.Symbolic.Replay.AttnFwd942SharedSecond.Lanes3Part0
import AMDGPU.Symbolic.Replay.AttnFwd942SharedSecond.Lanes3Part1
import AMDGPU.Symbolic.Replay.AttnFwd942SharedSecond.Lanes3Part2

/-! What interval 26 stores in LDS, in which two lanes store the same word. -/

namespace AMDGPU.Symbolic.Replay.AttnFwd942Shared.Second

set_option maxRecDepth 1000000

theorem interval13 :
    ((tables.storing.drop (1 * 13)).take 1).all (tables.checkInterval graph result.2) = true :=
  all_of_one (x := 26) (by kernel_rfl)
    (LdsTables.checkInterval_of_waves (by kernel_rfl) (by kernel_rfl) fun wave small => by
      have small : wave < 4 := small
      match wave, small with
      | 0, _ => exact LdsTables.waveOk_of_lanes lanes0Part0 lanes0Part1 lanes0Part2
      | 1, _ => exact LdsTables.waveOk_of_lanes lanes1Part0 lanes1Part1 lanes1Part2
      | 2, _ => exact LdsTables.waveOk_of_lanes lanes2Part0 lanes2Part1 lanes2Part2
      | 3, _ => exact LdsTables.waveOk_of_lanes lanes3Part0 lanes3Part1 lanes3Part2)

end AMDGPU.Symbolic.Replay.AttnFwd942Shared.Second
