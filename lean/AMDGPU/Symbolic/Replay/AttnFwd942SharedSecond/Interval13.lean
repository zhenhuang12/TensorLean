import AMDGPU.Symbolic.Replay.AttnFwd942SharedSecond.Lanes0
import AMDGPU.Symbolic.Replay.AttnFwd942SharedSecond.Lanes1
import AMDGPU.Symbolic.Replay.AttnFwd942SharedSecond.Lanes2
import AMDGPU.Symbolic.Replay.AttnFwd942SharedSecond.Lanes3

/-! What interval 26 stores in LDS, in which two lanes store the same word. -/

namespace AMDGPU.Symbolic.Replay.AttnFwd942Shared.Second

set_option maxRecDepth 1000000

theorem interval13 :
    ((tables.storing.drop (1 * 13)).take 1).all (tables.checkInterval graph result.2) = true :=
  all_of_one (x := 26) (by kernel_rfl)
    (LdsTables.checkInterval_of_waves (by kernel_rfl) (by kernel_rfl) fun wave small => by
      have small : wave < 4 := small
      match wave, small with
      | 0, _ => exact lanes0
      | 1, _ => exact lanes1
      | 2, _ => exact lanes2
      | 3, _ => exact lanes3)

end AMDGPU.Symbolic.Replay.AttnFwd942Shared.Second
