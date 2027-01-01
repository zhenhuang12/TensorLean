import AMDGPU.Reconstruct.Replay.AttnFwd950.Stores.First0
import AMDGPU.Reconstruct.Replay.AttnFwd950.Stores.First1
import AMDGPU.Reconstruct.Replay.AttnFwd950.Stores.First2
import AMDGPU.Reconstruct.Replay.AttnFwd950.Stores.First3

/-! The stores of the workgroups that take the first branch. -/

namespace AMDGPU.Footprint.AttnFwd950

open Separation

set_option maxRecDepth 1000000

theorem checked_first : Checked true :=
  check_of_waves _ _ _ _ _ _ _ (fun i => match i with
    | 0 => first_wave0
    | 1 => first_wave1
    | 2 => first_wave2
    | 3 => first_wave3) (by kernel_rfl)

end AMDGPU.Footprint.AttnFwd950
