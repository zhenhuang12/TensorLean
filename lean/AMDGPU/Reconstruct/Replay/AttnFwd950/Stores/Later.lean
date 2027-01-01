import AMDGPU.Reconstruct.Replay.AttnFwd950.Stores.Later0
import AMDGPU.Reconstruct.Replay.AttnFwd950.Stores.Later1
import AMDGPU.Reconstruct.Replay.AttnFwd950.Stores.Later2
import AMDGPU.Reconstruct.Replay.AttnFwd950.Stores.Later3

/-! The stores of the workgroups that do not take the first branch. -/

namespace AMDGPU.Footprint.AttnFwd950

open Separation

set_option maxRecDepth 1000000

theorem checked_later : Checked false :=
  check_of_waves _ _ _ _ _ _ _ (fun i => match i with
    | 0 => later_wave0
    | 1 => later_wave1
    | 2 => later_wave2
    | 3 => later_wave3) (by kernel_rfl)

end AMDGPU.Footprint.AttnFwd950
