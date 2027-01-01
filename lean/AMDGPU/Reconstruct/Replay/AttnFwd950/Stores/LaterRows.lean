import AMDGPU.Reconstruct.Replay.AttnFwd950.Stores.Forms

/-! The check fails if the rows of lanes 32 to 63 are taken for those of a later block. -/

namespace AMDGPU.Footprint.AttnFwd950

open Separation

set_option maxRecDepth 1000000

theorem later_rows_rejected :
    checkWith (tensors true) (fun i n lane => if n = 0 then place i n lane else
      (1, [8 * ((n - 1) / 4) + (n - 1) % 4, 32 * i + lane, 0, 0])) = false := by kernel_rfl

end AMDGPU.Footprint.AttnFwd950
