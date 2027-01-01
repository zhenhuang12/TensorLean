import AMDGPU.Reconstruct.Replay.AttnFwd950.Stores.Forms

/-! The check fails if blocks have 64 rows. -/

namespace AMDGPU.Footprint.AttnFwd950

open Separation

set_option maxRecDepth 1000000

theorem short_blocks_rejected :
    checkWith ((tensors true).map fun tensor => { tensor with dims := tensor.dims.map fun dim =>
      if dim.count = 128 then { dim with count := 64 } else dim }) place = false := by kernel_rfl

end AMDGPU.Footprint.AttnFwd950
