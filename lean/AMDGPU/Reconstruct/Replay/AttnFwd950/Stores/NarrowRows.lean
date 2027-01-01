import AMDGPU.Reconstruct.Replay.AttnFwd950.Stores.Forms

/-! The check fails if columns are taken for 32 words. -/

namespace AMDGPU.Footprint.AttnFwd950

open Separation

set_option maxRecDepth 1000000

theorem narrow_rows_rejected :
    checkWith ((tensors true).map fun tensor => { tensor with dims := tensor.dims.map fun dim =>
      if dim.count = 64 then { dim with count := 32 } else dim }) place = false := by kernel_rfl

end AMDGPU.Footprint.AttnFwd950
