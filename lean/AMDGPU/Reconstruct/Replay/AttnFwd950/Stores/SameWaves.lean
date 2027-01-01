import AMDGPU.Reconstruct.Replay.AttnFwd950.Stores.Forms

/-! The check fails if the last two waves have the numbers of the first two. -/

namespace AMDGPU.Footprint.AttnFwd950

open Separation

set_option maxRecDepth 1000000

theorem same_waves_rejected :
    checkWith (tensors true) (fun i => place (Fin.ofNat 4 (i.val % 2))) = false := by kernel_rfl

end AMDGPU.Footprint.AttnFwd950
