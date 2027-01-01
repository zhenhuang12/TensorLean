import AMDGPU.Reconstruct.Replay.AttnFwd950.Stores.Forms

/-! The stores of the workgroups that take the first branch. -/

namespace AMDGPU.Footprint.AttnFwd950

open Separation

set_option maxRecDepth 1000000

theorem checked_first : Checked true := by unfold Checked; kernel_rfl

end AMDGPU.Footprint.AttnFwd950
