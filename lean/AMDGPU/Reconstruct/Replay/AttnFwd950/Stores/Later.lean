import AMDGPU.Reconstruct.Replay.AttnFwd950.Stores.Forms

/-! The stores of the workgroups that do not take the first branch. -/

namespace AMDGPU.Footprint.AttnFwd950

open Separation

set_option maxRecDepth 1000000

theorem checked_later : Checked false := by unfold Checked; kernel_rfl

end AMDGPU.Footprint.AttnFwd950
