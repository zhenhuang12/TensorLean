import AMDGPU.Reconstruct.Replay.AttnFwd950.Stores.Forms

/-! The stores of wave 3 in the workgroups that do not take the first branch. -/

namespace AMDGPU.Footprint.AttnFwd950

open Separation

set_option maxRecDepth 1000000

theorem later_wave3 : WavePlaced false 3 := by unfold WavePlaced; kernel_rfl

end AMDGPU.Footprint.AttnFwd950
