import AMDGPU.Reconstruct.Replay.AttnFwd950.Stores.Forms

/-! The stores of wave 1 in the workgroups that take the first branch. -/

namespace AMDGPU.Footprint.AttnFwd950

open Separation

set_option maxRecDepth 1000000

theorem first_wave1 : WavePlaced true 1 := by unfold WavePlaced; kernel_rfl

end AMDGPU.Footprint.AttnFwd950
