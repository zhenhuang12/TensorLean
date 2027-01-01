import AMDGPU.Reconstruct.Replay.AttnFwd950.Stores.Forms

/-! The stores of wave 2 in the workgroups that take the first branch. -/

namespace AMDGPU.Footprint.AttnFwd950

open Separation

set_option maxRecDepth 1000000

theorem first_wave2 : WavePlaced true 2 := by unfold WavePlaced; kernel_rfl

end AMDGPU.Footprint.AttnFwd950
