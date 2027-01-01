import AMDGPU.Frontend.AnchorsSpec

/-! All variables of the gfx942 `bwd_kernel_fused_noncausal`. -/

namespace AMDGPU.Frontend

set_option maxRecDepth 100000
set_option Elab.async false
set_option maxHeartbeats 8000000

theorem captured_aligned_anchors_expected : CapturedAlignedAnchorsExpected := by
  unfold CapturedAlignedAnchorsExpected; decide +kernel

end AMDGPU.Frontend
