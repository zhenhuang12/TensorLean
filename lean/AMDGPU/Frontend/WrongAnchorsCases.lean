import AMDGPU.Frontend.AnchorsSpec
import AMDGPU.Frontend.Stages

/-! Locations of other code are rejected. -/

namespace AMDGPU.Frontend

set_option maxRecDepth 100000
set_option Elab.async false
set_option maxHeartbeats 8000000

theorem other_code_rejected : OtherCodeRejected := by
  unfold OtherCodeRejected; decide_parts

end AMDGPU.Frontend
