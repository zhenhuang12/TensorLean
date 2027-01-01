import AMDGPU.Frontend.AnchorsSpec

/-! Parts that are not equal code are rejected. -/

namespace AMDGPU.Frontend

set_option maxRecDepth 100000
set_option Elab.async false
set_option maxHeartbeats 8000000

theorem wrong_parts_rejected : WrongPartsRejected := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

end AMDGPU.Frontend
