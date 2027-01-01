import AMDGPU.Frontend.AnchorsSpec

/-! A variable at the words of a statement on both sides of the changed jumps. -/

namespace AMDGPU.Frontend

set_option maxRecDepth 100000
set_option Elab.async false
set_option maxHeartbeats 8000000

theorem placed_aligned_expected : PlacedAlignedExpected := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

end AMDGPU.Frontend
