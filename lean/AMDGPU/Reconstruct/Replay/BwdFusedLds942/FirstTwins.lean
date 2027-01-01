import AMDGPU.Reconstruct.Replay.BwdFusedLds942.Data

/-! Kernel checks of the first loop for the waves that share their tiles with another. -/

namespace AMDGPU.Timeline.BwdFused942

theorem again₁View_2 : view again₁' 2 = some (again₁Uses 2) := by kernel_rfl
theorem again₁View_3 : view again₁' 3 = some (again₁Uses 3) := by kernel_rfl

end AMDGPU.Timeline.BwdFused942
