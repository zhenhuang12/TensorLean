import AMDGPU.Reconstruct.Replay.BwdFusedLds942.Data

/-! Kernel checks of the first loop. -/

namespace AMDGPU.Timeline.BwdFused942

theorem again₁View_0 : view again₁' 0 = some (again₁Uses 0) := by kernel_rfl
theorem again₁View_1 : view again₁' 1 = some (again₁Uses 1) := by kernel_rfl

end AMDGPU.Timeline.BwdFused942
