import AMDGPU.Reconstruct.Replay.BwdFusedLds942.Logs.Second

/-! Kernel checks of the second loop. -/

namespace AMDGPU.Timeline.BwdFused942

theorem again₂View_0 : view again₂' 0 = some (again₂Uses 0) :=
  Stretch.view_of again₂Logs_eq (by kernel_rfl)
theorem again₂View_1 : view again₂' 1 = some (again₂Uses 1) :=
  Stretch.view_of again₂Logs_eq (by kernel_rfl)
theorem again₂View_2 : view again₂' 2 = some (again₂Uses 2) :=
  Stretch.view_of again₂Logs_eq (by kernel_rfl)
theorem again₂View_3 : view again₂' 3 = some (again₂Uses 3) :=
  Stretch.view_of again₂Logs_eq (by kernel_rfl)

end AMDGPU.Timeline.BwdFused942
