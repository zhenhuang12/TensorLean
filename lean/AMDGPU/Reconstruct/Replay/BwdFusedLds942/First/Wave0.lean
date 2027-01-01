import AMDGPU.Reconstruct.Replay.BwdFusedLds942.Logs.First

/-! Kernel checks of the first loop, wave 0. -/

namespace AMDGPU.Timeline.BwdFused942

theorem again₁View_0 : view again₁' 0 = some (again₁Uses 0) :=
  Stretch.view_of again₁Logs_eq (by kernel_rfl)

end AMDGPU.Timeline.BwdFused942
