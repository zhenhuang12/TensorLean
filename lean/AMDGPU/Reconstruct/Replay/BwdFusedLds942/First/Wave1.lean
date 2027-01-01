import AMDGPU.Reconstruct.Replay.BwdFusedLds942.Logs.First

/-! Kernel checks of the first loop, wave 1. -/

namespace AMDGPU.Timeline.BwdFused942

theorem again₁View_1 : view again₁' 1 = some (again₁Uses 1) :=
  Stretch.view_of again₁Logs_eq (by kernel_rfl)

end AMDGPU.Timeline.BwdFused942
