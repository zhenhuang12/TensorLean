import AMDGPU.Reconstruct.Replay.BwdFusedLds942.Logs.First

/-! Kernel checks of the first loop for the waves that share their tiles with another, wave 2. -/

namespace AMDGPU.Timeline.BwdFused942

theorem again₁View_2 : view again₁' 2 = some (again₁Uses 2) :=
  Stretch.view_of again₁Logs_eq (by kernel_rfl)

end AMDGPU.Timeline.BwdFused942
