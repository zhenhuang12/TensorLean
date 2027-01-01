import AMDGPU.Reconstruct.Replay.BwdFusedLds942.Logs.Between
import AMDGPU.Reconstruct.Replay.BwdFusedLds942.Logs.Enter
import AMDGPU.Reconstruct.Replay.BwdFusedLds942.Logs.First
import AMDGPU.Reconstruct.Replay.BwdFusedLds942.Logs.Second

/-! Kernel checks of wave 0 in the runs outside the loops, and of the registers that each run hands on. -/

namespace AMDGPU.Timeline.BwdFused942

theorem enterView_0 : view enter' 0 = some (enterUses 0) :=
  Stretch.view_of enterLogs_eq (by kernel_rfl)
theorem betweenView_0 : view between' 0 = some (betweenUses 0) :=
  Stretch.view_of betweenLogs_eq (by kernel_rfl)
theorem leaveView_0 : view leave' 0 = some [] := by kernel_rfl
theorem enterLeads_0 : leads' enter' again₁' 0 = true :=
  Stretch.reaches_of enterLogs_eq (by kernel_rfl)
theorem again₁Leads_0 : leads' again₁' again₁' 0 = true :=
  Stretch.reaches_of again₁Logs_eq (by kernel_rfl)
theorem exit₁Leads_0 : leads' exit₁' between' 0 = true :=
  Stretch.reaches_of exit₁Logs_eq (by kernel_rfl)
theorem betweenLeads_0 : leads' between' again₂' 0 = true :=
  Stretch.reaches_of betweenLogs_eq (by kernel_rfl)
theorem again₂Leads_0 : leads' again₂' again₂' 0 = true :=
  Stretch.reaches_of again₂Logs_eq (by kernel_rfl)
theorem exit₂Leads_0 : leads' exit₂' leave' 0 = true :=
  Stretch.reaches_of exit₂Logs_eq (by kernel_rfl)
theorem enterKeeps_0 : keeps' enter' common₀ all₁ 0 = true :=
  Stretch.keeps_of enterLogs_eq (by kernel_rfl)
theorem again₁Keeps_0 : keeps' again₁' all₁ all₁ 0 = true :=
  Stretch.keeps_of again₁Logs_eq (by kernel_rfl)
theorem exit₁Keeps_0 : keeps' exit₁' all₁ all₂ 0 = true :=
  Stretch.keeps_of exit₁Logs_eq (by kernel_rfl)
theorem betweenKeeps_0 : keeps' between' all₂ all₃ 0 = true :=
  Stretch.keeps_of betweenLogs_eq (by kernel_rfl)

end AMDGPU.Timeline.BwdFused942
