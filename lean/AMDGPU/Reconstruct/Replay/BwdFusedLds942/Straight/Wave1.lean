import AMDGPU.Reconstruct.Replay.BwdFusedLds942.Logs.Between
import AMDGPU.Reconstruct.Replay.BwdFusedLds942.Logs.Enter
import AMDGPU.Reconstruct.Replay.BwdFusedLds942.Logs.First
import AMDGPU.Reconstruct.Replay.BwdFusedLds942.Logs.Second

/-! Kernel checks of wave 1 in the runs outside the loops, and of the registers that each run hands on. -/

namespace AMDGPU.Timeline.BwdFused942

theorem enterView_1 : view enter' 1 = some (enterUses 1) :=
  Stretch.view_of enterLogs_eq (by kernel_rfl)
theorem betweenView_1 : view between' 1 = some (betweenUses 1) :=
  Stretch.view_of betweenLogs_eq (by kernel_rfl)
theorem leaveView_1 : view leave' 1 = some [] := by kernel_rfl
theorem enterLeads_1 : leads' enter' again₁' 1 = true :=
  Stretch.reaches_of enterLogs_eq (by kernel_rfl)
theorem again₁Leads_1 : leads' again₁' again₁' 1 = true :=
  Stretch.reaches_of again₁Logs_eq (by kernel_rfl)
theorem exit₁Leads_1 : leads' exit₁' between' 1 = true :=
  Stretch.reaches_of exit₁Logs_eq (by kernel_rfl)
theorem betweenLeads_1 : leads' between' again₂' 1 = true :=
  Stretch.reaches_of betweenLogs_eq (by kernel_rfl)
theorem again₂Leads_1 : leads' again₂' again₂' 1 = true :=
  Stretch.reaches_of again₂Logs_eq (by kernel_rfl)
theorem exit₂Leads_1 : leads' exit₂' leave' 1 = true :=
  Stretch.reaches_of exit₂Logs_eq (by kernel_rfl)
theorem enterKeeps_1 : keeps' enter' common₀ all₁ 1 = true :=
  Stretch.keeps_of enterLogs_eq (by kernel_rfl)
theorem again₁Keeps_1 : keeps' again₁' all₁ all₁ 1 = true :=
  Stretch.keeps_of again₁Logs_eq (by kernel_rfl)
theorem exit₁Keeps_1 : keeps' exit₁' all₁ all₂ 1 = true :=
  Stretch.keeps_of exit₁Logs_eq (by kernel_rfl)
theorem betweenKeeps_1 : keeps' between' all₂ all₃ 1 = true :=
  Stretch.keeps_of betweenLogs_eq (by kernel_rfl)

end AMDGPU.Timeline.BwdFused942
