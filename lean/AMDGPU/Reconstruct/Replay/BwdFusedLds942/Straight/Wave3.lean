import AMDGPU.Reconstruct.Replay.BwdFusedLds942.Logs.Between
import AMDGPU.Reconstruct.Replay.BwdFusedLds942.Logs.Enter
import AMDGPU.Reconstruct.Replay.BwdFusedLds942.Logs.First
import AMDGPU.Reconstruct.Replay.BwdFusedLds942.Logs.Second

/-! Kernel checks of wave 3 in the runs outside the loops, and of the registers that each run hands on. -/

namespace AMDGPU.Timeline.BwdFused942

theorem enterView_3 : view enter' 3 = some (enterUses 3) :=
  Stretch.view_of enterLogs_eq (by kernel_rfl)
theorem betweenView_3 : view between' 3 = some (betweenUses 3) :=
  Stretch.view_of betweenLogs_eq (by kernel_rfl)
theorem leaveView_3 : view leave' 3 = some [] := by kernel_rfl
theorem enterLeads_3 : leads' enter' again₁' 3 = true :=
  Stretch.reaches_of enterLogs_eq (by kernel_rfl)
theorem again₁Leads_3 : leads' again₁' again₁' 3 = true :=
  Stretch.reaches_of again₁Logs_eq (by kernel_rfl)
theorem exit₁Leads_3 : leads' exit₁' between' 3 = true :=
  Stretch.reaches_of exit₁Logs_eq (by kernel_rfl)
theorem betweenLeads_3 : leads' between' again₂' 3 = true :=
  Stretch.reaches_of betweenLogs_eq (by kernel_rfl)
theorem again₂Leads_3 : leads' again₂' again₂' 3 = true :=
  Stretch.reaches_of again₂Logs_eq (by kernel_rfl)
theorem exit₂Leads_3 : leads' exit₂' leave' 3 = true :=
  Stretch.reaches_of exit₂Logs_eq (by kernel_rfl)
theorem enterKeeps_3 : keeps' enter' common₀ all₁ 3 = true :=
  Stretch.keeps_of enterLogs_eq (by kernel_rfl)
theorem again₁Keeps_3 : keeps' again₁' all₁ all₁ 3 = true :=
  Stretch.keeps_of again₁Logs_eq (by kernel_rfl)
theorem exit₁Keeps_3 : keeps' exit₁' all₁ all₂ 3 = true :=
  Stretch.keeps_of exit₁Logs_eq (by kernel_rfl)
theorem betweenKeeps_3 : keeps' between' all₂ all₃ 3 = true :=
  Stretch.keeps_of betweenLogs_eq (by kernel_rfl)

end AMDGPU.Timeline.BwdFused942
