import AMDGPU.Reconstruct.Replay.BwdFusedLds942.Logs.Between
import AMDGPU.Reconstruct.Replay.BwdFusedLds942.Logs.Enter
import AMDGPU.Reconstruct.Replay.BwdFusedLds942.Logs.First
import AMDGPU.Reconstruct.Replay.BwdFusedLds942.Logs.Second

/-! Kernel checks of wave 2 in the runs outside the loops, and of the registers that each run hands on. -/

namespace AMDGPU.Timeline.BwdFused942

theorem enterView_2 : view enter' 2 = some (enterUses 2) :=
  Stretch.view_of enterLogs_eq (by kernel_rfl)
theorem betweenView_2 : view between' 2 = some (betweenUses 2) :=
  Stretch.view_of betweenLogs_eq (by kernel_rfl)
theorem leaveView_2 : view leave' 2 = some [] := by kernel_rfl
theorem enterLeads_2 : leads' enter' again₁' 2 = true :=
  Stretch.reaches_of enterLogs_eq (by kernel_rfl)
theorem again₁Leads_2 : leads' again₁' again₁' 2 = true :=
  Stretch.reaches_of again₁Logs_eq (by kernel_rfl)
theorem exit₁Leads_2 : leads' exit₁' between' 2 = true :=
  Stretch.reaches_of exit₁Logs_eq (by kernel_rfl)
theorem betweenLeads_2 : leads' between' again₂' 2 = true :=
  Stretch.reaches_of betweenLogs_eq (by kernel_rfl)
theorem again₂Leads_2 : leads' again₂' again₂' 2 = true :=
  Stretch.reaches_of again₂Logs_eq (by kernel_rfl)
theorem exit₂Leads_2 : leads' exit₂' leave' 2 = true :=
  Stretch.reaches_of exit₂Logs_eq (by kernel_rfl)
theorem enterKeeps_2 : keeps' enter' common₀ all₁ 2 = true :=
  Stretch.keeps_of enterLogs_eq (by kernel_rfl)
theorem again₁Keeps_2 : keeps' again₁' all₁ all₁ 2 = true :=
  Stretch.keeps_of again₁Logs_eq (by kernel_rfl)
theorem exit₁Keeps_2 : keeps' exit₁' all₁ all₂ 2 = true :=
  Stretch.keeps_of exit₁Logs_eq (by kernel_rfl)
theorem betweenKeeps_2 : keeps' between' all₂ all₃ 2 = true :=
  Stretch.keeps_of betweenLogs_eq (by kernel_rfl)

end AMDGPU.Timeline.BwdFused942
