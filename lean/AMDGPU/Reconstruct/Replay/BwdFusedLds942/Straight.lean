import AMDGPU.Reconstruct.Replay.BwdFusedLds942.Data

/-! Kernel checks of the runs outside the loops, and of the registers that each run hands on. -/

namespace AMDGPU.Timeline.BwdFused942

theorem enterView_0 : view enter' 0 = some (enterUses 0) := by kernel_rfl
theorem enterView_1 : view enter' 1 = some (enterUses 1) := by kernel_rfl
theorem enterView_2 : view enter' 2 = some (enterUses 2) := by kernel_rfl
theorem enterView_3 : view enter' 3 = some (enterUses 3) := by kernel_rfl
theorem betweenView_0 : view between' 0 = some (betweenUses 0) := by kernel_rfl
theorem betweenView_1 : view between' 1 = some (betweenUses 1) := by kernel_rfl
theorem betweenView_2 : view between' 2 = some (betweenUses 2) := by kernel_rfl
theorem betweenView_3 : view between' 3 = some (betweenUses 3) := by kernel_rfl
theorem leaveView_0 : view leave' 0 = some [] := by kernel_rfl
theorem leaveView_1 : view leave' 1 = some [] := by kernel_rfl
theorem leaveView_2 : view leave' 2 = some [] := by kernel_rfl
theorem leaveView_3 : view leave' 3 = some [] := by kernel_rfl
theorem enterLeads_0 : leads' enter' again₁' 0 = true := by kernel_rfl
theorem enterLeads_1 : leads' enter' again₁' 1 = true := by kernel_rfl
theorem enterLeads_2 : leads' enter' again₁' 2 = true := by kernel_rfl
theorem enterLeads_3 : leads' enter' again₁' 3 = true := by kernel_rfl
theorem again₁Leads_0 : leads' again₁' again₁' 0 = true := by kernel_rfl
theorem again₁Leads_1 : leads' again₁' again₁' 1 = true := by kernel_rfl
theorem again₁Leads_2 : leads' again₁' again₁' 2 = true := by kernel_rfl
theorem again₁Leads_3 : leads' again₁' again₁' 3 = true := by kernel_rfl
theorem exit₁Leads_0 : leads' exit₁' between' 0 = true := by kernel_rfl
theorem exit₁Leads_1 : leads' exit₁' between' 1 = true := by kernel_rfl
theorem exit₁Leads_2 : leads' exit₁' between' 2 = true := by kernel_rfl
theorem exit₁Leads_3 : leads' exit₁' between' 3 = true := by kernel_rfl
theorem betweenLeads_0 : leads' between' again₂' 0 = true := by kernel_rfl
theorem betweenLeads_1 : leads' between' again₂' 1 = true := by kernel_rfl
theorem betweenLeads_2 : leads' between' again₂' 2 = true := by kernel_rfl
theorem betweenLeads_3 : leads' between' again₂' 3 = true := by kernel_rfl
theorem again₂Leads_0 : leads' again₂' again₂' 0 = true := by kernel_rfl
theorem again₂Leads_1 : leads' again₂' again₂' 1 = true := by kernel_rfl
theorem again₂Leads_2 : leads' again₂' again₂' 2 = true := by kernel_rfl
theorem again₂Leads_3 : leads' again₂' again₂' 3 = true := by kernel_rfl
theorem exit₂Leads_0 : leads' exit₂' leave' 0 = true := by kernel_rfl
theorem exit₂Leads_1 : leads' exit₂' leave' 1 = true := by kernel_rfl
theorem exit₂Leads_2 : leads' exit₂' leave' 2 = true := by kernel_rfl
theorem exit₂Leads_3 : leads' exit₂' leave' 3 = true := by kernel_rfl
theorem enterKeeps_0 : keeps' enter' common₀ all₁ 0 = true := by kernel_rfl
theorem enterKeeps_1 : keeps' enter' common₀ all₁ 1 = true := by kernel_rfl
theorem enterKeeps_2 : keeps' enter' common₀ all₁ 2 = true := by kernel_rfl
theorem enterKeeps_3 : keeps' enter' common₀ all₁ 3 = true := by kernel_rfl
theorem again₁Keeps_0 : keeps' again₁' all₁ all₁ 0 = true := by kernel_rfl
theorem again₁Keeps_1 : keeps' again₁' all₁ all₁ 1 = true := by kernel_rfl
theorem again₁Keeps_2 : keeps' again₁' all₁ all₁ 2 = true := by kernel_rfl
theorem again₁Keeps_3 : keeps' again₁' all₁ all₁ 3 = true := by kernel_rfl
theorem exit₁Keeps_0 : keeps' exit₁' all₁ all₂ 0 = true := by kernel_rfl
theorem exit₁Keeps_1 : keeps' exit₁' all₁ all₂ 1 = true := by kernel_rfl
theorem exit₁Keeps_2 : keeps' exit₁' all₁ all₂ 2 = true := by kernel_rfl
theorem exit₁Keeps_3 : keeps' exit₁' all₁ all₂ 3 = true := by kernel_rfl
theorem betweenKeeps_0 : keeps' between' all₂ all₃ 0 = true := by kernel_rfl
theorem betweenKeeps_1 : keeps' between' all₂ all₃ 1 = true := by kernel_rfl
theorem betweenKeeps_2 : keeps' between' all₂ all₃ 2 = true := by kernel_rfl
theorem betweenKeeps_3 : keeps' between' all₂ all₃ 3 = true := by kernel_rfl

end AMDGPU.Timeline.BwdFused942
