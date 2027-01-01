import AMDGPU.Reconstruct.Replay.BwdFusedLds942.Logs.First
import AMDGPU.Reconstruct.Replay.BwdFusedLds942.Logs.KeysOnly
import AMDGPU.Reconstruct.Replay.BwdFusedLds942.Logs.NoKeys
import AMDGPU.Reconstruct.Replay.BwdFusedLds942.Logs.NoQueries
import AMDGPU.Reconstruct.Replay.BwdFusedLds942.Logs.QueriesOnly
import AMDGPU.Reconstruct.Replay.BwdFusedLds942.Logs.Second
import AMDGPU.Reconstruct.Replay.BwdFusedLds942.Ways.Data

/-! Kernel checks of wave 2 on the ways of `Ways.Data`. -/

namespace AMDGPU.Timeline.BwdFused942

theorem idleView_2 : view idle' 2 = some (idleUses 2) := by kernel_rfl
theorem noQueriesView_2 : view noQueries' 2 = some (noQueriesUses 2) :=
  Stretch.view_of noQueriesLogs_eq (by kernel_rfl)
theorem noKeysView_2 : view noKeys' 2 = some (noKeysUses 2) :=
  Stretch.view_of noKeysLogs_eq (by kernel_rfl)
theorem keysOnlyView_2 : view keysOnly' 2 = some (keysOnlyUses 2) :=
  Stretch.view_of keysOnlyLogs_eq (by kernel_rfl)
theorem queriesOnlyView_2 : view queriesOnly' 2 = some (queriesOnlyUses 2) :=
  Stretch.view_of queriesOnlyLogs_eq (by kernel_rfl)
theorem queriesAgainView_2 : view queriesAgain' 2 = some (again₂Uses 2) :=
  Stretch.view_of again₂Logs_eq (by kernel_rfl)
theorem exit₁KeysLeads_2 : leads' exit₁' keysOnly' 2 = true :=
  Stretch.reaches_of exit₁Logs_eq (by kernel_rfl)
theorem queriesOnlyLeads_2 : leads' queriesOnly' queriesAgain' 2 = true :=
  Stretch.reaches_of queriesOnlyLogs_eq (by kernel_rfl)
theorem queriesAgainLeads_2 : leads' queriesAgain' queriesAgain' 2 = true :=
  Stretch.reaches_of again₂Logs_eq (by kernel_rfl)
theorem queriesExitLeads_2 : leads' queriesExit' leave' 2 = true :=
  Stretch.reaches_of exit₂Logs_eq (by kernel_rfl)

end AMDGPU.Timeline.BwdFused942
