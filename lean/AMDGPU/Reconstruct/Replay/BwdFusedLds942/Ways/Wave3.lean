import AMDGPU.Reconstruct.Replay.BwdFusedLds942.Logs.First
import AMDGPU.Reconstruct.Replay.BwdFusedLds942.Logs.KeysOnly
import AMDGPU.Reconstruct.Replay.BwdFusedLds942.Logs.NoKeys
import AMDGPU.Reconstruct.Replay.BwdFusedLds942.Logs.NoQueries
import AMDGPU.Reconstruct.Replay.BwdFusedLds942.Logs.QueriesOnly
import AMDGPU.Reconstruct.Replay.BwdFusedLds942.Logs.Second
import AMDGPU.Reconstruct.Replay.BwdFusedLds942.Ways.Data

/-! Kernel checks of wave 3 on the ways of `Ways.Data`. -/

namespace AMDGPU.Timeline.BwdFused942

theorem idleView_3 : view idle' 3 = some (idleUses 3) := by kernel_rfl
theorem noQueriesView_3 : view noQueries' 3 = some (noQueriesUses 3) :=
  Stretch.view_of noQueriesLogs_eq (by kernel_rfl)
theorem noKeysView_3 : view noKeys' 3 = some (noKeysUses 3) :=
  Stretch.view_of noKeysLogs_eq (by kernel_rfl)
theorem keysOnlyView_3 : view keysOnly' 3 = some (keysOnlyUses 3) :=
  Stretch.view_of keysOnlyLogs_eq (by kernel_rfl)
theorem queriesOnlyView_3 : view queriesOnly' 3 = some (queriesOnlyUses 3) :=
  Stretch.view_of queriesOnlyLogs_eq (by kernel_rfl)
theorem queriesAgainView_3 : view queriesAgain' 3 = some (again₂Uses 3) :=
  Stretch.view_of again₂Logs_eq (by kernel_rfl)
theorem exit₁KeysLeads_3 : leads' exit₁' keysOnly' 3 = true :=
  Stretch.reaches_of exit₁Logs_eq (by kernel_rfl)
theorem queriesOnlyLeads_3 : leads' queriesOnly' queriesAgain' 3 = true :=
  Stretch.reaches_of queriesOnlyLogs_eq (by kernel_rfl)
theorem queriesAgainLeads_3 : leads' queriesAgain' queriesAgain' 3 = true :=
  Stretch.reaches_of again₂Logs_eq (by kernel_rfl)
theorem queriesExitLeads_3 : leads' queriesExit' leave' 3 = true :=
  Stretch.reaches_of exit₂Logs_eq (by kernel_rfl)

end AMDGPU.Timeline.BwdFused942
