import AMDGPU.Reconstruct.Replay.BwdFusedLds942.Logs.First
import AMDGPU.Reconstruct.Replay.BwdFusedLds942.Logs.KeysOnly
import AMDGPU.Reconstruct.Replay.BwdFusedLds942.Logs.NoKeys
import AMDGPU.Reconstruct.Replay.BwdFusedLds942.Logs.NoQueries
import AMDGPU.Reconstruct.Replay.BwdFusedLds942.Logs.QueriesOnly
import AMDGPU.Reconstruct.Replay.BwdFusedLds942.Logs.Second
import AMDGPU.Reconstruct.Replay.BwdFusedLds942.Ways.Data

/-! Kernel checks of wave 1 on the ways of `Ways.Data`. -/

namespace AMDGPU.Timeline.BwdFused942

theorem idleView_1 : view idle' 1 = some (idleUses 1) := by kernel_rfl
theorem noQueriesView_1 : view noQueries' 1 = some (noQueriesUses 1) :=
  Stretch.view_of noQueriesLogs_eq (by kernel_rfl)
theorem noKeysView_1 : view noKeys' 1 = some (noKeysUses 1) :=
  Stretch.view_of noKeysLogs_eq (by kernel_rfl)
theorem keysOnlyView_1 : view keysOnly' 1 = some (keysOnlyUses 1) :=
  Stretch.view_of keysOnlyLogs_eq (by kernel_rfl)
theorem queriesOnlyView_1 : view queriesOnly' 1 = some (queriesOnlyUses 1) :=
  Stretch.view_of queriesOnlyLogs_eq (by kernel_rfl)
theorem queriesAgainView_1 : view queriesAgain' 1 = some (again₂Uses 1) :=
  Stretch.view_of again₂Logs_eq (by kernel_rfl)
theorem exit₁KeysLeads_1 : leads' exit₁' keysOnly' 1 = true :=
  Stretch.reaches_of exit₁Logs_eq (by kernel_rfl)
theorem queriesOnlyLeads_1 : leads' queriesOnly' queriesAgain' 1 = true :=
  Stretch.reaches_of queriesOnlyLogs_eq (by kernel_rfl)
theorem queriesAgainLeads_1 : leads' queriesAgain' queriesAgain' 1 = true :=
  Stretch.reaches_of again₂Logs_eq (by kernel_rfl)
theorem queriesExitLeads_1 : leads' queriesExit' leave' 1 = true :=
  Stretch.reaches_of exit₂Logs_eq (by kernel_rfl)

end AMDGPU.Timeline.BwdFused942
