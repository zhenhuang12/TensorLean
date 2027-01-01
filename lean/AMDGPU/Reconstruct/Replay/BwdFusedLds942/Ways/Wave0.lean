import AMDGPU.Reconstruct.Replay.BwdFusedLds942.Logs.First
import AMDGPU.Reconstruct.Replay.BwdFusedLds942.Logs.KeysOnly
import AMDGPU.Reconstruct.Replay.BwdFusedLds942.Logs.NoKeys
import AMDGPU.Reconstruct.Replay.BwdFusedLds942.Logs.NoQueries
import AMDGPU.Reconstruct.Replay.BwdFusedLds942.Logs.QueriesOnly
import AMDGPU.Reconstruct.Replay.BwdFusedLds942.Logs.Second
import AMDGPU.Reconstruct.Replay.BwdFusedLds942.Ways.Data

/-! Kernel checks of wave 0 on the ways of `Ways.Data`. -/

namespace AMDGPU.Timeline.BwdFused942

theorem idleView_0 : view idle' 0 = some (idleUses 0) := by kernel_rfl
theorem noQueriesView_0 : view noQueries' 0 = some (noQueriesUses 0) :=
  Stretch.view_of noQueriesLogs_eq (by kernel_rfl)
theorem noKeysView_0 : view noKeys' 0 = some (noKeysUses 0) :=
  Stretch.view_of noKeysLogs_eq (by kernel_rfl)
theorem keysOnlyView_0 : view keysOnly' 0 = some (keysOnlyUses 0) :=
  Stretch.view_of keysOnlyLogs_eq (by kernel_rfl)
theorem queriesOnlyView_0 : view queriesOnly' 0 = some (queriesOnlyUses 0) :=
  Stretch.view_of queriesOnlyLogs_eq (by kernel_rfl)
theorem queriesAgainView_0 : view queriesAgain' 0 = some (again₂Uses 0) :=
  Stretch.view_of again₂Logs_eq (by kernel_rfl)
theorem exit₁KeysLeads_0 : leads' exit₁' keysOnly' 0 = true :=
  Stretch.reaches_of exit₁Logs_eq (by kernel_rfl)
theorem queriesOnlyLeads_0 : leads' queriesOnly' queriesAgain' 0 = true :=
  Stretch.reaches_of queriesOnlyLogs_eq (by kernel_rfl)
theorem queriesAgainLeads_0 : leads' queriesAgain' queriesAgain' 0 = true :=
  Stretch.reaches_of again₂Logs_eq (by kernel_rfl)
theorem queriesExitLeads_0 : leads' queriesExit' leave' 0 = true :=
  Stretch.reaches_of exit₂Logs_eq (by kernel_rfl)

end AMDGPU.Timeline.BwdFused942
