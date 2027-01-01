import AMDGPU.Reconstruct.Replay.BwdFusedLds.Data
import AMDGPU.Symbolic.Replay.BwdFused950Paths

/-! LDS accesses on the other ways through the captured `bwd_kernel_fused_noncausal` kernel of gfx950, for workgroups
without a block of keys or of queries (`Loops950.idle` to `Loops950.noKeys`). -/

namespace AMDGPU.Timeline.BwdFused950

open Symbolic Footprint Symbolic.Replay.Loops950

/-! ### Data -/

/-- `common₃` without the registers that only the first part of the kernel writes. The second loop reads none of
them. -/
def commonQueries : Common := ⟨0xc0000c00f00300c000ffff02ffcf71ff,
  0x20000400ffffffffffffffff400000004ffff800003c0000000000000003e00000000⟩

def idle' : Stretch 4 := ⟨idle.1, idle.2, false, facts₀, common₀⟩
def noQueries' : Stretch 4 := ⟨noQueries.1, noQueries.2, false, facts₀, common₀⟩
def noKeys' : Stretch 4 := ⟨noKeys.1, noKeys.2, false, facts₀, common₀⟩
def keysOnly' : Stretch 4 := ⟨keysOnly.1, keysOnly.2, false, facts₂, common₂⟩
def queriesOnly' : Stretch 4 := ⟨queriesOnly.1, queriesOnly.2, false, facts₀, common₀⟩
def queriesAgain' : Stretch 4 := ⟨again₂.1, again₂.2, true, facts₃, commonQueries⟩
def queriesExit' : Stretch 4 := ⟨exit₂.1, exit₂.2, false, facts₃, commonQueries⟩

evaluate_def idleUses_0 := listed (view idle' 0)
evaluate_def idleUses_1 := listed (view idle' 1)
evaluate_def idleUses_2 := listed (view idle' 2)
evaluate_def idleUses_3 := listed (view idle' 3)
evaluate_def noQueriesUses_0 := listed (view noQueries' 0)
evaluate_def noQueriesUses_1 := listed (view noQueries' 1)
evaluate_def noQueriesUses_2 := listed (view noQueries' 2)
evaluate_def noQueriesUses_3 := listed (view noQueries' 3)
evaluate_def noKeysUses_0 := listed (view noKeys' 0)
evaluate_def noKeysUses_1 := listed (view noKeys' 1)
evaluate_def noKeysUses_2 := listed (view noKeys' 2)
evaluate_def noKeysUses_3 := listed (view noKeys' 3)
evaluate_def keysOnlyUses_0 := listed (view keysOnly' 0)
evaluate_def keysOnlyUses_1 := listed (view keysOnly' 1)
evaluate_def keysOnlyUses_2 := listed (view keysOnly' 2)
evaluate_def keysOnlyUses_3 := listed (view keysOnly' 3)
evaluate_def queriesOnlyUses_0 := listed (view queriesOnly' 0)
evaluate_def queriesOnlyUses_1 := listed (view queriesOnly' 1)
evaluate_def queriesOnlyUses_2 := listed (view queriesOnly' 2)
evaluate_def queriesOnlyUses_3 := listed (view queriesOnly' 3)
def idleUses (wave : Fin 4) : List (Use 4) :=
  uses wave (pick idleUses_0 idleUses_1 idleUses_2 idleUses_3 wave)
def noQueriesUses (wave : Fin 4) : List (Use 4) :=
  uses wave (pick noQueriesUses_0 noQueriesUses_1 noQueriesUses_2 noQueriesUses_3 wave)
def noKeysUses (wave : Fin 4) : List (Use 4) :=
  uses wave (pick noKeysUses_0 noKeysUses_1 noKeysUses_2 noKeysUses_3 wave)
def keysOnlyUses (wave : Fin 4) : List (Use 4) :=
  uses wave (pick keysOnlyUses_0 keysOnlyUses_1 keysOnlyUses_2 keysOnlyUses_3 wave)
def queriesOnlyUses (wave : Fin 4) : List (Use 4) :=
  uses wave (pick queriesOnlyUses_0 queriesOnlyUses_1 queriesOnlyUses_2 queriesOnlyUses_3 wave)

/-- A way through the kernel: its runs with their accesses. -/
abbrev Way := List (Stretch 4 × (Fin 4 → List (Use 4)))

def keysWay : Way := [(enter', enterUses), (again₁', again₁Uses), (exit₁', again₁Uses), (keysOnly', keysOnlyUses)]
def queriesWay : Way :=
  [(queriesOnly', queriesOnlyUses), (queriesAgain', again₂Uses), (queriesExit', again₂Uses), (leave', fun _ => [])]

/-- No access crosses a barrier, and the loops have barriers. -/
def briefWay (way : Way) : Bool := (pieces way).all fun piece => (!piece.repeats || Nat.ble 1 piece.period) &&
  piece.uses.all fun use => use.last.blt (piece.period + 1)

/-- The check when the runs repeat as often as `counts` says. -/
def checkWay (way : Way) (counts : List Nat) : Bool :=
  check (barriers (pieces way) counts + 1) (laid 0 (pieces way) counts)

/-! ### Kernel checks -/

theorem idleView_0 : view idle' 0 = some (idleUses 0) := by kernel_rfl
theorem idleView_1 : view idle' 1 = some (idleUses 1) := by kernel_rfl
theorem idleView_2 : view idle' 2 = some (idleUses 2) := by kernel_rfl
theorem idleView_3 : view idle' 3 = some (idleUses 3) := by kernel_rfl
theorem noQueriesView_0 : view noQueries' 0 = some (noQueriesUses 0) := by kernel_rfl
theorem noQueriesView_1 : view noQueries' 1 = some (noQueriesUses 1) := by kernel_rfl
theorem noQueriesView_2 : view noQueries' 2 = some (noQueriesUses 2) := by kernel_rfl
theorem noQueriesView_3 : view noQueries' 3 = some (noQueriesUses 3) := by kernel_rfl
theorem noKeysView_0 : view noKeys' 0 = some (noKeysUses 0) := by kernel_rfl
theorem noKeysView_1 : view noKeys' 1 = some (noKeysUses 1) := by kernel_rfl
theorem noKeysView_2 : view noKeys' 2 = some (noKeysUses 2) := by kernel_rfl
theorem noKeysView_3 : view noKeys' 3 = some (noKeysUses 3) := by kernel_rfl
theorem keysOnlyView_0 : view keysOnly' 0 = some (keysOnlyUses 0) := by kernel_rfl
theorem keysOnlyView_1 : view keysOnly' 1 = some (keysOnlyUses 1) := by kernel_rfl
theorem keysOnlyView_2 : view keysOnly' 2 = some (keysOnlyUses 2) := by kernel_rfl
theorem keysOnlyView_3 : view keysOnly' 3 = some (keysOnlyUses 3) := by kernel_rfl
theorem queriesOnlyView_0 : view queriesOnly' 0 = some (queriesOnlyUses 0) := by kernel_rfl
theorem queriesOnlyView_1 : view queriesOnly' 1 = some (queriesOnlyUses 1) := by kernel_rfl
theorem queriesOnlyView_2 : view queriesOnly' 2 = some (queriesOnlyUses 2) := by kernel_rfl
theorem queriesOnlyView_3 : view queriesOnly' 3 = some (queriesOnlyUses 3) := by kernel_rfl
theorem queriesAgainView_0 : view queriesAgain' 0 = some (again₂Uses 0) := by kernel_rfl
theorem queriesAgainView_1 : view queriesAgain' 1 = some (again₂Uses 1) := by kernel_rfl
theorem queriesAgainView_2 : view queriesAgain' 2 = some (again₂Uses 2) := by kernel_rfl
theorem queriesAgainView_3 : view queriesAgain' 3 = some (again₂Uses 3) := by kernel_rfl
theorem exit₁KeysLeads_0 : leads' exit₁' keysOnly' 0 = true := by kernel_rfl
theorem exit₁KeysLeads_1 : leads' exit₁' keysOnly' 1 = true := by kernel_rfl
theorem exit₁KeysLeads_2 : leads' exit₁' keysOnly' 2 = true := by kernel_rfl
theorem exit₁KeysLeads_3 : leads' exit₁' keysOnly' 3 = true := by kernel_rfl
theorem queriesOnlyLeads_0 : leads' queriesOnly' queriesAgain' 0 = true := by kernel_rfl
theorem queriesOnlyLeads_1 : leads' queriesOnly' queriesAgain' 1 = true := by kernel_rfl
theorem queriesOnlyLeads_2 : leads' queriesOnly' queriesAgain' 2 = true := by kernel_rfl
theorem queriesOnlyLeads_3 : leads' queriesOnly' queriesAgain' 3 = true := by kernel_rfl
theorem queriesAgainLeads_0 : leads' queriesAgain' queriesAgain' 0 = true := by kernel_rfl
theorem queriesAgainLeads_1 : leads' queriesAgain' queriesAgain' 1 = true := by kernel_rfl
theorem queriesAgainLeads_2 : leads' queriesAgain' queriesAgain' 2 = true := by kernel_rfl
theorem queriesAgainLeads_3 : leads' queriesAgain' queriesAgain' 3 = true := by kernel_rfl
theorem queriesExitLeads_0 : leads' queriesExit' leave' 0 = true := by kernel_rfl
theorem queriesExitLeads_1 : leads' queriesExit' leave' 1 = true := by kernel_rfl
theorem queriesExitLeads_2 : leads' queriesExit' leave' 2 = true := by kernel_rfl
theorem queriesExitLeads_3 : leads' queriesExit' leave' 3 = true := by kernel_rfl

theorem ways_brief : ∀ way ∈ [[(idle', idleUses)], [(noQueries', noQueriesUses)], [(noKeys', noKeysUses)], keysWay,
    queriesWay], briefWay way = true :=
  List.all_eq_true.mp (by kernel_rfl)

theorem straight_checked : ∀ way ∈ [[(idle', idleUses)], [(noQueries', noQueriesUses)], [(noKeys', noKeysUses)]],
    checkWay way [1] = true :=
  List.all_eq_true.mp (by kernel_rfl)

theorem keys_checked : ∀ count < 3, checkWay keysWay [1, count, 1, 1] = true := by
  have all : (List.range 3).all (fun count => checkWay keysWay [1, count, 1, 1]) = true := by kernel_rfl
  exact fun count small => List.all_eq_true.mp all count (List.mem_range.mpr small)

theorem queries_checked : ∀ count < 3, checkWay queriesWay [1, count, 1, 1] = true := by
  have all : (List.range 3).all (fun count => checkWay queriesWay [1, count, 1, 1]) = true := by kernel_rfl
  exact fun count small => List.all_eq_true.mp all count (List.mem_range.mpr small)

end AMDGPU.Timeline.BwdFused950
