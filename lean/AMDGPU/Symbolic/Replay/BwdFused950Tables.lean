import AMDGPU.Symbolic.Meaning.GradientOutputs
import AMDGPU.Symbolic.Replay.BwdFused950Plans
import AMDGPU.Symbolic.Replay.BwdFused950Sites

/-!
The tables of `BwdFused950Halves` are right for every wave, and those of the runs that end the other ways.
-/

namespace AMDGPU.Symbolic.Replay.Loops950

set_option maxRecDepth 1000000

theorem every_wave {P : Fin 4 → Prop} (zero : P 0) (one : P 1) (two : P 2) (three : P 3) : ∀ wave, P wave
  | 0 => zero
  | 1 => one
  | 2 => two
  | 3 => three

evaluate_def leaveTables := perTable finalTable [] leave
evaluate_def keysOnlyTables := perTable middleTable [] keysOnly
evaluate_def noQueriesTables := perTable (fun wave => atLaunch wave) headName noQueries
evaluate_def noKeysTables := perTable (fun wave => atLaunch wave) headName noKeys

def tableAt (tables : List NodeTable) (wave : Fin 4) : NodeTable := tables.getD wave ⟨[], []⟩

/-- The table of wave `wave` lists what the address forms say about the nodes of a run. -/
def shownAt (tables : List NodeTable) (heads : Fin 4 → Heads) (names : List (Id × Nat)) (run : SymPoint × List Event)
    (blocks : Nat → Nat) (wave : Fin 4) : Bool :=
  (tableAt tables wave).shown run.1.regs.graph ((heads wave).forms ⟨names, setting.short⟩ run.1.regs.graph) setting
      blocks

def ownBlock : Nat → Nat := fun _ => 17

theorem enter_shown : ∀ wave, shownAt enterTables (fun wave => atLaunch wave) enterNames enter ownBlock wave = true :=
  every_wave (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem again₁_shown : ∀ wave, shownAt again₁Tables head₁Table [] again₁ blocks₁ wave = true :=
  every_wave (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem between_shown : ∀ wave, shownAt betweenTables middleTable betweenNames between ownBlock wave = true :=
  every_wave (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem queriesOnly_shown : ∀ wave, shownAt queriesOnlyTables (fun wave => atLaunch wave) queriesNames queriesOnly
    ownBlock wave = true :=
  every_wave (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem again₂_shown : ∀ wave, shownAt again₂Tables head₂Table [] again₂ blocks₂ wave = true :=
  every_wave (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem leave_shown : ∀ wave, shownAt leaveTables finalTable [] leave ownBlock wave = true :=
  every_wave (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem keysOnly_shown : ∀ wave, shownAt keysOnlyTables middleTable [] keysOnly ownBlock wave = true :=
  every_wave (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem noQueries_shown : ∀ wave, shownAt noQueriesTables (fun wave => atLaunch wave) headName noQueries ownBlock wave
    = true :=
  every_wave (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem noKeys_shown : ∀ wave, shownAt noKeysTables (fun wave => atLaunch wave) headName noKeys ownBlock wave = true :=
  every_wave (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem enter_tidy : ∀ wave, (tableAt enterTables wave).tidy = true :=
  every_wave (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem again₁_tidy : ∀ wave, (tableAt again₁Tables wave).tidy = true :=
  every_wave (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem between_tidy : ∀ wave, (tableAt betweenTables wave).tidy = true :=
  every_wave (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem queriesOnly_tidy : ∀ wave, (tableAt queriesOnlyTables wave).tidy = true :=
  every_wave (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem again₂_tidy : ∀ wave, (tableAt again₂Tables wave).tidy = true :=
  every_wave (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

end AMDGPU.Symbolic.Replay.Loops950
