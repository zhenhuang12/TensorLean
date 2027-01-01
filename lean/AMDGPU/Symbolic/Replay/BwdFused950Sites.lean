import AMDGPU.Symbolic.Places
import AMDGPU.Symbolic.Replay.BwdFused950Elements

/-!
The elements that each run of the fused backward kernel of gfx950 loads and stores, one list for each wave. The stores
of a workgroup write every word of its blocks of `DQ`, `DK` and `DV` at most once.
-/

namespace AMDGPU.Symbolic.Replay.Loops950

set_option maxRecDepth 1000000

/-- The tensors that the kernel writes, `DQ`, `DK` and `DV`. -/
def outputs : List RowTensor := [rowsOf 12 157 179, rowsOf 14 160 180, rowsOf 142 163 180]

deriving instance Lean.ToExpr for RowTensor
deriving instance Lean.ToExpr for Elements
deriving instance Lean.ToExpr for ElementSite

def perWave (sites : Fin 4 → List ElementSite) : List (List ElementSite) := (List.finRange 4).map sites

evaluate_def enterSites :=
    (.ok (perWave fun wave => (atLaunch wave).sites enterNames setting enter) : Except Unit (List (List ElementSite)))
evaluate_def again₁Sites :=
    (.ok (perWave fun wave => (head₁Table wave).sites [] setting again₁) : Except Unit (List (List ElementSite)))
evaluate_def exit₁Sites :=
    (.ok (perWave fun wave => (head₁Table wave).sites [] setting exit₁) : Except Unit (List (List ElementSite)))
evaluate_def betweenSites :=
    (.ok (perWave fun wave => (middleTable wave).sites betweenNames setting between) : Except Unit
    (List (List ElementSite)))
evaluate_def again₂Sites :=
    (.ok (perWave fun wave => (head₂Table wave).sites [] setting again₂) : Except Unit (List (List ElementSite)))
evaluate_def exit₂Sites :=
    (.ok (perWave fun wave => (head₂Table wave).sites [] setting exit₂) : Except Unit (List (List ElementSite)))
evaluate_def leaveSites :=
    (.ok (perWave fun wave => (finalTable wave).sites [] setting leave) : Except Unit (List (List ElementSite)))
evaluate_def idleSites :=
    (.ok (perWave fun wave => (atLaunch wave).sites [] setting idle) : Except Unit (List (List ElementSite)))
evaluate_def noQueriesSites :=
    (.ok (perWave fun wave => (atLaunch wave).sites headName setting noQueries) : Except Unit (List (List ElementSite)))
evaluate_def keysOnlySites :=
    (.ok (perWave fun wave => (middleTable wave).sites [] setting keysOnly) : Except Unit (List (List ElementSite)))
evaluate_def queriesOnlySites :=
    (.ok (perWave fun wave => (atLaunch wave).sites queriesNames setting queriesOnly) : Except Unit
    (List (List ElementSite)))
evaluate_def noKeysSites :=
    (.ok (perWave fun wave => (atLaunch wave).sites headName setting noKeys) : Except Unit (List (List ElementSite)))

theorem enterSites_eq : perWave (fun wave => (atLaunch wave).sites enterNames setting enter) = enterSites := by
    kernel_rfl
theorem again₁Sites_eq : perWave (fun wave => (head₁Table wave).sites [] setting again₁) = again₁Sites := by kernel_rfl
theorem exit₁Sites_eq : perWave (fun wave => (head₁Table wave).sites [] setting exit₁) = exit₁Sites := by kernel_rfl
theorem betweenSites_eq : perWave (fun wave => (middleTable wave).sites betweenNames setting between) =
    betweenSites := by kernel_rfl
theorem again₂Sites_eq : perWave (fun wave => (head₂Table wave).sites [] setting again₂) = again₂Sites := by kernel_rfl
theorem exit₂Sites_eq : perWave (fun wave => (head₂Table wave).sites [] setting exit₂) = exit₂Sites := by kernel_rfl
theorem leaveSites_eq : perWave (fun wave => (finalTable wave).sites [] setting leave) = leaveSites := by kernel_rfl
theorem idleSites_eq : perWave (fun wave => (atLaunch wave).sites [] setting idle) = idleSites := by kernel_rfl
theorem noQueriesSites_eq : perWave (fun wave => (atLaunch wave).sites headName setting noQueries) = noQueriesSites :=
    by kernel_rfl
theorem keysOnlySites_eq : perWave (fun wave => (middleTable wave).sites [] setting keysOnly) = keysOnlySites := by
    kernel_rfl
theorem queriesOnlySites_eq : perWave (fun wave => (atLaunch wave).sites queriesNames setting queriesOnly) =
    queriesOnlySites := by kernel_rfl
theorem noKeysSites_eq : perWave (fun wave => (atLaunch wave).sites headName setting noKeys) = noKeysSites := by
    kernel_rfl

/-- The atoms that number blocks of rows, the block of the workgroup and the passes of the loops. -/
def blocks : List Nat := [17, 240, 241]

theorem enter_within : enterSites.all (sitesWithin blocks outputs) = true := by kernel_rfl
theorem again₁_within : again₁Sites.all (sitesWithin blocks outputs) = true := by kernel_rfl
theorem exit₁_within : exit₁Sites.all (sitesWithin blocks outputs) = true := by kernel_rfl
theorem between_within : betweenSites.all (sitesWithin blocks outputs) = true := by kernel_rfl
theorem again₂_within : again₂Sites.all (sitesWithin blocks outputs) = true := by kernel_rfl
theorem exit₂_within : exit₂Sites.all (sitesWithin blocks outputs) = true := by kernel_rfl
theorem leave_within : leaveSites.all (sitesWithin blocks outputs) = true := by kernel_rfl
theorem idle_within : idleSites.all (sitesWithin blocks outputs) = true := by kernel_rfl
theorem noQueries_within : noQueriesSites.all (sitesWithin blocks outputs) = true := by kernel_rfl
theorem keysOnly_within : keysOnlySites.all (sitesWithin blocks outputs) = true := by kernel_rfl
theorem queriesOnly_within : queriesOnlySites.all (sitesWithin blocks outputs) = true := by kernel_rfl
theorem noKeys_within : noKeysSites.all (sitesWithin blocks outputs) = true := by kernel_rfl

theorem enter_inputs : enterSites.all (loadsApart outputs) = true := by kernel_rfl
theorem again₁_inputs : again₁Sites.all (loadsApart outputs) = true := by kernel_rfl
theorem exit₁_inputs : exit₁Sites.all (loadsApart outputs) = true := by kernel_rfl
theorem between_inputs : betweenSites.all (loadsApart outputs) = true := by kernel_rfl
theorem again₂_inputs : again₂Sites.all (loadsApart outputs) = true := by kernel_rfl
theorem exit₂_inputs : exit₂Sites.all (loadsApart outputs) = true := by kernel_rfl
theorem leave_inputs : leaveSites.all (loadsApart outputs) = true := by kernel_rfl
theorem idle_inputs : idleSites.all (loadsApart outputs) = true := by kernel_rfl
theorem noQueries_inputs : noQueriesSites.all (loadsApart outputs) = true := by kernel_rfl
theorem keysOnly_inputs : keysOnlySites.all (loadsApart outputs) = true := by kernel_rfl
theorem queriesOnly_inputs : queriesOnlySites.all (loadsApart outputs) = true := by kernel_rfl
theorem noKeys_inputs : noKeysSites.all (loadsApart outputs) = true := by kernel_rfl

theorem enter_loads : enterSites.all loadsOnly = true := by kernel_rfl
theorem again₁_loads : again₁Sites.all loadsOnly = true := by kernel_rfl
theorem exit₁_loads : exit₁Sites.all loadsOnly = true := by kernel_rfl
theorem again₂_loads : again₂Sites.all loadsOnly = true := by kernel_rfl
theorem exit₂_loads : exit₂Sites.all loadsOnly = true := by kernel_rfl
theorem idle_loads : idleSites.all loadsOnly = true := by kernel_rfl
theorem queriesOnly_loads : queriesOnlySites.all loadsOnly = true := by kernel_rfl

theorem between_block : betweenSites.all (storesIn 17) = true := by kernel_rfl
theorem leave_block : leaveSites.all (storesIn 17) = true := by kernel_rfl
theorem noQueries_block : noQueriesSites.all (storesIn 17) = true := by kernel_rfl
theorem keysOnly_block : keysOnlySites.all (storesIn 17) = true := by kernel_rfl
theorem noKeys_block : noKeysSites.all (storesIn 17) = true := by kernel_rfl

/-- The sites of two runs of the same waves. -/
def both (first second : List (List ElementSite)) : List (List ElementSite) := List.zipWith (· ++ ·) first second

theorem main_apart : storesApart outputs (both betweenSites leaveSites) = true := by kernel_rfl
theorem noQueries_apart : storesApart outputs noQueriesSites = true := by kernel_rfl
theorem keysOnly_apart : storesApart outputs keysOnlySites = true := by kernel_rfl
theorem leave_apart : storesApart outputs leaveSites = true := by kernel_rfl
theorem noKeys_apart : storesApart outputs noKeysSites = true := by kernel_rfl

end AMDGPU.Symbolic.Replay.Loops950
