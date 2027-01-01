import AMDGPU.Symbolic.Replay.BwdFused950First

/-!
The second loop of the fused backward kernel of gfx950, which adds `DQ`: registers, LDS and products of a pass, and what
the loop starts with on both ways to it.
-/

namespace AMDGPU.Symbolic.Replay.Loops950

set_option maxRecDepth 1000000

def heldQueries (wave : Fin 4) : List (VReg × Nat × Nat) :=
  [(102, tagM, wave), (103, tagM, wave), (104, tagDelta, wave), (105, tagDelta, wave)]

def scoring₂ (wave : Fin 4) : Scores :=
  ⟨⟨tableAt again₂Tables wave, some (2, 3)⟩, tagM, tagDelta, 8, heldQueries wave⟩

def forms₂ (wave : Fin 4) : Log (Option Wide) := (head₂Table wave).forms ⟨[], setting.short⟩ again₂.1.regs.graph

def weightAt₂ (wave : Fin 4) (position : Nat) : Id → Bool :=
  again₂.1.regs.graph.hiddenFits (scoring₂ wave) (106, 107) (forms₂ wave) 241 180 (leftRow position) (rightRow wave)
    (dotAt scores₂ position)
def gradientAt₂ (wave : Fin 4) (position : Nat) : Id → Bool :=
  again₂.1.regs.graph.gradientFits (scoring₂ wave) (rightRow wave) (dotAt outputs₂ position) (weightAt₂ wave position)

theorem secondPlan_held : secondPlan.held = heldSecond := by kernel_rfl
theorem secondPlan_weights : secondPlan.weights = positions tagS gradientNodes₂ := by kernel_rfl

/-! ### Before the loop -/

theorem betweenPlan_tidy : betweenPlan.tidy = true := by kernel_rfl
theorem between_tiles : ∀ wave : Fin 4, betweenPlan.ok between.1.regs.graph between.2 (tableAt betweenTables wave)
    wave = true :=
  every_wave (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem between_gives : ∀ wave : Fin 4, between.1.regs.gives (tableAt betweenTables wave) betweenPlan.factors wave
    heldSecond = true :=
  every_wave (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem between_queries : ∀ wave : Fin 4, between.1.regs.givesQueries (tableAt betweenTables wave) (heldQueries wave)
    = true :=
  every_wave (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem between_clears : ∀ wave : Fin 4, between.1.regs.clears (tableAt betweenTables wave) (List.range 32) = true :=
  every_wave (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem between_infinite : ∀ wave : Fin 4, between.1.regs.masksInfinite (tableAt betweenTables wave) tagM (2, 3) =
    true :=
  every_wave (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem between_inside : ∀ wave : Fin 4, between.1.regs.masksQueries (tableAt betweenTables wave)
    ((middleTable wave).forms ⟨betweenNames, setting.short⟩ between.1.regs.graph) 17 179 wave (106, 107) = true :=
  every_wave (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem between_scale : between.1.regs.keepsScalar 8 = true := by kernel_rfl

theorem queriesPlan_tidy : queriesPlan.tidy = true := by kernel_rfl
theorem queriesOnly_tiles : ∀ wave : Fin 4, queriesPlan.ok queriesOnly.1.regs.graph queriesOnly.2
    (tableAt queriesOnlyTables wave) wave = true :=
  every_wave (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem queriesOnly_gives : ∀ wave : Fin 4, queriesOnly.1.regs.gives (tableAt queriesOnlyTables wave)
    queriesPlan.factors wave heldSecond = true :=
  every_wave (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem queriesOnly_queries : ∀ wave : Fin 4, queriesOnly.1.regs.givesQueries (tableAt queriesOnlyTables wave)
    (heldQueries wave) = true :=
  every_wave (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem queriesOnly_clears : ∀ wave : Fin 4, queriesOnly.1.regs.clears (tableAt queriesOnlyTables wave)
    (List.range 32) = true :=
  every_wave (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem queriesOnly_infinite : ∀ wave : Fin 4, queriesOnly.1.regs.masksInfinite (tableAt queriesOnlyTables wave) tagM
    (2, 3) = true :=
  every_wave (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem queriesOnly_inside : ∀ wave : Fin 4, queriesOnly.1.regs.masksQueries (tableAt queriesOnlyTables wave)
    ((atLaunch wave).forms ⟨queriesNames, setting.short⟩ queriesOnly.1.regs.graph) 17 179 wave (106, 107) = true :=
  every_wave (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem queriesOnly_scale : queriesOnly.1.regs.keepsScalar 8 = true := by kernel_rfl

/-! ### A pass -/

theorem secondPlan_tidy : secondPlan.tidy = true := by kernel_rfl
theorem again₂_tiles : ∀ wave : Fin 4, secondPlan.ok again₂.1.regs.graph again₂.2 (tableAt again₂Tables wave) wave =
    true :=
  every_wave (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem again₂_gradients : ∀ wave : Fin 4,
    ((positions tagS gradientNodes₂).all fun entry => gradientAt₂ wave entry.2.2 entry.1) = true :=
  every_wave (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem again₂_keeps : again₂.1.regs.keeps (heldSecond.map (·.1) ++ [102, 103, 104, 105]) = true := by kernel_rfl
theorem again₂_scalars : [2, 3, 8, 106, 107].all again₂.1.regs.keepsScalar = true := by kernel_rfl
theorem scores₂_cleared : scores₂.all (·.cleared again₂.1.regs.graph) = true := by kernel_rfl
theorem outputs₂_cleared : outputs₂.all (·.cleared again₂.1.regs.graph) = true := by kernel_rfl
theorem querySums_adds : (querySums.zip [0, 16]).all (fun entry => again₂.1.regs.adds entry.1 entry.2) = true := by
    kernel_rfl
/-- The last pass changes the registers like the others. -/
theorem exit₂_registers : exit₂.1.regs = again₂.1.regs := by kernel_rfl
theorem exit₂_interval : exit₂.1.interval = again₂.1.interval := by kernel_rfl

/-! ### Products of a pass -/

theorem scores₂_chained : scores₂.all (·.chained again₂.1.regs.graph 8) = true := by kernel_rfl
theorem scores₂_fits_0 : ∀ wave : Fin 4, (scores₂.getD 0 ⟨0, [], []⟩).fits again₂.1.regs.graph
    (tableAt again₂Tables wave) secondPlan.factors wave
    8 (dotLeft tagK 0) (dotRight tagQ wave) = true :=
  every_wave (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem scores₂_fits_1 : ∀ wave : Fin 4, (scores₂.getD 1 ⟨0, [], []⟩).fits again₂.1.regs.graph
    (tableAt again₂Tables wave) secondPlan.factors wave
    8 (dotLeft tagK 1) (dotRight tagQ wave) = true :=
  every_wave (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem outputs₂_chained : outputs₂.all (·.chained again₂.1.regs.graph 8) = true := by kernel_rfl
theorem outputs₂_fits_0 : ∀ wave : Fin 4, (outputs₂.getD 0 ⟨0, [], []⟩).fits again₂.1.regs.graph
    (tableAt again₂Tables wave) secondPlan.factors wave
    8 (dotLeft tagV 0) (dotRight tagO wave) = true :=
  every_wave (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem outputs₂_fits_1 : ∀ wave : Fin 4, (outputs₂.getD 1 ⟨0, [], []⟩).fits again₂.1.regs.graph
    (tableAt again₂Tables wave) secondPlan.factors wave
    8 (dotLeft tagV 1) (dotRight tagO wave) = true :=
  every_wave (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem querySums_chained : querySums.all (·.chained again₂.1.regs.graph 4) = true := by kernel_rfl
theorem querySums_fits_0 : ∀ wave : Fin 4, (querySums.getD 0 ⟨0, [], []⟩).fits again₂.1.regs.graph
    (tableAt again₂Tables wave) secondPlan.factors wave
    4 (sumLeft tagK wave 0) (sumRight tagS wave) = true :=
  every_wave (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem querySums_fits_1 : ∀ wave : Fin 4, (querySums.getD 1 ⟨0, [], []⟩).fits again₂.1.regs.graph
    (tableAt again₂Tables wave) secondPlan.factors wave
    4 (sumLeft tagK wave 1) (sumRight tagS wave) = true :=
  every_wave (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

end AMDGPU.Symbolic.Replay.Loops950
