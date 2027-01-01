import AMDGPU.Symbolic.MetaTheory.Chunks
import AMDGPU.Symbolic.Replay.BwdFused950Tables

/-!
The first loop of the fused backward kernel of gfx950, which adds `DK` and `DV`: registers and LDS of a
pass, and what the loop starts with.
-/

namespace AMDGPU.Symbolic.Replay.Loops950

set_option maxRecDepth 1000000

/-- The registers of the sums, which start from 0. -/
def sumRegisters₁ : List VReg := List.range' 2 64

def scoring₁ (wave : Fin 4) : Scores := ⟨⟨tableAt again₁Tables wave, none⟩, tagM, tagDelta, 8, []⟩

/-- The node of the score or output at a position. -/
def dotAt (products : List Product) (position : Nat) : Id :=
  (products.getD (position / 16) ⟨0, [], []⟩).first + position % 16

def weightAt₁ (wave : Fin 4) (position : Nat) : Id → Bool :=
  again₁.1.regs.graph.weightFits (scoring₁ wave) (leftRow position) (dotAt scores₁ position)
def gradientAt₁ (wave : Fin 4) (position : Nat) : Id → Bool :=
  again₁.1.regs.graph.gradientFits (scoring₁ wave) (leftRow position) (dotAt outputs₁ position)
      (weightAt₁ wave position)

theorem enterPlan_held : enterPlan.held = [] := rfl
theorem firstPlan_held : firstPlan.held = heldFirst := by kernel_rfl
theorem firstPlan_weights : firstPlan.weights = positions tagP weightNodes ++ positions tagS gradientNodes₁ := by
    kernel_rfl

/-! ### Before the loop -/

theorem enterPlan_tidy : enterPlan.tidy = true := by kernel_rfl
theorem enter_tiles : ∀ wave : Fin 4, enterPlan.ok enter.1.regs.graph enter.2 (tableAt enterTables wave) wave = true :=
  every_wave (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem enter_gives : ∀ wave : Fin 4, enter.1.regs.gives (tableAt enterTables wave) enterPlan.factors wave heldFirst =
    true :=
  every_wave (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem enter_clears : ∀ wave : Fin 4, enter.1.regs.clears (tableAt enterTables wave) sumRegisters₁ = true :=
  every_wave (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem enter_scale : enter.1.regs.keepsScalar 8 = true := by kernel_rfl

/-! ### A pass -/

theorem firstPlan_tidy : firstPlan.tidy = true := by kernel_rfl
theorem again₁_tiles : ∀ wave : Fin 4, firstPlan.ok again₁.1.regs.graph again₁.2 (tableAt again₁Tables wave) wave =
    true := by
  refine every_wave ?_ ?_ ?_ ?_ <;>
  · unfold RunPlan.ok
    refine all_of_chunks 2 4 (by kernel_rfl) fun k small => ?_
    match k, small with
    | 0, _ => show _ = true; kernel_rfl
    | 1, _ => show _ = true; kernel_rfl
    | 2, _ => show _ = true; kernel_rfl
    | 3, _ => show _ = true; kernel_rfl
theorem again₁_weights : ∀ wave : Fin 4,
    ((positions tagP weightNodes).all fun entry => weightAt₁ wave entry.2.2 entry.1) = true :=
  every_wave (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem again₁_gradients : ∀ wave : Fin 4,
    ((positions tagS gradientNodes₁).all fun entry => gradientAt₁ wave entry.2.2 entry.1) = true :=
  every_wave (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem again₁_keeps : again₁.1.regs.keeps (heldFirst.map (·.1)) = true := by kernel_rfl
theorem again₁_scale : again₁.1.regs.keepsScalar 8 = true := by kernel_rfl
theorem scores₁_cleared : scores₁.all (·.cleared again₁.1.regs.graph) = true := by kernel_rfl
theorem outputs₁_cleared : outputs₁.all (·.cleared again₁.1.regs.graph) = true := by kernel_rfl
theorem valueSums_adds : (valueSums.zip [34, 50]).all (fun entry => again₁.1.regs.adds entry.1 entry.2) = true := by
    kernel_rfl
theorem keySums_adds : (keySums.zip [18, 2]).all (fun entry => again₁.1.regs.adds entry.1 entry.2) = true := by
    kernel_rfl
/-- The last pass changes the registers like the others. -/
theorem exit₁_registers : exit₁.1.regs = again₁.1.regs := by kernel_rfl
theorem exit₁_interval : exit₁.1.interval = again₁.1.interval := by kernel_rfl

end AMDGPU.Symbolic.Replay.Loops950
