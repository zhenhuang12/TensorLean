import AMDGPU.Symbolic.Replay.BwdFused950FirstPass

/-!
The first loop of the fused backward kernel of gfx950, which adds `DK` and `DV`: the products of a pass.
-/

namespace AMDGPU.Symbolic.Replay.Loops950

set_option maxRecDepth 1000000

/-! ### Products of a pass -/

theorem scores₁_chained : scores₁.all (·.chained again₁.1.regs.graph 8) = true := by kernel_rfl
theorem scores₁_fits_0 : ∀ wave : Fin 4, (scores₁.getD 0 ⟨0, [], []⟩).fits again₁.1.regs.graph
    (tableAt again₁Tables wave) firstPlan.factors wave
    8 (dotLeft tagQ 0) (dotRight tagK wave) = true :=
  every_wave (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem scores₁_fits_1 : ∀ wave : Fin 4, (scores₁.getD 1 ⟨0, [], []⟩).fits again₁.1.regs.graph
    (tableAt again₁Tables wave) firstPlan.factors wave
    8 (dotLeft tagQ 1) (dotRight tagK wave) = true :=
  every_wave (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem outputs₁_chained : outputs₁.all (·.chained again₁.1.regs.graph 8) = true := by kernel_rfl
theorem outputs₁_fits_0 : ∀ wave : Fin 4, (outputs₁.getD 0 ⟨0, [], []⟩).fits again₁.1.regs.graph
    (tableAt again₁Tables wave) firstPlan.factors wave
    8 (dotLeft tagO 0) (dotRight tagV wave) = true :=
  every_wave (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem outputs₁_fits_1 : ∀ wave : Fin 4, (outputs₁.getD 1 ⟨0, [], []⟩).fits again₁.1.regs.graph
    (tableAt again₁Tables wave) firstPlan.factors wave
    8 (dotLeft tagO 1) (dotRight tagV wave) = true :=
  every_wave (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem valueSums_chained : valueSums.all (·.chained again₁.1.regs.graph 4) = true := by kernel_rfl
theorem valueSums_fits_0 : ∀ wave : Fin 4, (valueSums.getD 0 ⟨0, [], []⟩).fits again₁.1.regs.graph
    (tableAt again₁Tables wave) firstPlan.factors wave
    4 (sumLeft tagO wave 0) (sumRight tagP wave) = true :=
  every_wave (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem valueSums_fits_1 : ∀ wave : Fin 4, (valueSums.getD 1 ⟨0, [], []⟩).fits again₁.1.regs.graph
    (tableAt again₁Tables wave) firstPlan.factors wave
    4 (sumLeft tagO wave 1) (sumRight tagP wave) = true :=
  every_wave (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem keySums_chained : keySums.all (·.chained again₁.1.regs.graph 4) = true := by kernel_rfl
theorem keySums_fits_0 : ∀ wave : Fin 4, (keySums.getD 0 ⟨0, [], []⟩).fits again₁.1.regs.graph
    (tableAt again₁Tables wave) firstPlan.factors wave
    4 (sumLeft tagQ wave 0) (sumRight tagS wave) = true :=
  every_wave (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem keySums_fits_1 : ∀ wave : Fin 4, (keySums.getD 1 ⟨0, [], []⟩).fits again₁.1.regs.graph
    (tableAt again₁Tables wave) firstPlan.factors wave
    4 (sumLeft tagQ wave 1) (sumRight tagS wave) = true :=
  every_wave (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

end AMDGPU.Symbolic.Replay.Loops950
