import AMDGPU.Lowering.Contract.Lower
import AMDGPU.Lowering.Contract.LoweredSpecSpec

namespace AMDGPU.Lowering.Contract

theorem word_at (memory : Memory) (base index : ℕ) (value : ℤ) :
    (0 ≤ (base : ℤ) + index * (4 : ℕ) ∧
      loadInt memory ((base : ℤ) + index * (4 : ℕ)).toNat .w32 true = value) ↔
      element memory base index = value := by
  rw [show ((base : ℤ) + index * (4 : ℕ)).toNat = base + 4 * index by omega, loadInt_word, element]
  exact and_iff_right (by positivity)

theorem loadNat_address (L : Dispatch) (offset : ℕ) :
    loadNat L.kernarg offset 8 = address L offset := loadNat_double _ _

theorem launch_holds_expected : LaunchHoldsExpected := by
  intro n L memory y x a
  amd_lowered_simp [updateSpec, updateBinding, wordsAt]
  simp only [loadNat_address, word_at]
  rw [loadInt_word]

theorem exit_holds_expected : ExitHoldsExpected := by
  intro n L memory y x a
  amd_lowered_simp [updateSpec, updateBinding, wordsAt]
  simp only [loadNat_address, word_at]
  exact and_congr_right fun _ => word_at memory (address L 16) 0 _

theorem computes_expected : ComputesExpected := by
  intro n L before after a y x
  simp only [Computes, Prod.forall, launch_holds_expected _ _ _ _ _ _, exit_holds_expected _ _ _ _ _ _]
  constructor
  · intro right positive
    exact right y a x ⟨positive, fun _ => rfl, rfl, fun _ => rfl⟩
  · rintro right y' a' x' ⟨positive, sameY, sameA, sameX⟩
    obtain rfl : y = y' := funext sameY
    obtain rfl : x = x' := funext sameX
    subst sameA
    exact right positive

theorem launch_meaning_expected : LaunchMeaningExpected := by
  intro 𝕜 State In Out _ _ spec layout binding L state input memory given
  simp [LaunchHolds, given, lower]

theorem exit_meaning_expected : ExitMeaningExpected := by
  intro 𝕜 State In Out μ _ _ _ spec layout binding L state input memory given
  simp [ExitHolds, given, lower]

theorem computes_meaning_expected : ComputesMeaningExpected := fun _ _ _ _ _ _ _ _ _ _ _ _ _ =>
  Iff.rfl

theorem number_at (memory : Memory) (L : Dispatch) (offset index : ℕ) (x : ℝ) :
    (0 ≤ (loadNat L.kernarg offset 8 : ℤ) + (index : ℤ) * ((4 : ℕ) : ℤ) ∧
      ∃ value, floatValue .fp32 (loadNat memory
        ((loadNat L.kernarg offset 8 : ℤ) + (index : ℤ) * ((4 : ℕ) : ℤ)).toNat 4) = some value ∧
          value.cast = ExtReal.ofReal x) ↔
      ∃ stored : ℚ, (stored : ℝ) = x ∧ HoldsNumber memory (address L offset) index stored := by
  have place : ((loadNat L.kernarg offset 8 : ℤ) + (index : ℤ) * ((4 : ℕ) : ℤ)).toNat =
      address L offset + 4 * index := by
    rw [loadNat_address]
    omega
  rw [stored_real, place, loadNat_word]
  exact and_iff_right (by positivity)

theorem float_computes_expected : FloatComputesExpected := by
  intro n tol floor L before after
  unfold Computes
  amd_lowered_simp [accumulateSpec, accumulateBinding, floatsAt]
  simp only [number_at, exists_stored]
  constructor
  · intro right y x holdsY holdsX j
    obtain ⟨stored, holds, close⟩ := right (fun j => y j) (fun j => x j)
      ⟨fun j => ⟨y j, rfl, holdsY j⟩, fun j => ⟨x j, rfl, holdsX j⟩⟩ j
    exact ⟨stored, holds, by exact_mod_cast close⟩
  · rintro right y x ⟨holdsY, holdsX⟩ j
    choose y' sameY holdsY using holdsY
    choose x' sameX holdsX using holdsX
    obtain ⟨stored, holds, close⟩ := right y' x' holdsY holdsX j
    refine ⟨stored, holds, ?_⟩
    rw [← sameY, ← sameX]
    exact_mod_cast close

theorem no_layout_expected : NoLayoutExpected := by
  intro State In Out spec binding L state input memory missing
  simp [LaunchHolds, ExitHolds, missing]

end AMDGPU.Lowering.Contract
