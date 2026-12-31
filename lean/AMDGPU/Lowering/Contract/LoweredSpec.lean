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

theorem no_layout_expected : NoLayoutExpected := by
  intro State In Out spec binding L state input memory missing
  simp [LaunchHolds, ExitHolds, missing]

end AMDGPU.Lowering.Contract
