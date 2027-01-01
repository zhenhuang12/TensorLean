import AMDGPU.Frontend.KernelBytesCases
import AMDGPU.Frontend.LaunchAbiSpec
import AMDGPU.Frontend.Stages

/-! The launch interface of a kernel is the one its descriptor describes. -/

namespace AMDGPU.Frontend

theorem abi_expected : AbiExpected := by
  intro file name k addedLds abi read made
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, group, private_, kernarg, _, _, _, _, ⟨_, _, _, _, _, count, few, _, inside, _⟩, _⟩
    :=
    kernel_expected file name k read
  unfold Kernel.abi at made
  obtain ⟨hidden, _, made⟩ := Result.bind_ok made
  split at made
  swap
  · cases made
  cases made
  have entered : (if k.descriptor.preloadWords = 0 then 0 else 0 + 64) = k.preloadedEntry := by
    simp [Kernel.preloadedEntry]
  have inside : 4 * (k.descriptor.preloadOffset + k.descriptor.preloadWords) ≤
      k.metadata.kernargBytes := by
    rcases kernarg with unspecified | same <;> omega
  refine ⟨rfl, rfl, by dsimp only; rw [group], private_, rfl, fun L => ?_, few, inside, rfl, entered,
    fun pc => ?_⟩
  · rw [count]
    simp only [Lowering.Abi.userWords, Lowering.Abi.pointerWords, Lowering.Abi.preloadWords,
      Lowering.halves, List.length_append, List.length_map,
      List.length_range]
    cases k.descriptor.dispatchPtr <;> cases k.descriptor.queuePtr <;>
      cases k.descriptor.kernargPtr <;> cases k.descriptor.dispatchId <;>
      cases k.descriptor.privateSizeSgpr <;> simp
  · rw [Kernel.entryPoints, List.mem_eraseDups]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨.plain, rfl⟩
      · exact ⟨.preloading, entered⟩
    · rintro ⟨firmware, rfl⟩
      cases firmware
      · exact .inl rfl
      · exact .inr entered

set_option Elab.async false
set_option maxHeartbeats 8000000

theorem same_abi_expected : SameAbiExpected := by
  decide_each [SameAbiExpected]

theorem captured_abi_expected : CapturedAbiExpected := by
  decide_each [CapturedAbiExpected]

theorem binding_fits_expected : BindingFitsExpected := by
  decide_each [BindingFitsExpected]

theorem wrong_hidden_expected : WrongHiddenExpected := by
  unfold WrongHiddenExpected; decide +kernel

end AMDGPU.Frontend
