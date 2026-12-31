import AMDGPU.Frontend.KernelCases
import AMDGPU.Frontend.LaunchAbiSpec

/-! The launch interface of a kernel is the one its descriptor describes. -/

namespace AMDGPU.Frontend

theorem descriptor_counts {start bits : Nat} {d : Descriptor}
    (decoded : Descriptor.decode start bits = .ok d) :
    d.userSgprs = d.requestedSgprs ∧ d.userSgprs ≤ 16 ∧
      4 * (d.preloadOffset + d.preloadWords) ≤ d.kernargBytes := by
  unfold Descriptor.decode at decoded
  iterate 15 obtain ⟨_, _, decoded⟩ := Result.bind_ok decoded
  obtain ⟨_, sgprs, decoded⟩ := Result.bind_ok decoded
  obtain ⟨_, _, decoded⟩ := Result.bind_ok decoded
  obtain ⟨_, preload, decoded⟩ := Result.bind_ok decoded
  obtain ⟨_, _, decoded⟩ := Result.bind_ok decoded
  cases decoded
  have sgprs := require_ok sgprs
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at sgprs
  exact ⟨sgprs.1, sgprs.2, of_decide_eq_true (require_ok preload)⟩

theorem abi_expected : AbiExpected := by
  intro file name k addedLds abi read made
  obtain ⟨_, _, _, _, _, ⟨start, _, decoded⟩, _, group, _, kernarg, _⟩ :=
    kernel_expected file name k read
  obtain ⟨count, few, inside⟩ := descriptor_counts decoded
  unfold Kernel.abi at made
  obtain ⟨hidden, _, made⟩ := Result.bind_ok made
  split at made
  swap
  · cases made
  cases made
  have entered : (if k.descriptor.preloadWords = 0 then 0 else 0 + 64) = k.preloadedEntry := by
    simp [Kernel.preloadedEntry]
  refine ⟨kernarg, rfl, by dsimp only; rw [group], fun L => ?_, few, inside, rfl, entered,
    fun pc => ?_⟩
  · rw [count]
    simp only [Lowering.Abi.userWords, Lowering.Abi.pointerWords, Lowering.Abi.preloadWords,
      Lowering.halves, Descriptor.requestedSgprs, List.length_append, List.length_map,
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

theorem same_abi_expected : SameAbiExpected := by
  unfold SameAbiExpected; decide +kernel

theorem captured_abi_expected : CapturedAbiExpected := by
  unfold CapturedAbiExpected; decide +kernel

theorem binding_fits_expected : BindingFitsExpected := by
  unfold BindingFitsExpected; decide +kernel

theorem wrong_hidden_expected : WrongHiddenExpected := by
  unfold WrongHiddenExpected; decide +kernel

end AMDGPU.Frontend
