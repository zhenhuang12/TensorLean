import AMDGPU.Frontend.KernelSpec
import AMDGPU.Frontend.LexCases

/-! A kernel is read from the bytes of its file. -/

namespace AMDGPU.Frontend

theorem requireEqual_ok {what : String} {offset descriptor metadata : Nat}
    (h : File.requireEqual what offset descriptor metadata = .ok ()) : descriptor = metadata :=
  beq_iff_eq.1 (require_ok h)

theorem kernel_expected : KernelExpected := by
  intro file name k read
  unfold File.kernel at read
  obtain ⟨id, target, read⟩ := Result.bind_ok read
  obtain ⟨sections, _, read⟩ := Result.bind_ok read
  obtain ⟨_, _, read⟩ := Result.bind_ok read
  obtain ⟨symbols, _, read⟩ := Result.bind_ok read
  obtain ⟨⟨function, text⟩, _, read⟩ := Result.bind_ok read
  obtain ⟨⟨object, _⟩, _, read⟩ := Result.bind_ok read
  dsimp only at read
  obtain ⟨_, _, read⟩ := Result.bind_ok read
  obtain ⟨_, aligned, read⟩ := Result.bind_ok read
  obtain ⟨_, whole, read⟩ := Result.bind_ok read
  obtain ⟨offset, _, read⟩ := Result.bind_ok read
  obtain ⟨_, _, read⟩ := Result.bind_ok read
  obtain ⟨_, _, read⟩ := Result.bind_ok read
  obtain ⟨start, _, read⟩ := Result.bind_ok read
  obtain ⟨descriptorFile, sliced, read⟩ := Result.bind_ok read
  obtain ⟨descriptor, decoded, read⟩ := Result.bind_ok read
  obtain ⟨_, _, read⟩ := Result.bind_ok read
  obtain ⟨_, _, read⟩ := Result.bind_ok read
  obtain ⟨entries, _, read⟩ := Result.bind_ok read
  split at read
  swap
  · cases read
  rename_i metadata only
  obtain ⟨_, chosen, read⟩ := Result.bind_ok read
  cases chosen
  obtain ⟨_, group, read⟩ := Result.bind_ok read
  obtain ⟨_, privates, read⟩ := Result.bind_ok read
  obtain ⟨_, kernarg, read⟩ := Result.bind_ok read
  obtain ⟨_, wave, read⟩ := Result.bind_ok read
  obtain ⟨_, _, read⟩ := Result.bind_ok read
  obtain ⟨_, _, read⟩ := Result.bind_ok read
  obtain ⟨code, codeSliced, read⟩ := Result.bind_ok read
  cases read
  obtain ⟨descriptorFits, descriptorSize, descriptorBytes⟩ := slice_expected _ _ _ _ sliced
  obtain ⟨codeFits, codeSize, codeBytes⟩ := slice_expected _ _ _ _ codeSliced
  obtain ⟨_, wordCount, _, wordBytes⟩ := lists_expected code
  refine ⟨rfl, target, beq_iff_eq.1 (require_ok aligned), ?_, fun i small => ?_,
    ⟨start, descriptorFits, ?_⟩, ?_, requireEqual_ok group, requireEqual_ok privates,
    requireEqual_ok kernarg, ?_⟩
  · dsimp only; omega
  · dsimp only at small ⊢
    rw [wordBytes i (by omega), codeBytes _ _ (by omega)]
  · have same : descriptorFile.bits = file.field start 64 := by
      obtain ⟨bits, taken, made⟩ := Result.bind_ok sliced
      cases made
      exact ((read_expected _ _ _ _).1 taken).2
    rw [← same]; exact decoded
  · have := congrArg (metadata ∈ ·) only
    simp only [List.mem_filter, List.mem_singleton, eq_iff_iff, iff_true, beq_iff_eq] at this
    exact this.2
  · have := requireEqual_ok wave
    rw [← this]
    cases id.target <;> rfl

theorem captured_kernels_expected : CapturedKernelsExpected := by
  unfold CapturedKernelsExpected; decide +kernel

set_option maxHeartbeats 4000000 in
theorem wrong_kernels_expected : WrongKernelsExpected := by
  unfold WrongKernelsExpected; decide +kernel

set_option maxHeartbeats 4000000 in
theorem wrong_names_expected : WrongNamesExpected := by
  unfold WrongNamesExpected; decide +kernel

theorem kernel_names_expected : KernelNamesExpected := by
  unfold KernelNamesExpected; decide +kernel

end AMDGPU.Frontend
