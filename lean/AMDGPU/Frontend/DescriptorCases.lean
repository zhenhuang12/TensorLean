import AMDGPU.Frontend.DescriptorSpec
import AMDGPU.Frontend.ModeFields
import AMDGPU.Frontend.Programs.AttnFwd942
import AMDGPU.Frontend.Programs.AttnFwd950
import AMDGPU.Frontend.Programs.BwdNoncausal942
import AMDGPU.Frontend.Programs.BwdNoncausal950
import AMDGPU.Frontend.Programs.BwdPreprocess942
import AMDGPU.Frontend.Programs.BwdPreprocess950

/-! The modes and register counts of the descriptor are read and checked as expected. -/

namespace AMDGPU.Frontend

theorem covered_of_decode {start bits : Nat} {d : Descriptor}
    (read : Descriptor.decode start bits = .ok d) :
    Launch.Covered bits ∧ d.registers = Launch.Allocation.ofBits bits ∧
      d.mode = .ofDescriptor (bits >>> 384 % 2 ^ 32) := by
  unfold Descriptor.decode at read
  obtain ⟨_, _, read⟩ := Result.bind_ok read
  obtain ⟨_, _, read⟩ := Result.bind_ok read
  obtain ⟨_, modes, read⟩ := Result.bind_ok read
  constructor
  · unfold Descriptor.requireModes at modes
    split at modes
    · cases modes
    · rename_i none
      exact (Launch.unsupported_none bits).1 none
  · repeat replace read := (Result.bind_ok read).choose_spec.2
    cases read
    exact ⟨rfl, rfl⟩

theorem modes_expected : ModesExpected := by
  intro start bits d read
  obtain ⟨⟨modes, scalar, vector⟩, registers, mode⟩ := covered_of_decode read
  rw [registers, mode, Nat.shiftRight_eq_div_pow, mode_fields]
  simp only [Launch.modes, List.forall_mem_cons, Launch.field, Nat.shiftRight_eq_div_pow] at modes
  simp only [List.mem_cons, List.not_mem_nil, or_false, false_implies, implies_true, and_true] at modes
  simp only [Launch.Allocation.ofBits, Launch.field, Nat.shiftRight_eq_div_pow] at scalar vector ⊢
  obtain ⟨_, split, _, _, round, roundWide, denorm, denormWide, _, clamp, _, ieee, _, _, overflow, _⟩ := modes
  have low (word : Nat) : word % 2 ^ 32 % 2 ^ 6 = word % 2 ^ 6 := Nat.mod_mod_of_dvd _ (by decide)
  have field := word_field bits 384
  have four : ∀ n : Nat, n % 4 = n % 2 ^ 2 := fun _ => rfl
  have one : ∀ n : Nat, n % 2 = n % 2 ^ 1 := fun _ => rfl
  simp only [four, one]
  rw [field 12 2 (by omega), field 14 2 (by omega), field 16 2 (by omega), field 18 2 (by omega),
    field 21 1 (by omega), field 23 1 (by omega), field 26 1 (by omega), field 6 4 (by omega),
    word_field bits 352 16 1 (by omega), low, low, four_fields bits 396]
  simp only [Nat.reduceAdd] at round roundWide denorm denormWide overflow split scalar ⊢
  rw [round, roundWide, denormWide, overflow]
  exact ⟨rfl, rfl, denorm, rfl, by simp, rfl, split, trivial, trivial, trivial, scalar, vector⟩

theorem registers_expected : RegistersExpected := by
  intro k table checked pc instr size fetch
  unfold Kernel.checkedCode at checked
  obtain ⟨entries, _, checked⟩ := Result.bind_ok checked
  obtain ⟨_, registers, checked⟩ := Result.bind_ok checked
  obtain ⟨_, _, checked⟩ := Result.bind_ok checked
  obtain ⟨_, _, checked⟩ := Result.bind_ok checked
  cases checked
  have member : some (instr, size) ∈ table :=
    List.mem_of_getElem? (Option.join_eq_some_iff.1 fetch)
  obtain ⟨scalar, vector⟩ := allocated_of_checkRegisters registers instr size member
  refine ⟨fun r used => ?_, fun r used => ?_⟩
  · have found := scalar r used
    unfold hasScalar isSpecial at found
    rcases (Bool.or_eq_true ..).mp found with special | ordinary
    · exact .inl (List.contains_iff_mem.1 special)
    · exact .inr (of_decide_eq_true ordinary)
  · have found := vector r used
    unfold hasVector at found
    by_cases plain : r < accReg
    · rw [ite_eq_left plain] at found
      exact .inl ⟨plain, of_decide_eq_true found⟩
    rw [ite_eq_right plain] at found
    by_cases accumulation : r < scratchReg
    · rw [ite_eq_left accumulation] at found
      exact .inr (.inl ⟨Nat.le_of_not_lt plain, accumulation, (of_decide_eq_true found).2⟩)
    · rw [ite_eq_right accumulation] at found
      exact .inr (.inr ⟨Nat.le_of_not_lt accumulation, of_decide_eq_true found⟩)

theorem captured_descriptors_expected : CapturedDescriptorsExpected := by
  unfold CapturedDescriptorsExpected; decide +kernel

theorem code_accepted {file : File} {program : Loaded} (loaded : file.load = .ok program) :
    codeAccepted file = true := by
  unfold codeAccepted
  rw [loaded_kernel loaded]
  change (program.kernel.checkedCode).isOk = _
  rw [loaded_checked loaded]
  rfl

theorem register_error {file : File} {program : Loaded} (loaded : file.load = .ok program)
    (a : Launch.Allocation) : registerError file a = errorOf (checkRegisters a
      program.kernel.descriptor.privateBytes program.table.length program.table) := by
  unfold registerError
  rw [loaded_kernel loaded]
  change errorOf (program.kernel.code >>= _) = _
  rw [loaded_code loaded]
  rfl

set_option Elab.async false
set_option maxHeartbeats 8000000

-- Decoding recurses once for each word, and the longest kernel has 5392.
set_option maxRecDepth 100000

-- Each part decodes a whole kernel.
theorem captured_code_expected : CapturedCodeExpected := by
  unfold CapturedCodeExpected capturedDescriptors
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨code_accepted Captures.attnFwd950_loaded,
    code_accepted Captures.bwdPreprocess950_loaded,
    code_accepted Captures.bwdNoncausal950_loaded,
    code_accepted Captures.attnFwd942_loaded,
    code_accepted Captures.bwdPreprocess942_loaded,
    code_accepted Captures.bwdNoncausal942_loaded⟩

theorem wrong_modes_expected : WrongModesExpected := by
  unfold WrongModesExpected; decide +kernel

theorem accepted_modes_expected : AcceptedModesExpected := by
  unfold AcceptedModesExpected; decide +kernel

theorem reserved_bits_expected : ReservedBitsExpected := by
  unfold ReservedBitsExpected; decide +kernel

theorem wrong_counts_expected : WrongCountsExpected := by
  unfold WrongCountsExpected; decide +kernel

-- Each part decodes a whole kernel.
theorem wrong_registers_expected : WrongRegistersExpected :=
  ⟨(register_error Captures.bwdPreprocess950_loaded _).trans (by decide +kernel),
    (register_error Captures.bwdPreprocess950_loaded _).trans (by decide +kernel),
    (register_error Captures.bwdPreprocess942_loaded _).trans (by decide +kernel),
    (register_error Captures.bwdPreprocess950_loaded _).trans (by decide +kernel),
    (register_error Captures.bwdPreprocess942_loaded _).trans (by decide +kernel),
    (register_error Captures.attnFwd950_loaded _).trans (by decide +kernel),
    (register_error Captures.attnFwd942_loaded _).trans (by decide +kernel),
    (register_error Captures.bwdNoncausal950_loaded _).trans (by decide +kernel),
    (register_error Captures.bwdNoncausal942_loaded _).trans (by decide +kernel)⟩

theorem special_registers_expected : SpecialRegistersExpected := by
  unfold SpecialRegistersExpected; decide +kernel

theorem edited_files_expected : EditedFilesExpected := by
  unfold EditedFilesExpected; decide +kernel

end AMDGPU.Frontend
