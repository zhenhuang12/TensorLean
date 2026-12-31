import AMDGPU.Frontend.DescriptorSpec

/-! The modes and register counts of the descriptor are read and checked as expected. -/

namespace AMDGPU.Frontend

/-- A successful step of a check, and what follows it. -/
theorem Result.bind_ok {α β : Type} {first : Result α} {next : α → Result β} {value : β}
    (h : first >>= next = .ok value) : ∃ middle, first = .ok middle ∧ next middle = .ok value := by
  cases first with
  | error => cases h
  | ok middle => exact ⟨middle, rfl, h⟩

theorem covered_of_decode {start bits : Nat} {d : Descriptor}
    (read : Descriptor.decode start bits = .ok d) :
    Launch.Covered bits ∧ d.registers = Launch.Allocation.ofBits bits := by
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
    rfl

theorem modes_expected : ModesExpected := by
  intro start bits d read
  obtain ⟨⟨modes, scalar, vector⟩, registers⟩ := covered_of_decode read
  rw [registers]
  simp only [Launch.modes, List.forall_mem_cons, Launch.field, Nat.shiftRight_eq_div_pow] at modes
  simp only [Launch.Allocation.ofBits, Launch.field, Nat.shiftRight_eq_div_pow] at scalar vector ⊢
  omega

theorem registers_expected : RegistersExpected := by
  intro k table checked pc instr size fetch
  unfold Kernel.checkedCode at checked
  obtain ⟨entries, _, checked⟩ := Result.bind_ok checked
  obtain ⟨_, registers, checked⟩ := Result.bind_ok checked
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

-- Decoding recurses once for each word, and the longest kernel has 5392.
set_option maxRecDepth 100000

-- Each part decodes a whole kernel.
set_option maxHeartbeats 4000000 in
theorem captured_code_expected : CapturedCodeExpected := by
  unfold CapturedCodeExpected capturedDescriptors
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem wrong_modes_expected : WrongModesExpected := by
  unfold WrongModesExpected; decide +kernel

theorem reserved_bits_expected : ReservedBitsExpected := by
  unfold ReservedBitsExpected; decide +kernel

theorem wrong_counts_expected : WrongCountsExpected := by
  unfold WrongCountsExpected; decide +kernel

-- Each part decodes a whole kernel.
set_option maxHeartbeats 4000000 in
theorem wrong_registers_expected : WrongRegistersExpected := by
  unfold WrongRegistersExpected
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem edited_files_expected : EditedFilesExpected := by
  unfold EditedFilesExpected; decide +kernel

end AMDGPU.Frontend
