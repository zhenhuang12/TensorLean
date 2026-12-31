import AMDGPU.Frontend.InstrSpec
import AMDGPU.Frontend.Programs.AttnFwd942
import AMDGPU.Frontend.Programs.AttnFwd950
import AMDGPU.Frontend.Programs.BwdNoncausal942
import AMDGPU.Frontend.Programs.BwdNoncausal950
import AMDGPU.Frontend.Programs.BwdPreprocess942
import AMDGPU.Frontend.Programs.BwdPreprocess950

/-! The instruction table of a kernel is the decoding of its words. -/

namespace AMDGPU.Frontend

/-- A decoding that succeeds has one, two or four words. -/
def Short (result : Result (Instr × Nat)) : Prop :=
  ∀ instr size, result = .ok (instr, size) → size = 1 ∨ size = 2 ∨ size = 4

theorem Short.ite {condition : Prop} [Decidable condition] {first second : Result (Instr × Nat)}
    (yes : Short first) (no : Short second) : Short (if condition then first else second) := by
  split <;> assumption

theorem Short.one (first : Result Instr) : Short (do return (← first, 1)) := by
  intro instr size h; cases first <;> cases h; exact .inl rfl

theorem Short.two (first : Result Instr) : Short (do return (← first, 2)) := by
  intro instr size h; cases first <;> cases h; exact .inr (.inl rfl)

theorem Short.four (first : Result Instr) : Short (do return (← first, 4)) := by
  intro instr size h; cases first <;> cases h; exact .inr (.inr rfl)

theorem Short.error (message : String) : Short (.error message) := by
  intro instr size h; cases h

theorem instruction_size {target : Target} {word : Nat} {rest : List Nat} {instr : Instr} {size : Nat}
    (decoded : Decode.instruction target word rest = .ok (instr, size)) : size = 1 ∨ size = 2 ∨ size = 4 := by
  refine (?_ : Short (Decode.instruction target word rest)) instr size decoded
  unfold Decode.instruction
  rcases rest with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;> dsimp only [List.head?] <;>
    repeat' first
      | apply Short.one
      | apply Short.two
      | apply Short.four
      | apply Short.error
      | apply Short.ite

theorem table_entries {target : Target} : ∀ {words : List Nat} {offset skip : Nat} {table : Table},
    Decode.table target offset skip words = .ok table →
      table.length = words.length ∧ skip ≤ words.length ∧
      (∀ pc < skip, table[pc]? = some none) ∧
      (skip = words.length ∨ (Decode.program table skip).isSome) ∧
      ∀ pc instr size, Decode.program table pc = some (instr, size) →
        (size = 1 ∨ size = 2 ∨ size = 4) ∧ pc + size ≤ words.length ∧
        (∃ word rest, words.drop pc = word :: rest ∧
          Decode.instruction target word rest = .ok (instr, size)) ∧
        (∀ inside, pc < inside → inside < pc + size → Decode.program table inside = none) ∧
        (pc + size = words.length ∨ (Decode.program table (pc + size)).isSome) := by
  intro words
  induction words with
  | nil =>
    intro offset skip table decoded
    cases skip with
    | zero => cases decoded; simp [Decode.program]
    | succ => cases decoded
  | cons word words ih =>
    intro offset skip table decoded
    have shift : ∀ (first : Option (Instr × Nat)) (rest : Table) pc,
        Decode.program (first :: rest) (pc + 1) = Decode.program rest pc := fun _ _ _ => rfl
    cases skip with
    | succ skip =>
      obtain ⟨rest, later, decoded⟩ := Result.bind_ok decoded
      cases decoded
      obtain ⟨length, fits, skipped, next, entries⟩ := ih later
      refine ⟨by simp [length], by simp; omega, fun pc small => ?_, ?_, fun pc instr size fetch => ?_⟩
      · cases pc with
        | zero => rfl
        | succ pc => exact skipped pc (by omega)
      · rw [shift]; simpa using next
      · cases pc with
        | zero => cases fetch
        | succ pc =>
          obtain ⟨sizes, inside, at_, gap, follows⟩ := entries pc instr size fetch
          refine ⟨sizes, by simp; omega, at_, fun j after before => ?_, ?_⟩
          · obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
            exact gap j (by omega) (by omega)
          · rw [Nat.add_right_comm, shift]; simpa [Nat.add_right_comm] using follows
    | zero =>
      simp only [Decode.table] at decoded
      split at decoded
      · cases decoded
      · rename_i entry first
        obtain ⟨rest, later, decoded⟩ := Result.bind_ok decoded
        cases decoded
        obtain ⟨own, ownSize⟩ := entry
        have sizes := instruction_size first
        obtain ⟨length, fits, skipped, next, entries⟩ := ih later
        dsimp only at fits skipped next
        refine ⟨by simp [length], by simp, by simp, .inr rfl, fun pc instr size fetch => ?_⟩
        cases pc with
        | zero =>
          cases fetch
          refine ⟨sizes, by simp; omega, ⟨word, words, rfl, first⟩, fun j after before => ?_, ?_⟩
          · obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
            rw [shift, Decode.program, skipped j (by omega)]; rfl
          · obtain ⟨smaller, same⟩ : ∃ i, ownSize = i + 1 := ⟨ownSize - 1, by omega⟩
            subst same
            rw [Nat.zero_add, shift]; simpa using next
        | succ pc =>
          obtain ⟨sizes, inside, at_, gap, follows⟩ := entries pc instr size fetch
          refine ⟨sizes, by simp; omega, at_, fun j after before => ?_, ?_⟩
          · obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
            exact gap j (by omega) (by omega)
          · rw [Nat.add_right_comm, shift]; simpa [Nat.add_right_comm] using follows

theorem table_expected : TableExpected := by
  intro target words table read
  obtain ⟨entries, decoded, read⟩ := Result.bind_ok read
  cases read
  obtain ⟨length, _, _, first, entries⟩ := table_entries decoded
  refine ⟨length, first.imp (fun none => ?_) id, entries⟩
  exact List.length_eq_zero_iff.1 none.symm

theorem code_expected : CodeExpected := by
  intro k table checked
  unfold Kernel.checkedCode at checked
  obtain ⟨entries, decoded, checked⟩ := Result.bind_ok checked
  obtain ⟨_, _, checked⟩ := Result.bind_ok checked
  obtain ⟨_, starts, checked⟩ := Result.bind_ok checked
  obtain ⟨_, _, checked⟩ := Result.bind_ok checked
  cases checked
  refine ⟨decoded, fun pc entry => ?_⟩
  obtain ⟨_, here⟩ := Option.isSome_iff_exists.1 (forM_require starts pc entry)
  have found := Option.join_eq_some_iff.1 here
  obtain ⟨padding, whole⟩ := withoutPadding_prefix table
  rw [whole, Decode.program,
    List.getElem?_append_left (List.getElem?_eq_some_iff.1 found).1, found]
  rfl

/-- The tally of a loaded file is that of its literal table. -/
theorem captured_tally {file : File} {program : Loaded} (loaded : file.load = .ok program) :
    capturedTally file = .ok (tally program.table) := by
  unfold capturedTally
  rw [loaded_kernel loaded]
  change (program.kernel.code >>= _) = _
  rw [loaded_code loaded]
  rfl

set_option Elab.async false
set_option maxHeartbeats 8000000

-- Decoding recurses once for each word, and the longest kernel has 5392.
set_option maxRecDepth 100000

theorem captured_instructions_expected : CapturedInstructionsExpected :=
  ⟨(captured_tally Captures.attnFwd950_loaded).trans (by decide +kernel),
    (captured_tally Captures.bwdPreprocess950_loaded).trans (by decide +kernel),
    (captured_tally Captures.bwdNoncausal950_loaded).trans (by decide +kernel),
    (captured_tally Captures.attnFwd942_loaded).trans (by decide +kernel),
    (captured_tally Captures.bwdPreprocess942_loaded).trans (by decide +kernel),
    (captured_tally Captures.bwdNoncausal942_loaded).trans (by decide +kernel)⟩

theorem wrong_instructions_expected : WrongInstructionsExpected := by
  decide_each [WrongInstructionsExpected, capturedCode]

theorem wrong_target_expected : WrongTargetExpected := by
  unfold WrongTargetExpected; decide_parts

end AMDGPU.Frontend
