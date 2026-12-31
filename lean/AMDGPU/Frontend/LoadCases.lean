import AMDGPU.Frontend.LoadSpec

/-! What a certificate loads is what the file holds. -/

namespace AMDGPU.Frontend

theorem get_ok {α : Type} : ∀ {result : Result α} (accepted : result.isOk = true),
    result = .ok (result.get accepted)
  | .ok _, _ => rfl

theorem mapM_translate {table : Table} : ∀ {entries : List Nat} {structured : List (Nat × Stmt)},
    entries.mapM (fun entry => return (entry, ← translate table entry)) = .ok structured →
      structured.map (·.1) = entries ∧
        ∀ entry ∈ structured, translate table entry.1 = .ok entry.2 := by
  intro entries
  induction entries with
  | nil => intro structured made; cases made; simp
  | cons first rest ih =>
    intro structured made
    rw [List.mapM_cons] at made
    obtain ⟨own, here, made⟩ := Result.bind_ok made
    obtain ⟨statement, found, here⟩ := Result.bind_ok here
    cases here
    obtain ⟨later, tail, made⟩ := Result.bind_ok made
    cases made
    obtain ⟨names, all⟩ := ih tail
    refine ⟨by simp [names], fun entry member => ?_⟩
    rcases List.mem_cons.1 member with rfl | member
    · exact found
    · exact all entry member

theorem load_expected : LoadExpected := by
  intro file accepted
  have made := get_ok accepted
  generalize file.load.get accepted = program at made
  unfold File.load at made
  obtain ⟨kernel, only, made⟩ := Result.bind_ok made
  obtain ⟨table, code, made⟩ := Result.bind_ok made
  obtain ⟨structured, statements, made⟩ := Result.bind_ok made
  cases made
  refine ⟨?_, code, mapM_translate statements⟩
  unfold File.onlyKernel at only
  obtain ⟨names, found, only⟩ := Result.bind_ok only
  split at only
  · exact ⟨_, found, only⟩
  · cases only

-- Decoding recurses once for each word, and the longest kernel has 5392.
set_option maxRecDepth 100000

set_option maxHeartbeats 8000000 in
theorem captured_loads_expected : CapturedLoadsExpected := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem wrong_loads_expected : WrongLoadsExpected := by
  unfold WrongLoadsExpected; decide +kernel

end AMDGPU.Frontend
