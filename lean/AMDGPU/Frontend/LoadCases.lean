import AMDGPU.Frontend.LoadSpec
import AMDGPU.Frontend.Programs.AttnFwd942
import AMDGPU.Frontend.Programs.AttnFwd950
import AMDGPU.Frontend.Programs.BwdNoncausal942
import AMDGPU.Frontend.Programs.BwdNoncausal950
import AMDGPU.Frontend.Programs.BwdPreprocess942
import AMDGPU.Frontend.Programs.BwdPreprocess950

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

theorem kernel_load {kernel : Kernel} {program : Loaded} (made : kernel.load = .ok program) :
    program.kernel = kernel ∧ kernel.checkedCode = .ok program.table ∧
    program.structured.map (·.1) = kernel.entryPoints ∧
    ∀ entry ∈ program.structured, translate program.table entry.1 = .ok entry.2 := by
  unfold Kernel.load at made
  obtain ⟨table, code, made⟩ := Result.bind_ok made
  obtain ⟨structured, statements, made⟩ := Result.bind_ok made
  cases made
  exact ⟨rfl, code, mapM_translate statements⟩

theorem load_kernel_expected : LoadKernelExpected := by
  intro file name accepted
  obtain ⟨kernel, read, made⟩ := Result.bind_ok (get_ok accepted)
  obtain ⟨same, checked⟩ := kernel_load made
  dsimp only
  rw [same]
  exact ⟨read, checked⟩

theorem load_expected : LoadExpected := by
  intro file accepted
  obtain ⟨kernel, only, made⟩ := Result.bind_ok (get_ok accepted)
  obtain ⟨same, checked⟩ := kernel_load made
  dsimp only
  rw [same]
  refine ⟨?_, checked⟩
  unfold File.onlyKernel at only
  obtain ⟨names, found, only⟩ := Result.bind_ok only
  split at only
  · exact ⟨_, found, only⟩
  · cases only

theorem isOk_of_eq {α : Type} {result : Result α} {value : α} (same : result = .ok value) :
    result.isOk = true := by rw [same]; rfl

theorem captured_loads_expected : CapturedLoadsExpected :=
  ⟨isOk_of_eq Captures.attnFwd950_loaded, isOk_of_eq Captures.bwdPreprocess950_loaded,
    isOk_of_eq Captures.bwdNoncausal950_loaded, isOk_of_eq Captures.attnFwd942_loaded,
    isOk_of_eq Captures.bwdPreprocess942_loaded, isOk_of_eq Captures.bwdNoncausal942_loaded⟩

set_option maxRecDepth 100000 in
theorem wrong_loads_expected : WrongLoadsExpected := by
  unfold WrongLoadsExpected; decide +kernel

end AMDGPU.Frontend
