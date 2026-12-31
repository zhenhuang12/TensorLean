import AMDGPU.Reconstruct.Sound
import AMDGPU.Reconstruct.SpacingSpec

/-! Every interleaving issues the instructions of each wave's path in order. -/

namespace AMDGPU

theorem Instr.spacedAfter_prefix {target : Target} (first : Instr) (elapsed : Nat)
    (list rest : List Instr) (spaced : spacedAfter target first elapsed (list ++ rest) = true) :
    spacedAfter target first elapsed list = true := by
  induction list generalizing elapsed with
  | nil => simp [spacedAfter]
  | cons second list ih =>
    simp only [List.cons_append, spacedAfter, Bool.and_eq_true, Bool.or_eq_true] at spaced ⊢
    exact spaced.imp_right fun here => ⟨here.1, ih _ here.2⟩

theorem Instr.wellSpaced_prefix {target : Target} (list rest : List Instr)
    (spaced : wellSpaced target (list ++ rest) = true) : wellSpaced target list = true := by
  induction list with
  | nil => rfl
  | cons first list ih =>
    simp only [List.cons_append, wellSpaced, Bool.and_eq_true] at spaced ⊢
    exact ⟨spacedAfter_prefix _ _ _ _ spaced.1, ih spaced.2⟩

namespace Plan

theorem issued_expected : IssuedExpected := by
  intro Group _ _ waves P program access start path V g i whole lists list m issued
  suffices ∃ interval n, Inv P .none path interval n m ∧ list <+: whole ∧
      list.length = passed (n g i) (m.wave g i) from this.elim fun _ ⟨_, _, inside, _⟩ => inside
  induction issued with
  | start =>
    refine ⟨_, _, Inv.initial V.toWith, List.nil_prefix, ?_⟩
    rw [V.waves_start]
    simp only [passed, Point.launch]
    split <;> simp_all
  | other _ acts different ih =>
    obtain ⟨interval, n, inv, inside, count⟩ := ih
    obtain ⟨interval', n', inv', -, counts⟩ := inv.act V.toWith (fun _ _ _ => id) (fun _ _ _ => rfl) acts
    exact ⟨interval', n', inv', inside, count.trans ((counts g i).2 different).symm⟩
  | @issue list m m' instr size _ fetch acts ih =>
    obtain ⟨interval, n, inv, ⟨rest, split⟩, count⟩ := ih
    obtain ⟨interval', n', inv', -, counts⟩ := inv.act V.toWith (fun _ _ _ => id) (fun _ _ _ => rfl) acts
    refine ⟨interval', n', inv', ?_, by
      rw [List.length_append, count, (counts g i).1 rfl]; rfl⟩
    obtain ⟨w, step, -⟩ := acts
    have running := step.running
    have w := inv.wave g i
    have status := w.status
    rw [running] at status
    have here : list.length = n g i := by rw [count]; simp [passed, running]
    have small : list.length < whole.length := by
      rw [here, lists.1]; exact running_lt V.toWith w running
    have same := lists.2 _ small
    have at_pc : (path.point g i list.length).pc = (m.wave g i).pc := by
      rw [here]; exact status.1.symm
    rw [at_pc, fetch] at same
    cases rest with
    | nil => rw [List.append_nil] at split; rw [split] at small; omega
    | cons next rest =>
      subst split
      simp only [Option.map_some, Option.some.injEq] at same
      have : (list ++ next :: rest)[list.length] = next := by simp
      simp only [this] at same
      subst same
      exact ⟨rest, by simp⟩

theorem spacing_expected : SpacingExpected := by
  intro Group _ _ waves P program access start path V g i whole lists target spaced list m issued
  obtain ⟨rest, rfl⟩ := issued_expected _ _ _ _ _ _ _ V g i whole lists list m issued
  exact Instr.wellSpaced_prefix list rest spaced

end Plan

end AMDGPU
