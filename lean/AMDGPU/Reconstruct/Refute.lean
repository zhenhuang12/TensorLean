import AMDGPU.Reconstruct.RefuteSpec
import AMDGPU.Semantics.MachineBehaviour

/-! Concrete schedules refute correctness. -/

namespace AMDGPU.Machine

variable {Group : Type} [DecidableEq Group] {waves : Nat} {program : Program}

theorem length_le_count (ops : List Pending) : ops.length ≤ (ops.map Pending.lgkmCount).sum := by
  induction ops with
  | nil => exact Nat.le_refl _
  | cons op ops ih =>
    have : 1 ≤ op.lgkmCount := by
      cases op <;> simp only [Pending.lgkmCount] <;> (try split) <;> omega
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

theorem issue?_sound {w w' : Wave} (h : issue? program w = some w') : Issue program w w' := by
  unfold issue? at h
  split at h
  · rename_i instr size running fetch
    split at h
    · cases h; exact .regs running fetch ‹_›
    · cases h; exact .memory running fetch ‹_›
    · split at h
      · rename_i vm lgkm effect ready
        cases h
        refine .wait running fetch effect ⟨?_, ?_⟩
        · rintro count rfl
          simp only [Option.all_some, Bool.and_eq_true, decide_eq_true_eq] at ready
          exact ready.1
        · rintro count rfl
          simp only [Option.all_some, Bool.and_eq_true, decide_eq_true_eq] at ready
          exact (length_le_count _).trans ready.2
      · cases h
    · cases h; exact .barrier running fetch ‹_›
    · split at h
      · rename_i idle
        cases h
        exact .exit running fetch ‹_› (List.isEmpty_iff.mp idle)
      · cases h
    · cases h
  · cases h

theorem act?_sound {m m' : Machine Group waves} {agent : Agent Group waves}
    (h : m.act? program agent = some m') : Step program m m' := by
  cases agent with
  | issue g i =>
    obtain ⟨w, issued, rfl⟩ := Option.map_eq_some_iff.mp h
    exact .issue g i (issue?_sound issued)
  | vm g i =>
    simp only [act?] at h
    split at h
    · cases h; exact .completeVm g i ‹_› (m.allows_coherent g _)
    · cases h
  | lgkm g i position =>
    simp only [act?] at h
    split at h
    · rename_i op after found
      split at h
      · rename_i first
        cases h
        refine .completeLgkm g i ?_ first (m.allows_coherent g _)
        rw [← found, List.take_append_drop]
      · cases h
    · cases h
  | barrier g =>
    simp only [act?] at h
    split at h
    · rename_i ready
      cases h
      exact .release g ready.1 ready.2
    · cases h

theorem Steps.append {a b c : Machine Group waves} {first second : Nat}
    (one : Steps program a first b) (two : Steps program b second c) :
    Steps program a (first + second) c := by
  induction two with
  | zero => exact one
  | succ _ step ih => exact ih.succ step

theorem schedule_expected : ScheduleExpected := by
  intro Group _ waves program start m schedule run
  induction schedule generalizing start with
  | nil => cases run; exact .zero
  | cons agent rest ih =>
    obtain ⟨middle, acts, run⟩ := Option.bind_eq_some_iff.mp run
    rw [List.length_cons, Nat.add_comm]
    exact (Steps.zero.succ (act?_sound acts)).append (ih middle run)

theorem refutation_expected : RefutationExpected := by
  rintro Group _ waves program access post start m schedule run violation ⟨final, bound, correct, meets⟩
  have reachable := (schedule_expected _ _ _ _ _ _ run).reachable
  cases violation with
  | faulty wrong => exact wrong.elim fun g ⟨i, fault⟩ => correct.no_fault m reachable g i fault
  | race race => exact correct.no_race m reachable race
  | wrong finished value => exact value (correct.result m reachable finished ▸ meets)

theorem cycle_expected : CycleExpected := by
  rintro Group _ waves program access start m prefix' cycle before around nonempty ⟨final, bound, correct⟩
  have reach := schedule_expected _ _ _ _ _ _ before
  have once := schedule_expected _ _ _ _ _ _ around
  have positive := List.length_pos_iff.mpr nonempty
  have : ∀ times, ∃ count, times ≤ count ∧ Steps program start count m := by
    intro times
    induction times with
    | zero => exact ⟨_, Nat.zero_le _, reach⟩
    | succ times ih =>
      obtain ⟨count, low, steps⟩ := ih
      exact ⟨_, by omega, steps.append once⟩
  obtain ⟨count, low, steps⟩ := this (bound + 1)
  have := correct.steps_le steps
  omega

end AMDGPU.Machine
