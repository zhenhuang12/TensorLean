import AMDGPU.Reconstruct.RefuteSpec
import AMDGPU.Reconstruct.Sums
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
        refine .wait running fetch effect ⟨?_, ?_, ?_⟩
        · rintro count rfl
          simp only [Option.all_some, Bool.and_eq_true, decide_eq_true_eq] at ready
          exact (Nat.le_add_right _ _).trans ready.1
        · rintro count rfl
          simp only [Option.all_some, Bool.and_eq_true, decide_eq_true_eq] at ready
          exact (length_le_count _).trans ((Nat.le_add_right _ _).trans ready.2)
        · rintro rfl -
          simp only [Option.all_some, Bool.and_eq_true, decide_eq_true_eq] at ready
          exact List.length_eq_zero_iff.mp (by omega)
      · cases h
    · cases h; exact .barrier running fetch ‹_›
    · split at h
      · rename_i idle
        cases h
        exact .exit running fetch ‹_› (List.isEmpty_iff.mp idle)
      · cases h
    · cases h
  · cases h

theorem act?_acts {m m' : Machine Group waves} {agent : Agent Group waves}
    (h : m.act? program agent = some m') : agent.Acts program m m' := by
  cases agent with
  | issue g i =>
    obtain ⟨w, issued, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨w, issue?_sound issued, rfl⟩
  | vm g i =>
    simp only [act?] at h
    split at h
    · cases h; exact ⟨_, _, _, ‹_›, m.allows_coherent g _, rfl⟩
    · cases h
  | lgkm g i position =>
    simp only [act?] at h
    split at h
    · rename_i op after found
      split at h
      · rename_i first
        cases h
        have small : position < (m.wave g i).lgkm.length := by
          by_contra large
          rw [List.drop_eq_nil_of_le (Nat.le_of_not_lt large)] at found
          cases found
        refine ⟨_, op, after, _, List.length_take_of_le small.le, ?_, first,
          m.allows_coherent g op, rfl⟩
        rw [← found, List.take_append_drop]
      · cases h
    · cases h
  | flat g i position =>
    simp only [act?] at h
    split at h
    · rename_i op after found
      cases h
      have small : position < (m.wave g i).flat.length := by
        by_contra large
        rw [List.drop_eq_nil_of_le (Nat.le_of_not_lt large)] at found
        cases found
      refine ⟨_, op, after, _, List.length_take_of_le small.le, ?_, m.allows_coherent g op, rfl⟩
      rw [← found, List.take_append_drop]
    · cases h
  | barrier g =>
    simp only [act?] at h
    split at h
    · rename_i ready; cases h; exact ⟨ready.1, ready.2, rfl⟩
    · cases h

theorem act?_sound {m m' : Machine Group waves} {agent : Agent Group waves}
    (h : m.act? program agent = some m') : Step program m m' :=
  (agent_expected _ _ _ _ _).mpr ⟨agent, act?_acts h⟩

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
  rintro Group _ waves program access post start m schedule run violation
    ⟨final, bound, correct, meets⟩
  have reachable := (schedule_expected _ _ _ _ _ _ run).reachable
  cases violation with
  | faulty wrong => exact wrong.elim fun g ⟨i, fault⟩ => correct.no_fault m reachable g i fault
  | race race => exact correct.no_race m reachable race
  | wrong finished left value => exact value (correct.leaves m reachable finished _ left ▸ meets)

theorem cycle_expected : CycleExpected := by
  rintro Group _ waves program access start m prefix' cycle before around nonempty
    ⟨final, bound, correct⟩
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

theorem Issue.fetched {w w' : Wave} (issue : Issue program w w') :
    ∃ instr size, program w.pc = some (instr, size) := by
  cases issue <;> exact ⟨_, _, ‹program w.pc = _›⟩

theorem issuedBy_expected : IssuedByExpected := by
  intro Group _ waves program start m schedule g i run
  suffices ∀ (middle : Machine Group waves) list, start.Issued program g i list middle →
      middle.run? program schedule = some m →
      start.Issued program g i (list ++ middle.issuedBy program g i schedule) m from
    this start [] .start run
  clear run
  induction schedule with
  | nil => intro middle list issued run; cases run; simpa [issuedBy] using issued
  | cons agent rest ih =>
    intro middle list issued run
    obtain ⟨next, acts, later⟩ := Option.bind_eq_some_iff.mp run
    have step := act?_acts acts
    simp only [issuedBy, acts, Option.map_some, Option.getD_some]
    split
    · rename_i same
      subst same
      obtain ⟨w, issue, -⟩ := step
      obtain ⟨instr, size, fetch⟩ := issue.fetched
      simp only [fetch, Option.map_some, Option.toList_some, ← List.append_assoc]
      exact ih next _ (.issue issued fetch (act?_acts acts)) later
    · exact ih next list (.other issued step ‹_›) later

theorem certificate_refutation_expected : CertificateRefutationExpected := by
  rintro Group _ waves target program access post start m schedule run wrong
    ⟨final, bound, certified, meets⟩
  rcases wrong with violation | ⟨g, i, close⟩
  · exact refutation_expected _ _ _ _ _ _ _ _ run violation ⟨final, bound, certified.correct, meets⟩
  · have := certified.spaced g i _ m (issuedBy_expected _ _ _ _ _ _ _ _ run)
    rw [close] at this
    cases this

theorem words_expected : WordsExpected := by
  intro memory list
  induction list generalizing memory with
  | nil => exact fun _ => ⟨nofun, fun _ _ => rfl⟩
  | cons entry list ih =>
    intro apart
    obtain ⟨first, apart⟩ := List.pairwise_cons.mp apart
    obtain ⟨inside, outside⟩ := ih (memory.write entry.1 entry.2) apart
    refine ⟨fun other member => ?_, fun byte away => ?_⟩
    · rcases List.mem_cons.mp member with rfl | member
      · refine (Memory.read_congr fun k small => outside _ fun later member => ?_).trans
          (Memory.read_write memory other.1 other.2)
        have := first later member
        omega
      · exact inside other member
    · refine (outside byte fun later member => away later (by simp [member])).trans ?_
      have := away entry (by simp)
      exact Memory.write_apart _ _ _ _ (by omega)

theorem array_expected : ArrayExpected := by
  intro memory base values
  have apart : (values.zipIdx.map fun entry => (base + 4 * entry.2, entry.1)).Pairwise
      (fun a b => a.1 + 4 ≤ b.1 ∨ b.1 + 4 ≤ a.1) := by
    rw [List.pairwise_iff_getElem]
    intro i j small small' less
    simp only [List.getElem_map, List.getElem_zipIdx]
    omega
  obtain ⟨inside, outside⟩ := words_expected memory _ apart
  refine ⟨fun k small => ?_, fun byte away => outside byte fun entry member => ?_⟩
  · refine inside (base + 4 * k, values[k]) (List.mem_map.mpr ⟨(values[k], k), ?_, rfl⟩)
    exact List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem small)
  · obtain ⟨source, inside, rfl⟩ := List.mem_map.mp member
    have := List.snd_lt_of_mem_zipIdx inside
    dsimp only
    omega

end AMDGPU.Machine
