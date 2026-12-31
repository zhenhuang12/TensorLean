import AMDGPU.Reconstruct.Schedule

/-! What a valid plan establishes about every interleaved execution. -/

namespace AMDGPU

/-- Every execution from `start` is free of faults and races, never gets stuck, ends within
`bound` steps, and leaves `final` in global memory. No fairness is assumed. -/
structure Machine.Correct {Group : Type} [DecidableEq Group] {waves : Nat} (program : Program)
    (access : Access) (start : Machine Group waves) (final : Memory) (bound : Nat) : Prop where
  no_fault : ∀ m, Reachable program start m → ∀ g i, ¬(m.wave g i).Faulty program access
  no_race : ∀ m, Reachable program start m → ¬m.Race
  progress : ∀ m, Reachable program start m → ¬m.Finished → ∃ m', m.Step program m'
  terminates : ∀ (run : Nat → Machine Group waves) (steps : Nat), run 0 = start →
    (∀ k < steps, (run k).Step program (run (k + 1))) → steps ≤ bound
  result : ∀ m, Reachable program start m → m.Finished → m.global = final

namespace Plan

variable {Group : Type} {waves : Nat} {P : Plan Group waves}
  {program : Program} {access : Access} {start : Machine Group waves} {path : Path Group waves}

theorem Inv.outstanding_valid (V : P.Valid program access start path) {interval n}
    {m : Machine Group waves} (inv : Inv P path interval n m) (g : Group) (i : Fin waves)
    {op : Pending} (member : op ∈ (m.wave g i).outstanding) :
    P.OpValid access g i (interval g) op := by
  have w := inv.wave g i
  have := (V.pointValid g i _ w.bound).ops op ((subset_outstanding w.vm w.lgkm).subset member)
  rwa [w.interval_eq] at this

theorem Inv.no_fault (V : P.Valid program access start path) {interval n}
    {m : Machine Group waves} (inv : Inv P path interval n m) (g : Group) (i : Fin waves) :
    ¬(m.wave g i).Faulty program access := by
  rintro ⟨running, fault⟩
  have w := inv.wave g i
  have next := V.next g i _ (running_lt V w running)
  have status := w.status
  rw [running] at status
  have sub := subset_outstanding w.vm w.lgkm
  have quiet : ∀ {instr : Instr},
      (∀ op ∈ (path.point g i (n g i)).vm ++ (path.point g i (n g i)).lgkm,
        op.hazard instr = false) →
      ¬∃ op ∈ (m.wave g i).outstanding, op.hazard instr = true := by
    rintro instr clear ⟨op, member, hazard⟩
    rw [clear op (sub.subset member)] at hazard
    cases hazard
  have fetched : ∀ {instr size}, program (path.point g i (n g i)).pc = some (instr, size) →
      program (m.wave g i).pc = some (instr, size) := by
    intro _ _ h; rw [status.1]; exact h
  generalize path.point g i (n g i + 1) = y at next
  cases next with
  | regs _ fetch clear effect | wait _ fetch clear effect | exit _ fetch clear effect =>
    simp only [fetched fetch, w.effect_eq running clear, effect, or_false] at fault
    exact quiet clear fault
  | vm _ fetch clear effect valid | lgkm _ fetch clear effect valid =>
    simp only [fetched fetch, w.effect_eq running clear, effect] at fault
    exact fault.elim (quiet clear) (· valid.allowed)
  | @barrier instr _ _ fetch effect idle =>
    have clear : ∀ op ∈ (path.point g i (n g i)).vm ++ (path.point g i (n g i)).lgkm,
        op.hazard instr = false := by simp [idle]
    simp only [fetched fetch, w.effect_eq running clear, effect, or_false] at fault
    exact quiet clear fault

theorem Inv.no_race (V : P.Valid program access start path) {interval n}
    {m : Machine Group waves} (inv : Inv P path interval n m) : ¬m.Race := by
  rintro ⟨g, i, h, j, different, a, ha, b, hb, space, byte, shared, ⟨entry, stored, low, high⟩, other⟩
  have validA := inv.outstanding_valid V g i ha
  have validB := inv.outstanding_valid V h j hb
  have ownA := (validA.stores space entry stored (byte - entry.1) (by omega)).1
  rw [Nat.add_sub_cancel' low] at ownA
  rcases other with ⟨entry', stored', low', high'⟩ | ⟨entry', read, rfl, low', high'⟩
  · have ownB := (validB.stores space entry' stored' (byte - entry'.1) (by omega)).1
    rw [Nat.add_sub_cancel' low'] at ownB
    cases space with
    | global => exact different (Option.some.inj (ownA.symm.trans ownB))
    | lds =>
      cases shared rfl
      exact different (congrArg (Prod.mk g) (Option.some.inj (ownA.symm.trans ownB)))
  · have free := (validB.reads entry' read (byte - entry'.2) (by omega)).1
    rw [Nat.add_sub_cancel' low'] at free
    generalize entry'.1 = space at *
    cases space with
    | global => exact Option.some_ne_none _ (ownA.symm.trans free)
    | lds =>
      cases shared rfl
      exact Option.some_ne_none _ (ownA.symm.trans free)

variable [DecidableEq Group]

theorem Inv.progress (V : P.Valid program access start path) {interval n}
    {m : Machine Group waves} (inv : Inv P path interval n m) (unfinished : ¬m.Finished) :
    ∃ m', m.Step program m' := by
  -- An outstanding operation can always complete.
  have drain : ∀ g i, (m.wave g i).outstanding ≠ [] → ∃ m', m.Step program m' := by
    intro g i some
    cases hv : (m.wave g i).vm with
    | cons op rest => exact ⟨_, .completeVm g i hv⟩
    | nil =>
      cases hl : (m.wave g i).lgkm with
      | cons op rest => exact ⟨_, .completeLgkm g i (before := []) hl⟩
      | nil => simp [Wave.outstanding, hv, hl] at some
  simp only [Machine.Finished, not_forall] at unfinished
  obtain ⟨g, i, unfinished⟩ := unfinished
  by_cases run : ∃ j, (m.wave g j).status = .running
  · obtain ⟨j, running⟩ := run
    have w := inv.wave g j
    have next := V.next g j _ (running_lt V w running)
    have status := w.status
    rw [running] at status
    generalize path.point g j (n g j + 1) = y at next
    cases next with
    | regs _ fetch clear effect =>
      rw [← status.1] at fetch
      exact ⟨_, .issue g j (.regs running fetch ((w.effect_eq running clear).trans effect))⟩
    | vm _ fetch clear effect | lgkm _ fetch clear effect =>
      rw [← status.1] at fetch
      exact ⟨_, .issue g j (.memory running fetch ((w.effect_eq running clear).trans effect))⟩
    | wait _ fetch clear effect =>
      rw [← status.1] at fetch
      by_cases idle : (m.wave g j).outstanding = []
      · refine ⟨_, .issue g j (.wait running fetch ((w.effect_eq running clear).trans effect) ?_)⟩
        have := List.append_eq_nil_iff.mp idle
        exact ⟨by simp [this.1], fun _ => this.2⟩
      · exact drain g j idle
    | barrier _ fetch effect idle =>
      rw [← status.1] at fetch
      exact ⟨_, .issue g j (.barrier running fetch
        ((w.effect_eq running (by simp [idle])).trans effect))⟩
    | exit _ fetch clear effect =>
      rw [← status.1] at fetch
      by_cases idle : (m.wave g j).outstanding = []
      · exact ⟨_, .issue g j (.exit running fetch ((w.effect_eq running clear).trans effect) idle)⟩
      · exact drain g j idle
  · -- Nobody runs, so the unfinished wave waits, and then nobody can have finished.
    have waiting : (m.wave g i).status = .barrier := by
      cases h : (m.wave g i).status with
      | running => exact absurd ⟨i, h⟩ run
      | barrier => rfl
      | done => exact absurd h unfinished
    refine ⟨_, .release g fun j => ?_⟩
    cases h : (m.wave g j).status with
    | running => exact absurd ⟨j, h⟩ run
    | barrier => rfl
    | done =>
      have := inv.barrier_interval V waiting
      have := inv.done_interval V h
      omega

omit [DecidableEq Group] in
theorem Inv.result (V : P.Valid program access start path) {interval n}
    {m : Machine Group waves} (inv : Inv P path interval n m) (finished : m.Finished) :
    m.global = P.globalEnd := by
  funext byte
  rcases V.global_covered byte with same | ⟨g, i, op, member, entry, stored, low, high⟩
  · exact (inv.global byte).elim (fun h => h.trans same.symm) id
  · have w := inv.wave g i
    have status := w.status
    rw [finished g i] at status
    rw [← status.1] at member
    rcases w.global_landed op member with h | h
    · rw [status.2] at h; simp at h
    · exact h entry stored byte low high

theorem Valid.correct [Fintype Group] (V : P.Valid program access start path)
    (positive : 0 < waves) :
    start.Correct program access P.globalEnd (total path (fun _ _ => 0) start) where
  no_fault m h := by obtain ⟨_, _, inv⟩ := Inv.reachable V positive h; exact inv.no_fault V
  no_race m h := by obtain ⟨_, _, inv⟩ := Inv.reachable V positive h; exact inv.no_race V
  progress m h := by obtain ⟨_, _, inv⟩ := Inv.reachable V positive h; exact inv.progress V
  terminates run steps first step := by
    have : ∀ k ≤ steps, ∃ interval n, Inv P path interval n (run k) ∧
        k + total path n (run k) ≤ total path (fun _ _ => 0) start := by
      intro k
      induction k with
      | zero => intro _; rw [first]; exact ⟨_, _, Inv.initial V, by omega⟩
      | succ k ih =>
        intro bound
        obtain ⟨_, _, inv, le⟩ := ih (by omega)
        obtain ⟨interval, n, inv, less⟩ := inv.step V positive (step k (by omega))
        exact ⟨interval, n, inv, by omega⟩
    obtain ⟨_, _, _, le⟩ := this steps (Nat.le_refl _)
    omega
  result m h := by obtain ⟨_, _, inv⟩ := Inv.reachable V positive h; exact inv.result V

end Plan

end AMDGPU
