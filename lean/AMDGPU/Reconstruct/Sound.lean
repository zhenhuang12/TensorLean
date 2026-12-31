import AMDGPU.Reconstruct.Schedule
import AMDGPU.Semantics.MachineRun

/-! What a valid plan establishes about every interleaved execution. -/

namespace AMDGPU

namespace Plan

variable {Group : Type} {waves : Nat} {P : Plan Group waves}
  {program : Program} {access : Access} {start : Machine Group waves} {path : Path Group waves}

theorem Inv.no_fault (V : P.Valid program access start path) {interval n}
    {m : Machine Group waves} (inv : Inv P path interval n m) (g : Group) (i : Fin waves) :
    ¬(m.wave g i).Faulty program access := by
  rintro ⟨running, fault⟩
  have w := inv.wave g i
  have move := V.moves g i _ (running_lt V w running)
  have status := w.status
  rw [running] at status
  have sub := subset_outstanding w.vm w.lgkm.sublist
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
  generalize path.point g i (n g i + 1) = y at move
  cases move with
  | regs _ fetch clear effect | wait _ fetch clear effect | exit _ fetch clear effect =>
    simp only [fetched fetch, w.effect_eq running clear, effect, or_false] at fault
    exact quiet clear fault
  | memory _ fetch clear effect holds =>
    simp only [fetched fetch, w.effect_eq running clear, effect] at fault
    exact fault.elim (quiet clear) (· holds.allowed)
  | @barrier instr _ _ fetch effect =>
    have clear : ∀ op ∈ (path.point g i (n g i)).vm ++ (path.point g i (n g i)).lgkm,
        op.hazard instr = false := fun op _ => barrier_no_hazard effect op
    simp only [fetched fetch, w.effect_eq running clear, effect, or_false] at fault
    exact quiet clear fault

theorem Inv.no_race (V : P.Valid program access start path) {interval n}
    {m : Machine Group waves} (inv : Inv P path interval n m) : ¬m.Race := by
  rintro ⟨g, i, h, j, different, a, ha, b, hb, space, byte, shared, ⟨entry, stored, low, high⟩, other⟩
  have ownA := (((inv.wave g i).holds V ha).stores space entry stored (byte - entry.1) (by omega)).1
  rw [Nat.add_sub_cancel' low] at ownA
  -- The second wave cannot own the byte too.
  have alone : ¬P.Owned h j (interval h) space byte := by
    intro ownB
    cases space with
    | global => exact different (Option.some.inj (ownA.symm.trans ownB))
    | lds =>
      cases shared rfl
      exact different (congrArg (Prod.mk g) (Option.some.inj (ownA.symm.trans ownB)))
  rcases other with ⟨entry', stored', low', high'⟩ | ⟨entry', read, rfl, low', high'⟩
  · have ownB := ((inv.wave h j).holds V hb).stores space entry' stored' (byte - entry'.1) (by omega)
    rw [Nat.add_sub_cancel' low'] at ownB
    exact alone ownB.1
  · have fixed := (inv.wave h j).reads b hb entry' read (byte - entry'.2) (by omega)
    rw [Nat.add_sub_cancel' low'] at fixed
    rcases fixed with ⟨free, -⟩ | ⟨-, ownB, -⟩
    · generalize entry'.1 = space at *
      cases space with
      | global => exact Option.some_ne_none _ (ownA.symm.trans free)
      | lds =>
        cases shared rfl
        exact Option.some_ne_none _ (ownA.symm.trans free)
    · exact alone ownB

variable [DecidableEq Group]

theorem Inv.progress (V : P.Valid program access start path) {interval n}
    {m : Machine Group waves} (inv : Inv P path interval n m) (unfinished : ¬m.Finished) :
    ∃ m', m.Step program m' := by
  -- An outstanding operation can always complete.
  have drain : ∀ g i, (m.wave g i).outstanding ≠ [] → ∃ m', m.Step program m' := by
    intro g i some
    cases hv : (m.wave g i).vm with
    | cons op rest => exact ⟨_, .completeVm g i hv (m.allows_coherent g op)⟩
    | nil =>
      cases hl : (m.wave g i).lgkm with
      | cons op rest => exact ⟨_, .completeLgkm g i (before := []) hl (.inr (by simp)) (m.allows_coherent g op)⟩
      | nil => simp [Wave.outstanding, hv, hl] at some
  simp only [Machine.Finished, not_forall] at unfinished
  obtain ⟨g, i, unfinished⟩ := unfinished
  by_cases run : ∃ j, (m.wave g j).status = .running
  · obtain ⟨j, running⟩ := run
    have w := inv.wave g j
    have move := V.moves g j _ (running_lt V w running)
    have status := w.status
    rw [running] at status
    generalize path.point g j (n g j + 1) = y at move
    cases move with
    | regs _ fetch clear effect =>
      rw [← status.1] at fetch
      exact ⟨_, .issue g j (.regs running fetch ((w.effect_eq running clear).trans effect))⟩
    | memory _ fetch clear effect =>
      rw [← status.1] at fetch
      exact ⟨_, .issue g j (.memory running fetch ((w.effect_eq running clear).trans effect))⟩
    | wait _ fetch clear effect =>
      rw [← status.1] at fetch
      by_cases idle : (m.wave g j).outstanding = []
      · refine ⟨_, .issue g j (.wait running fetch ((w.effect_eq running clear).trans effect) ?_)⟩
        have := List.append_eq_nil_iff.mp idle
        exact ⟨by simp [this.1], by simp [this.2]⟩
      · exact drain g j idle
    | barrier _ fetch effect =>
      rw [← status.1] at fetch
      exact ⟨_, .issue g j (.barrier running fetch
        ((w.effect_eq running fun op _ => barrier_no_hazard effect op).trans effect))⟩
    | exit _ fetch clear effect =>
      rw [← status.1] at fetch
      by_cases idle : (m.wave g j).outstanding = []
      · exact ⟨_, .issue g j (.exit running fetch ((w.effect_eq running clear).trans effect) idle)⟩
      · exact drain g j idle
  · -- Nobody runs, so the unfinished wave waits and its barrier opens.
    have waiting : (m.wave g i).status = .barrier := by
      cases h : (m.wave g i).status with
      | running => exact absurd ⟨i, h⟩ run
      | barrier => rfl
      | done => exact absurd h unfinished
    exact ⟨_, .release g ⟨i, waiting⟩ fun j running => run ⟨j, running⟩⟩

omit [DecidableEq Group] in
theorem Inv.result (V : P.Valid program access start path) {interval n}
    {m : Machine Group waves} (inv : Inv P path interval n m) (finished : m.Finished) :
    m.global = P.globalEnd := by
  funext byte
  rcases V.global_covered byte with same | ⟨g, i, op, member, entry, stored, low, high⟩
  · exact (inv.global byte).elim (·.trans same.symm) id
  · have w := inv.wave g i
    have status := w.status
    rw [finished g i] at status
    rw [← status.1] at member
    rcases w.landed .global (.inl rfl) op member with h | h
    · rw [status.2] at h; simp at h
    · exact (h entry stored byte low high).1

theorem Valid.correct [Fintype Group] (V : P.Valid program access start path) :
    start.Correct program access P.globalEnd (total path (fun _ _ => 0) start) where
  no_fault m h := by obtain ⟨_, _, inv⟩ := Inv.reachable V h; exact inv.no_fault V
  no_race m h := by obtain ⟨_, _, inv⟩ := Inv.reachable V h; exact inv.no_race V
  progress m h := by obtain ⟨_, _, inv⟩ := Inv.reachable V h; exact inv.progress V
  terminates run steps first step := by
    have : ∀ k ≤ steps, ∃ interval n, Inv P path interval n (run k) ∧
        k + total path n (run k) ≤ total path (fun _ _ => 0) start := by
      intro k
      induction k with
      | zero => intro _; rw [first]; exact ⟨_, _, Inv.initial V, by omega⟩
      | succ k ih =>
        intro bound
        obtain ⟨_, _, inv, le⟩ := ih (by omega)
        obtain ⟨interval, n, inv, less⟩ := inv.step V (step k (by omega))
        exact ⟨interval, n, inv, by omega⟩
    obtain ⟨_, _, _, le⟩ := this steps (Nat.le_refl _)
    omega
  result m h := by obtain ⟨_, _, inv⟩ := Inv.reachable V h; exact inv.result V

end Plan

end AMDGPU
