import AMDGPU.Lowering.Instr.AnnouncedRunSpec
import AMDGPU.Lowering.Instr.ArriveRow

/-! Every run of the row of `cp.async.mbarrier.arrive` without `.noinc` is an execution of PTX. -/

namespace AMDGPU.Lowering.Rows

open Relation (ReflTransGen)

variable {Group : Type} [DecidableEq Group] {waves : Nat} {program : Program} {g : Group} {i : Fin waves}

theorem phase_may_end_expected : PhaseMayEndExpected := by
  intro expected copies some_
  have step := CopyBarrier.Step.other (s := ⟨Phase.init expected, copies, false, 0⟩) (.arrive expected some_ le_rfl)
  have ends : (Phase.init expected).arrive expected = ⟨1, expected, expected, 0⟩ := by simp [Phase.init, Phase.arrive, Phase.close]
  rw [ends] at step
  exact .single step

/-- A step of the machine while the wave waits: it passes, or some of its operations complete. -/
theorem waiting_step {m m' : Machine Group waves} {pc size : Nat} (fetch : program pc = some (waitAll, size)) (step : m.Step program m')
    (running : (m.wave g i).status = .running) (here : (m.wave g i).pc = pc) :
    (Machine.Issue program (m.wave g i) (m'.wave g i) ∧ (m.wave g i).outstanding = []) ∨
      (m'.wave g i).status = .running ∧ (m'.wave g i).pc = pc ∧ (m'.wave g i).outstanding.length ≤ (m.wave g i).outstanding.length := by
  by_cases mine : ∃ w, Machine.Issue program (m.wave g i) w ∧ m' = m.setWave g i w
  · obtain ⟨w, issue, rfl⟩ := mine
    rw [setWave_wave]
    exact .inl ⟨issue, (waitAll_issue (by rw [here]; exact fetch) issue).1⟩
  have zero : Among program g i (fun _ _ => False) m 0 m' := by
    have same : OwnSame (fun _ _ => False) g m m' := fun _ _ inside => inside.elim
    cases step with
    | @issue h j w issue =>
      by_cases equal : (g, i) = (h, j)
      · cases equal
        exact absurd ⟨w, issue, rfl⟩ mine
      · exact .other .start (.issue h j issue) (Machine.setWave_other m _ equal) same
    | completeVm h j head allowed =>
      by_cases equal : (h, j) = (g, i)
      · exact .complete .start (agent := .vm h j) ⟨_, _, _, head, allowed, rfl⟩ equal
      · exact .other .start (.completeVm h j head allowed) (Machine.complete_other m _ _ _ (Ne.symm equal)) same
    | completeLgkm h j member first allowed =>
      by_cases equal : (h, j) = (g, i)
      · exact .complete .start (agent := .lgkm h j _) ⟨_, _, _, _, rfl, member, first, allowed, rfl⟩ equal
      · exact .other .start (.completeLgkm h j member first allowed) (Machine.complete_other m _ _ _ (Ne.symm equal)) same
    | completeFlat h j member allowed =>
      by_cases equal : (h, j) = (g, i)
      · exact .complete .start (agent := .flat h j _) ⟨_, _, _, _, rfl, member, allowed, rfl⟩ equal
      · exact .other .start (.completeFlat h j member allowed) (Machine.complete_other m _ _ _ (Ne.symm equal)) same
    | release h waiting arrived =>
      have wave : (m.openBarrier h).wave g i = m.wave g i := by
        by_cases equal : g = h
        · subst equal
          rw [Machine.openBarrier_self, ite_eq_right (by rw [running]; decide)]
        · rw [Machine.openBarrier_other _ equal]
      exact .other .start (.release h waiting arrived) wave same
  obtain ⟨status, pc', -, fewer⟩ := zero.settling (keep := fun _ => True) rfl running trivial fun _ _ _ _ _ => trivial
  exact .inr ⟨status, pc'.trans here, fewer.length_le⟩

theorem waiting_trace {run : Nat → Machine Group waves} {pc size : Nat} (fetch : program pc = some (waitAll, size))
    (steps : Machine.Trace program run) (k : Nat) (running : ((run k).wave g i).status = .running) (here : ((run k).wave g i).pc = pc) :
    (Machine.Issue program ((run k).wave g i) ((run (k + 1)).wave g i) ∧ ((run k).wave g i).outstanding = []) ∨
      ((run (k + 1)).wave g i).status = .running ∧ ((run (k + 1)).wave g i).pc = pc ∧
        ((run (k + 1)).wave g i).outstanding.length ≤ ((run k).wave g i).outstanding.length :=
  (steps k).elim (fun same => .inr (by rw [same]; exact ⟨running, here, le_rfl⟩)) fun step => waiting_step fetch step running here

/-- Copies end one after the other. -/
theorem copies_end (phase : Phase) (issued : Bool) (arrivals : Nat) {few many : Nat} (less : few ≤ many) :
    ReflTransGen CopyBarrier.Step ⟨phase, many, issued, arrivals⟩ ⟨phase, few, issued, arrivals⟩ := by
  induction many, less using Nat.le_induction with
  | base => exact .refl
  | succ many _ rest => exact .head (.copy (s := ⟨phase, many + 1, issued, arrivals⟩) (Nat.succ_pos _)) rest

theorem announced_run_expected : AnnouncedRunExpected Group waves := by
  intro program run phases g i pc size from' steps fetch running here moves state k later
  have place : ∀ k, from' ≤ k → Passed program run g i from' k ∨ ((run k).wave g i).status = .running ∧ ((run k).wave g i).pc = pc := by
    intro k later
    induction k, later using Nat.le_induction with
    | base => exact .inr ⟨running, here⟩
    | succ k later before =>
      rcases before with ⟨j, after, early, passes⟩ | ⟨running, here⟩
      · exact .inl ⟨j, after, by omega, passes⟩
      · rcases waiting_trace fetch steps k running here with passes | ⟨running, here, -⟩
        · exact .inl ⟨k, later, by omega, passes⟩
        · exact .inr ⟨running, here⟩
  refine ⟨?_, place k later⟩
  obtain ⟨open_, move⟩ := moves k later
  -- What the other threads do to the barrier in this step.
  have others : ∀ copies issued, ReflTransGen CopyBarrier.Step ⟨phases k, copies, issued, 0⟩ ⟨phases (k + 1), copies, issued, 0⟩ := by
    intro copies issued
    rcases move with same | moves
    · rw [same]
    · exact .single (.other (s := ⟨phases k, copies, issued, 0⟩) moves)
  by_cases before : Passed program run g i from' k
  · have after : Passed program run g i from' (k + 1) := by
      obtain ⟨j, late, early, passes⟩ := before
      exact ⟨j, late, by omega, passes⟩
    exact .inl (by simpa [state, ptxState, before, after] using others 0 true)
  by_cases after : Passed program run g i from' (k + 1)
  · -- The wave leaves the row: PTX issues the instruction and arrives.
    have idle : ((run k).wave g i).outstanding = [] := by
      obtain ⟨j, late, early, issue, idle⟩ := after
      by_cases last : j = k
      · exact last ▸ idle
      · exact absurd ⟨j, late, by omega, issue, idle⟩ before
    have cancel : (phases k).announce.arrive 1 = phases k := by
      rw [Phase.announce, Phase.arrive, Phase.close]
      simp only [Nat.add_sub_cancel]
      rw [ite_eq_right open_]
    by_cases room : (phases k).pending + 1 ≤ Phase.countMax
    swap
    · exact .inr ⟨by simp [state, ptxState, before], Nat.lt_of_not_le room⟩
    have first := CopyBarrier.Step.announce (s := ⟨phases k, 0, false, 0⟩) rfl room
    have second := CopyBarrier.Step.land (s := ⟨(phases k).announce, 0, true, 1⟩) rfl one_pos (Nat.succ_pos _)
    simp only [cancel] at second
    exact .inl (by simpa [state, ptxState, before, after, idle] using (ReflTransGen.head first (.head second (others 0 true))))
  · obtain ⟨running, here⟩ := (place k later).resolve_left before
    rcases waiting_trace fetch steps k running here with passes | ⟨-, -, fewer⟩
    · exact absurd ⟨k, later, by omega, passes⟩ after
    · exact .inl (by simpa [state, ptxState, before, after] using (copies_end (phases k) false 0 fewer).trans (others _ false))

end AMDGPU.Lowering.Rows
