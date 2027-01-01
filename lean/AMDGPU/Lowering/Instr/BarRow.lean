import AMDGPU.Lowering.Instr.BarRowSpec
import AMDGPU.Lowering.Instr.Among

namespace AMDGPU.Lowering.Rows

variable {Group : Type} [DecidableEq Group] {waves : Nat} {program : Program}

open Machine (setWave_other complete_other openBarrier_self openBarrier_other)

/-- One step of the machine for a wave at its barrier. -/
theorem Arriving.step {m m' : Machine Group waves} {g : Group} {i : Fin waves} {stop : Nat}
    (arriving : Arriving program stop (m.wave g i)) (step : m.Step program m') :
    Arriving program stop (m'.wave g i) ∨ (m' = m.openBarrier g ∧ ∀ j, (m.wave g j).status ≠ .running) := by
  have completes : ∀ {before op after rest result}, (m.wave g i).outstanding = before ++ op :: after →
      rest.status = (m.wave g i).status → rest.pc = (m.wave g i).pc →
      Arriving program stop ((m.complete g i op rest result).wave g i) := by
    intro before op after rest result member status pc
    rw [complete_wave]
    cases arriving with
    | waits running placed => exact .waits (status.trans running) (by rw [show _ = _ from pc]; exact placed)
    | idle _ idle | arrived _ idle =>
      rw [idle] at member
      simp at member
  cases step with
  | issue h j issue =>
    by_cases here : (g, i) = (h, j)
    · cases here
      rw [setWave_wave]
      cases arriving with
      | waits running placed =>
        cases placed with
        | cons fetch rest =>
          obtain ⟨idle, rfl⟩ := waitAll_issue fetch issue
          exact .inl (.idle running idle rest)
      | idle running idle placed =>
        cases placed with
        | cons fetch rest =>
          cases rest
          cases issue with
          | barrier _ fetch' effect =>
            cases fetch.symm.trans fetch'
            exact .inl (.arrived rfl idle rfl)
          | regs _ fetch' effect | memory _ fetch' effect | wait _ fetch' effect | exit _ fetch' effect =>
            cases fetch.symm.trans fetch'
            cases effect
      | arrived waiting =>
        rw [Machine.Issue.running issue] at waiting
        cases waiting
    · rw [setWave_other _ _ here]
      exact .inl arriving
  | completeVm h j head allowed =>
    by_cases here : (g, i) = (h, j)
    · cases here
      exact .inl (completes (before := []) (by rw [Wave.outstanding, head]; rfl) rfl rfl)
    · rw [complete_other _ _ _ _ here]
      exact .inl arriving
  | @completeLgkm h j before op after _ member first allowed =>
    by_cases here : (g, i) = (h, j)
    · cases here
      exact .inl (completes (before := (m.wave g i).vm ++ before) (after := after ++ (m.wave g i).flat)
        (by simp [Wave.outstanding, member]) rfl rfl)
    · rw [complete_other _ _ _ _ here]
      exact .inl arriving
  | @completeFlat h j before op after _ member allowed =>
    by_cases here : (g, i) = (h, j)
    · cases here
      exact .inl (completes (before := (m.wave g i).vm ++ (m.wave g i).lgkm ++ before) (after := after)
        (by simp [Wave.outstanding, member]) rfl rfl)
    · rw [complete_other _ _ _ _ here]
      exact .inl arriving
  | release h waits arrived =>
    by_cases same : g = h
    · subst same
      exact .inr ⟨rfl, arrived⟩
    · rw [openBarrier_other _ same]
      exact .inl arriving

theorem Ended.step {m m' : Machine Group waves} {g : Group} {i : Fin waves} (ended : Ended (m.wave g i))
    (step : m.Step program m') : Ended (m'.wave g i) := by
  have same := (return_expected (Group := Group) (waves := waves) program m g i).2 m' step ended.1 ended.2
  rw [same]
  exact ended

/-- Every wave of the group has arrived, so the barrier opens for its members. -/
theorem opened_all {m : Machine Group waves} {g : Group} {members : Fin waves → Prop} {stop : Fin waves → Nat}
    (at_ : ∀ i, (members i → Arriving program (stop i) (m.wave g i)) ∧ (¬members i → Ended (m.wave g i)))
    (arrived : ∀ j, (m.wave g j).status ≠ .running) : Opened g members stop (m.openBarrier g) := by
  intro i
  constructor
  · intro member
    cases (at_ i).1 member with
    | waits running | idle running => exact absurd running (arrived i)
    | arrived waiting idle pc =>
      constructor <;> rw [openBarrier_self, ite_eq_left waiting]
      · exact pc
      · exact idle
  · intro other
    have ended := (at_ i).2 other
    rw [openBarrier_self, ite_eq_right (by rw [ended.1]; decide)]
    exact ended

/-- A wave can go on to its barrier alone. -/
theorem Arriving.arrive {start m : Machine Group waves} {g : Group} {i : Fin waves} {stop : Nat}
    (reached : start.Reachable program m) (arriving : Arriving program stop (m.wave g i)) :
    ∃ m', start.Reachable program m' ∧ (m'.wave g i).status = .barrier ∧ Arriving program stop (m'.wave g i) ∧
      ∀ h j, (h, j) ≠ (g, i) → m'.wave h j = m.wave h j := by
  have last : ∀ m : Machine Group waves, start.Reachable program m → (m.wave g i).status = .running →
      (m.wave g i).outstanding = [] → PlacedAt program (m.wave g i).pc [.barrier] stop →
      ∃ m', start.Reachable program m' ∧ (m'.wave g i).status = .barrier ∧ Arriving program stop (m'.wave g i) ∧
        ∀ h j, (h, j) ≠ (g, i) → m'.wave h j = m.wave h j := by
    intro m reached running idle placed
    cases placed with
    | cons fetch rest =>
      cases rest
      refine ⟨_, reached.step (.issue g i (.barrier running fetch rfl)), by rw [setWave_wave], ?_, fun h j other =>
        setWave_other _ _ other⟩
      rw [setWave_wave]
      exact .arrived rfl idle rfl
  cases arriving with
  | arrived waiting idle pc => exact ⟨m, reached, waiting, .arrived waiting idle pc, fun _ _ _ => rfl⟩
  | idle running idle placed => exact last m reached running idle placed
  | waits running placed =>
    cases placed with
    | cons fetch rest =>
      obtain ⟨m₁, reached₁, idle, pc, status, others⟩ :=
        ((warp_sync_expected (Group := Group) (waves := waves)) program start m g i _ reached running fetch).2
      obtain ⟨m₂, reached₂, waiting, arriving, others₂⟩ := last m₁ reached₁ status idle (by rw [pc]; exact rest)
      exact ⟨m₂, reached₂, waiting, arriving, fun h j other => (others₂ h j other).trans (others h j other)⟩

theorem bar_row_expected : BarRowExpected Group waves := by
  intro program start g members stop some_ at_ m reached
  have safe : (∀ i, (members i → Arriving program (stop i) (m.wave g i)) ∧ (¬members i → Ended (m.wave g i))) ∨
      ∃ opened, start.Reachable program opened ∧ opened.Reachable program m ∧ Opened g members stop opened := by
    induction reached with
    | start => exact .inl at_
    | @step m₁ m₂ reached step ih =>
      rcases ih with before | ⟨opened, first, second, holds⟩
      · by_cases opens : m₂ = m₁.openBarrier g ∧ ∀ j, (m₁.wave g j).status ≠ .running
        · obtain ⟨same, arrived⟩ := opens
          subst same
          exact .inr ⟨_, reached.step step, .start, opened_all before arrived⟩
        · refine .inl fun i => ⟨fun member => ?_, fun other => ((before i).2 other).step step⟩
          rcases ((before i).1 member).step step with stays | ⟨same, arrived⟩
          · exact stays
          · exact absurd ⟨same, arrived⟩ opens
      · exact .inr ⟨opened, first, second.step step, holds⟩
  refine safe.imp (fun before => ⟨fun i member => (before i).1 member, ?_⟩) id
  suffices gather : ∀ list : List (Fin waves), ∃ m', m.Reachable program m' ∧
      (∀ i, (members i → Arriving program (stop i) (m'.wave g i)) ∧ (¬members i → Ended (m'.wave g i))) ∧
      ∀ i ∈ list, (m'.wave g i).status ≠ .running by
    obtain ⟨m', reached', at', arrived⟩ := gather (List.finRange waves)
    have all : ∀ j, (m'.wave g j).status ≠ .running := fun j => arrived j (List.mem_finRange j)
    obtain ⟨i, member⟩ := some_
    have waiting : (m'.wave g i).status = .barrier := by
      cases (at' i).1 member with
      | waits running | idle running => exact absurd running (all i)
      | arrived waiting => exact waiting
    exact ⟨_, reached'.step (.release g ⟨i, waiting⟩ all), opened_all at' all⟩
  intro list
  induction list with
  | nil => exact ⟨m, .start, before, fun _ member => absurd member List.not_mem_nil⟩
  | cons i list ih =>
    obtain ⟨m₁, reached₁, at₁, arrived₁⟩ := ih
    by_cases member : members i
    · obtain ⟨m₂, reached₂, waiting, arriving, others⟩ := ((at₁ i).1 member).arrive reached₁
      refine ⟨m₂, reached₂, fun j => ?_, fun j inside => ?_⟩
      · by_cases same : j = i
        · subst same
          exact ⟨fun _ => arriving, fun other => absurd member other⟩
        · rw [others g j (by simp [same])]
          exact at₁ j
      · by_cases same : j = i
        · subst same
          rw [waiting]
          decide
        · rw [others g j (by simp [same])]
          exact arrived₁ j ((List.mem_cons.mp inside).resolve_left same)
    · refine ⟨m₁, reached₁, at₁, fun j inside => ?_⟩
      rcases List.mem_cons.mp inside with rfl | inside
      · rw [((at₁ j).2 member).1]
        decide
      · exact arrived₁ j inside

/-! ### A run that ends -/

namespace BarEnd

def rowProgram : Program := fun pc => (barCode ++ [.endpgm])[pc]?.map (·, 1)

def wave (pc : Nat) (status : Status) : Wave := { regs := { sgpr := fun _ => 0, vgpr := fun _ => Vector.replicate 64 0, scc := false }, pc, status }

/-- Wave 1 has ended, and wave 0 is at `pc`. -/
def state (pc : Nat) (status : Status) : Machine Unit 2 where
  global _ := 0
  lds _ _ := 0
  wave _ i := if i = 0 then wave pc status else wave 0 .done

theorem moved (pc pc' : Nat) (status status' : Status) : (state pc status).setWave () 0 (wave pc' status') = state pc' status' := by
  unfold state Machine.setWave
  congr 1
  funext g i
  match i with
  | 0 | 1 => rfl

theorem opens (pc : Nat) : (state pc .barrier).openBarrier () = state pc .running := by
  unfold state Machine.openBarrier
  congr 1
  funext g i
  match i with
  | 0 | 1 => rfl

end BarEnd

open BarEnd in
theorem bar_row_ends_expected : BarRowEndsExpected := by
  have first : (state 0 .running).Step rowProgram (state 1 .running) := by
    rw [← moved 0 1 .running .running]
    exact .issue () 0 (.wait (w := wave 0 .running) (instr := waitAll) (size := 1) rfl rfl rfl (by simp [Wave.waited, wave]))
  have second : (state 1 .running).Step rowProgram (state 2 .barrier) := by
    rw [← moved 1 2 .running .barrier]
    exact .issue () 0 (.barrier (w := wave 1 .running) (instr := .barrier) (size := 1) rfl rfl rfl)
  have third : (state 2 .barrier).Step rowProgram (state 2 .running) := by
    rw [← opens]
    exact .release () ⟨0, rfl⟩ fun i => by
      match i with
      | 0 | 1 => exact nofun
  have fourth : (state 2 .running).Step rowProgram (state 2 .done) := by
    rw [← moved 2 2 .running .done]
    exact .issue () 0 (.exit (w := wave 2 .running) (instr := .endpgm) (size := 1) rfl rfl rfl rfl)
  have opened := ((Machine.Reachable.start.step first).step second).step third
  refine ⟨rowProgram, state 0 .running, (· = 0), fun _ => 2, ⟨0, rfl⟩, ⟨1, by decide⟩, fun i => ?_, ⟨_, opened, fun i => ?_⟩, _, opened.step fourth, fun g i => ?_⟩
  · match i with
    | 0 => exact ⟨fun _ => .waits rfl (.cons (size := 1) rfl (.cons (size := 1) rfl (.nil _))), fun other => (other rfl).elim⟩
    | 1 => exact ⟨fun same => absurd same (by decide), fun _ => ⟨rfl, rfl⟩⟩
  · match i with
    | 0 => exact ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun other => (other rfl).elim⟩
    | 1 => exact ⟨fun same => absurd same (by decide), fun _ => ⟨rfl, rfl⟩⟩
  · match i with
    | 0 | 1 => rfl

end AMDGPU.Lowering.Rows
