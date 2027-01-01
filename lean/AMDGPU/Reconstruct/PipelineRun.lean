import AMDGPU.Lowering.Instr.FairRow
import AMDGPU.Reconstruct.Pipeline
import AMDGPU.Reconstruct.PipelineRunSpec

/-! Proofs of the statements in `PipelineRunSpec`. -/

set_option linter.unusedSectionVars false

namespace AMDGPU.Pipeline

open Lowering.Rows Model

section Count

variable {ι : Type} [Fintype ι] [DecidableEq ι] {M : Model ι}

/-- An action adds its arrivals. -/
theorem count_advance {s : State ι} {i : ι} {a : Act} (act : M.act (i, s.pos i) = some a) (o : Nat) :
    M.count (M.advance i s) o = M.count s o + M.amount o (i, s.pos i) := by
  have grown : (M.events.filter fun e => (M.advance i s).Performed e) =
      insert (i, s.pos i) (M.events.filter fun e => s.Performed e) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_insert, performed_advance]
    constructor
    · rintro ⟨inside, done | rfl⟩
      · exact .inr ⟨inside, done⟩
      · exact .inl rfl
    · rintro (rfl | ⟨inside, done⟩)
      · exact ⟨mem_events.mpr (act_lt act), .inr rfl⟩
      · exact ⟨inside, .inl done⟩
  rw [count, grown, Finset.sum_insert fun member => not_performed i (Finset.mem_filter.mp member).2, Nat.add_comm]
  rfl

/-- With phases of one size the number of phases that have ended is a quotient. -/
theorem ended_quotient {size : Nat} {o : Nat} (positive : 0 < size) (same : ∀ phase, M.need o phase = size) (s : State ι) :
    M.ended s o = M.count s o / size := by
  have total (phases : Nat) : M.total o phases = phases * size := by
    simp [Model.total, same, Finset.sum_const]
  unfold ended
  simp only [total, ← Nat.le_div_iff_mul_le positive]
  refine le_antisymm (Nat.findGreatest_spec (P := (· ≤ M.count s o / size)) (Nat.zero_le _) (Nat.zero_le _))
    (Nat.le_findGreatest (Nat.div_le_self _ _) le_rfl)

/-- The word of a counter shows the parity of the phase. -/
theorem parity_word (count size : Nat) (positive : 0 < size) :
    count / size % 2 = if size ≤ count % (2 * size) then 1 else 0 := by
  have split := Nat.mod_mul (x := count) (a := size) (b := 2)
  rw [Nat.mul_comm 2 size, split]
  have := Nat.mod_lt count positive
  rcases Nat.mod_two_eq_zero_or_one (count / size) with even | odd
  · rw [even, ite_eq_right (by omega)]
  · rw [odd, ite_eq_left (by omega)]

end Count

variable {Group : Type} [DecidableEq Group] {waves : Nat} {ι : Type} [Fintype ι] [DecidableEq ι] {program : Program}
  {start : Machine Group waves} {S : Stages Group waves ι}

/-- The state of the machine and that of the model agree. -/
structure Linked (S : Stages Group waves ι) (m : Machine Group waves) (s : State ι) : Prop where
  stage : ∀ i, S.stage i (s.pos i) (s.ticket i) (S.wave m i)
  word : ∀ o < S.counters.number, S.counters.word m o = S.model.count s o % (2 * S.counters.expected o)
  clean : S.counters.Clean m

/-- What the completion of operations needs. -/
structure Core (program : Program) (start : Machine Group waves) (S : Stages Group waves ι) : Prop where
  expected : ∀ o < S.counters.number, 0 < S.counters.expected o
  complete : ∀ i k t m m' agent, start.Reachable program m → S.counters.InRange m → S.counters.Clean m → S.stage i k t (S.wave m i) →
    Machine.Agent.Acts program m m' agent → agent.Serves (S.site i).1 (S.site i).2 →
    Turn S i k t m m' ∧ S.counters.Clean m'

theorem Obeys.core (obeys : Obeys program start S) : Core program start S := ⟨obeys.expected, obeys.complete⟩

theorem Linked.range (obeys : Core program start S) {m : Machine Group waves} {s : State ι} (h : Linked S m s) :
    S.counters.InRange m := fun o known => by
  rw [h.word o known]
  exact Nat.mod_lt _ (Nat.mul_pos (by decide) (obeys.expected o known))

theorem Linked.seen (obeys : Core program start S) {m : Machine Group waves} {s : State ι} (h : Linked S m s)
    {o : Nat} (known : o < S.counters.number) : S.counters.seen m o = S.model.ended s o % 2 := by
  rw [ended_quotient (obeys.expected o known) (fun _ => rfl), parity_word _ _ (obeys.expected o known), Counters.seen,
    h.word o known]

theorem Linked.first (obeys : Obeys program start S) : Linked S start (.start ι) where
  stage := obeys.first
  word o known := by
    have : S.model.count (.start ι) o = 0 := by
      exact Finset.sum_eq_zero fun e member => absurd (Finset.mem_filter.mp member).2 (Nat.not_lt_zero _)
    rw [obeys.zero o known, this, Nat.zero_mod]
  clean := obeys.clean

/-- The agent acts for wave `i`. -/
def Concerns (S : Stages Group waves ι) (i : ι) (agent : Machine.Agent Group waves) : Prop :=
  agent = .issue (S.site i).1 (S.site i).2 ∨ agent.Serves (S.site i).1 (S.site i).2

/-- What a step of the wave does to the model: an action, or progress towards the next one, or a look at a phase that has
not ended. -/
def Moves (S : Stages Group waves ι) (i : ι) (m m' : Machine Group waves) (s s' : State ι) : Prop :=
  S.model.StepBy i s s' ∨ s' = s ∧ (S.fuel i (S.wave m' i) < S.fuel i (S.wave m i) ∨
    ¬S.model.Enabled i s ∧ s.pos i < (S.prog i).length)

theorem act_inside {i : ι} {k : Nat} {a : Act} (act : S.model.act (i, k) = some a) : k < (S.prog i).length :=
  act_lt act

theorem Linked.serve (obeys : Core program start S) {m m' : Machine Group waves} {s : State ι}
    (h : Linked S m s) (reachable : start.Reachable program m) {agent : Machine.Agent Group waves}
    (acts : agent.Acts program m m') {i : ι} (serves : agent.Serves (S.site i).1 (S.site i).2)
    (others : ∀ j, j ≠ i → S.wave m' j = S.wave m j) : ∃ s', Linked S m' s' ∧ Moves S i m m' s s' ∧
      (s' = s ∨ ∃ a, S.model.act (i, s.pos i) = some a ∧ a.counter < S.counters.number ∧ s' = S.model.advance i s) := by
  obtain ⟨turn, clean⟩ := obeys.complete i _ _ m m' agent reachable (h.range obeys) h.clean (h.stage i) acts serves
  -- The model does the action.
  have go {a : Act} (act : S.model.act (i, s.pos i) = some a) (inside : a.counter < S.counters.number) (enabled : S.model.Enabled i s)
      (stage : S.stage i (s.pos i + 1) ((S.model.advance i s).ticket i) (S.wave m' i))
      (words : ∀ o < S.counters.number, S.counters.word m' o =
        (S.counters.word m o + S.model.amount o (i, s.pos i)) % (2 * S.counters.expected o)) :
      ∃ s', Linked S m' s' ∧ Moves S i m m' s s' ∧
        (s' = s ∨ ∃ a, S.model.act (i, s.pos i) = some a ∧ a.counter < S.counters.number ∧ s' = S.model.advance i s) := by
    refine ⟨S.model.advance i s, ⟨fun j => ?_, fun o known => ?_, clean⟩, .inl ⟨enabled, rfl⟩, .inr ⟨a, act, inside, rfl⟩⟩
    · by_cases same : j = i
      · subst same
        have position : (S.model.advance j s).pos j = s.pos j + 1 := Function.update_self (β := fun _ : ι => Nat) ..
        rw [position]; exact stage
      · have position : (S.model.advance i s).pos j = s.pos j := Function.update_of_ne same ..
        have ticket : (S.model.advance i s).ticket j = s.ticket j := by
          unfold advance; dsimp only
          generalize S.model.act (i, s.pos i) = next
          rcases next with _ | ⟨_ | _ | _⟩
          · rfl
          · exact Function.update_of_ne same ..
          · rfl
          · rfl
        rw [position, ticket, others j same]; exact h.stage j
    · rw [words o known, h.word o known, count_advance act, Nat.mod_add_mod]
  have quiet (words : ∀ o < S.counters.number, S.counters.word m' o = S.counters.word m o)
      (stage : S.stage i (s.pos i) (s.ticket i) (S.wave m' i)) : Linked S m' s := by
    refine ⟨fun j => ?_, fun o known => (words o known).trans (h.word o known), clean⟩
    by_cases same : j = i
    · subst same; exact stage
    · rw [others j same]; exact h.stage j
  rcases turn with
    ⟨same, stage, less⟩ | ⟨o, amount, known, act, value, same, stage⟩ | ⟨o, p, known, act, same, over, again⟩
  · exact ⟨s, quiet same stage, .inr ⟨rfl, .inl less⟩, .inl rfl⟩
  · refine go act known (by unfold Enabled; rw [act]; trivial) ?_ fun o' known' => ?_
    · have ticket : (S.model.advance i s).ticket i = S.counters.seen m o := by
        unfold advance; rw [act, h.seen obeys known]; exact Function.update_self (β := fun _ : ι => Nat) ..
      rw [ticket]; exact stage
    · by_cases here : o' = o
      · subst here
        rw [value, amount_arrive act]
      · rw [same o' known' here, Nat.mod_eq_of_lt]
        · rw [Model.amount, act]; dsimp only; rw [ite_eq_right (Ne.symm here), Nat.add_zero]
        · rw [Model.amount, act]; dsimp only; rw [ite_eq_right (Ne.symm here), Nat.add_zero]
          exact h.range obeys o' known'
  · have enabled : S.model.Enabled i s ↔ S.counters.seen m o ≠ p % 2 := by
      rw [h.seen obeys known]
      rcases act with act | ⟨act, rfl⟩ <;> (unfold Enabled; rw [act])
    have none (o' : Nat) : S.model.amount o' (i, s.pos i) = 0 := by
      rcases act with act | ⟨act, -⟩ <;> (rw [Model.amount, act])
    have ticket : (S.model.advance i s).ticket i = s.ticket i := by
      unfold advance
      rcases act with act | ⟨act, -⟩ <;> rw [act]
    by_cases ready : S.counters.seen m o = p % 2
    · refine ⟨s, quiet same (again ready), .inr ⟨rfl, .inr ⟨fun can => enabled.mp can ready, ?_⟩⟩, .inl rfl⟩
      rcases act with act | ⟨act, -⟩ <;> exact act_inside act
    · have words : ∀ o' < S.counters.number, S.counters.word m' o' =
          (S.counters.word m o' + S.model.amount o' (i, s.pos i)) % (2 * S.counters.expected o') := fun o' known' => by
        rw [none, Nat.add_zero, Nat.mod_eq_of_lt (h.range obeys o' known')]; exact same o' known'
      rcases act with act | ⟨act, -⟩ <;> exact go act known (enabled.mpr ready) (ticket ▸ over ready) words

/-- A word only depends on the memories. -/
theorem word_same {m m' : Machine Group waves} (C : Counters Group) (global : m'.global = m.global) (lds : m'.lds = m.lds) (o : Nat) :
    C.word m' o = C.word m o := by
  unfold Counters.word Counters.memory; rw [global, lds]

/-- Every step of the machine is a step of the model or none. -/
theorem Linked.step (obeys : Obeys program start S) {m m' : Machine Group waves} {s : State ι}
    (h : Linked S m s) (reachable : start.Reachable program m) (step : m.Step program m') :
    ∃ s', Linked S m' s' ∧ (s' = s ∨ ∃ i, S.model.StepBy i s s') ∧
      (∀ i, (S.wave m' i = S.wave m i ∧ s'.pos i = s.pos i) ∨
        (∃ agent, Concerns S i agent ∧ agent.Acts program m m') ∧ Moves S i m m' s s') ∧
      ∀ i, s'.pos i ≠ s.pos i → ∃ agent : Machine.Agent Group waves, agent.Serves (S.site i).1 (S.site i).2 ∧ agent.Acts program m m' := by
  obtain ⟨agent, acts⟩ := (Machine.agent_expected _ _ _ _ _).mp step
  have local_ := Machine.locality_expected Group waves program m m' agent acts
  have differ {i j : ι} (other : j ≠ i) : S.site j ≠ S.site i := fun same => other (obeys.apart same)
  -- The step concerns none of the waves.
  have away (words : (∀ o < S.counters.number, S.counters.word m' o = S.counters.word m o) ∧ (S.counters.Clean m → S.counters.Clean m')) (same : ∀ i, S.wave m' i = S.wave m i) :
      ∃ s', Linked S m' s' ∧ (s' = s ∨ ∃ i, S.model.StepBy i s s') ∧
        (∀ i, (S.wave m' i = S.wave m i ∧ s'.pos i = s.pos i) ∨
          (∃ agent, Concerns S i agent ∧ agent.Acts program m m') ∧ Moves S i m m' s s') ∧
        ∀ i, s'.pos i ≠ s.pos i → ∃ agent : Machine.Agent Group waves, agent.Serves (S.site i).1 (S.site i).2 ∧ agent.Acts program m m' :=
    ⟨s, ⟨fun i => by rw [same]; exact h.stage i, fun o known => (words.1 o known).trans (h.word o known), words.2 h.clean⟩, .inl rfl, fun i => .inl ⟨same i, rfl⟩, fun _ moved => absurd rfl moved⟩
  have completes (h' : Group) (j' : Fin waves) (serves : ∀ g j, agent.Serves g j ↔ (h', j') = (g, j))
      (local_ : ∀ h j, (h, j) ≠ (h', j') → m'.wave h j = m.wave h j) :
      ∃ s', Linked S m' s' ∧ (s' = s ∨ ∃ i, S.model.StepBy i s s') ∧
        (∀ i, (S.wave m' i = S.wave m i ∧ s'.pos i = s.pos i) ∨
          (∃ agent, Concerns S i agent ∧ agent.Acts program m m') ∧ Moves S i m m' s s') ∧
        ∀ i, s'.pos i ≠ s.pos i → ∃ agent : Machine.Agent Group waves, agent.Serves (S.site i).1 (S.site i).2 ∧ agent.Acts program m m' := by
    by_cases here : ∃ i, S.site i = (h', j')
    · obtain ⟨i, here⟩ := here
      have own : agent.Serves (S.site i).1 (S.site i).2 := (serves _ _).mpr here.symm
      have others : ∀ j, j ≠ i → S.wave m' j = S.wave m j := fun j other => local_ _ _ fun same => differ other (same.trans here.symm)
      obtain ⟨s', linked, moves, -⟩ := h.serve obeys.core reachable acts own others
      refine ⟨s', linked, moves.elim (fun step => .inr ⟨i, step⟩) (fun same => .inl same.1), fun j => ?_, fun j moved => ?_⟩
      by_cases same : j = i
      · subst same; exact .inr ⟨⟨agent, .inr own, acts⟩, moves⟩
      · refine .inl ⟨others j same, ?_⟩
        rcases moves with ⟨-, step⟩ | ⟨same, -⟩
        · rw [step]; exact Function.update_of_ne same ..
        · rw [same]
      · by_cases same : j = i
        · subst same; exact ⟨agent, own, acts⟩
        · refine absurd ?_ moved
          rcases moves with ⟨-, step⟩ | ⟨same, -⟩
          · rw [step]; exact Function.update_of_ne same ..
          · rw [same]
    · push Not at here
      exact away (obeys.alone m m' agent reachable acts fun i own => here i ((serves _ _).mp own).symm) fun i => local_ _ _ (here i)
  cases agent with
  | vm h' i => exact completes h' i (fun _ _ => Iff.rfl) local_.2
  | lgkm h' i position => exact completes h' i (fun _ _ => Iff.rfl) local_.2
  | flat h' i position => exact completes h' i (fun _ _ => Iff.rfl) local_.2
  | barrier h' =>
    have keeps : S.counters.Clean m → S.counters.Clean m' := by obtain ⟨-, -, rfl⟩ := acts; exact id
    refine away ⟨fun o _ => word_same _ local_.1 local_.2.1 o, keeps⟩ fun i => ?_
    obtain ⟨-, -, rfl⟩ := acts
    have waits : (S.wave m i).status ≠ .barrier := by
      rcases obeys.awake i _ _ _ (h.stage i) with ⟨done, -⟩ | ⟨running, -⟩
      · rw [done]; decide
      · rw [running]; decide
    by_cases here : (S.site i).1 = h'
    · subst here
      show (Function.update m.wave _ _) (S.site i).1 (S.site i).2 = _
      rw [Function.update_self, ite_eq_right waits]
    · exact congrFun (local_.2.2 _ here) _
  | issue h' j' =>
    have words : ∀ o, S.counters.word m' o = S.counters.word m o := word_same _ local_.1 local_.2.1
    by_cases here : ∃ i, S.site i = (h', j')
    · obtain ⟨i, here⟩ := here
      obtain ⟨rfl, rfl⟩ : (S.site i).1 = h' ∧ (S.site i).2 = j' := by rw [here]; exact ⟨rfl, rfl⟩
      obtain ⟨w, issue, rfl⟩ := acts
      have self := Machine.setWave_self m (S.site i).1 (S.site i).2 w
      obtain ⟨stage, less⟩ := obeys.issue i _ _ _ _ (h.stage i) issue
      refine ⟨s, ⟨fun j => ?_, fun o known => (words o).trans (h.word o known), h.clean⟩, .inl rfl, fun j => ?_, fun _ moved => absurd rfl moved⟩
      · by_cases same : j = i
        · subst same; rw [show S.wave _ j = _ from self]; exact stage
        · rw [show S.wave _ j = _ from local_.2.2 _ _ (differ same)]; exact h.stage j
      · by_cases same : j = i
        · subst same
          exact .inr ⟨⟨_, .inl rfl, w, issue, rfl⟩, .inr ⟨rfl, .inl (by rw [show S.wave _ j = _ from self]; exact less)⟩⟩
        · exact .inl ⟨local_.2.2 _ _ (differ same), rfl⟩
    · push Not at here
      have keeps : S.counters.Clean m → S.counters.Clean m' := by obtain ⟨-, -, rfl⟩ := acts; exact id
      exact away ⟨fun o _ => words o, keeps⟩ fun i => local_.2.2 _ _ (here i)

/-- The same in an execution. -/
theorem Linked.follow (obeys : Obeys program start S) {m m' : Machine Group waves} {s : State ι}
    (h : Linked S m s) (reachable : start.Reachable program m) (step : m' = m ∨ m.Step program m') :
    ∃ s', Linked S m' s' ∧ (s' = s ∨ ∃ i, S.model.StepBy i s s') ∧
      (∀ i, (S.wave m' i = S.wave m i ∧ s'.pos i = s.pos i) ∨
        (∃ agent, Concerns S i agent ∧ agent.Acts program m m') ∧ Moves S i m m' s s') ∧
      ∀ i, s'.pos i ≠ s.pos i → ∃ agent : Machine.Agent Group waves, agent.Serves (S.site i).1 (S.site i).2 ∧ agent.Acts program m m' := by
  rcases step with rfl | step
  · exact ⟨s, h, .inl rfl, fun _ => .inl ⟨rfl, rfl⟩, fun _ moved => absurd rfl moved⟩
  · exact h.step obeys reachable step

theorem alone_expected : AloneExpected := by
  intro Group _ waves ι program C site covers m m' agent acts none_
  refine ⟨fun o known => ?_, fun _ o known home => by obtain ⟨g, here, -⟩ := covers o known; rw [here] at home; cases home⟩
  obtain ⟨g, home, all⟩ := covers o known
  have local_ := Machine.locality_expected Group waves program m m' agent acts
  have completes (h' : Group) (j' : Fin waves) (serves : ∀ g j, agent.Serves g j ↔ (h', j') = (g, j))
      (local_ : ∀ h, h ≠ h' → m'.lds h = m.lds h) : C.word m' o = C.word m o := by
    have other : g ≠ h' := fun same => by
      obtain ⟨i, here⟩ := all j'
      exact none_ i ((serves _ _).mpr (by rw [here, same]))
    unfold Counters.word Counters.memory
    rw [home]; dsimp only; rw [local_ g other]
  cases agent with
  | vm h' i => exact completes h' i (fun _ _ => Iff.rfl) local_.1
  | lgkm h' i position => exact completes h' i (fun _ _ => Iff.rfl) local_.1
  | flat h' i position => exact completes h' i (fun _ _ => Iff.rfl) local_.1
  | barrier h' => exact word_same _ local_.1 local_.2.1 o
  | issue h' i => exact word_same _ local_.1 local_.2.1 o

theorem Execution.reachable {run : Nat → Machine Group waves} (E : Execution program start run) :
    ∀ n, start.Reachable program (run n)
  | 0 => E.start ▸ .start
  | n + 1 => (E.step n).elim (fun same => same ▸ E.reachable n) (E.reachable n).step

/-- The states of the model along an execution. -/
noncomputable def follow (obeys : Obeys program start S) {run : Nat → Machine Group waves} (E : Execution program start run) :
    ∀ n, { s : State ι // Linked S (run n) s }
  | 0 => ⟨.start _, E.start ▸ .first obeys⟩
  | n + 1 =>
    have next := (follow obeys E n).2.follow obeys (E.reachable n) (E.step n)
    ⟨next.choose, next.choose_spec.1⟩

theorem follow_step (obeys : Obeys program start S) {run : Nat → Machine Group waves} (E : Execution program start run) (n : Nat) :
    ((follow obeys E (n + 1)).1 = (follow obeys E n).1 ∨ ∃ i, S.model.StepBy i (follow obeys E n).1 (follow obeys E (n + 1)).1) ∧
      (∀ i, (S.wave (run (n + 1)) i = S.wave (run n) i ∧ (follow obeys E (n + 1)).1.pos i = (follow obeys E n).1.pos i) ∨
        (∃ agent, Concerns S i agent ∧ agent.Acts program (run n) (run (n + 1))) ∧
          Moves S i (run n) (run (n + 1)) (follow obeys E n).1 (follow obeys E (n + 1)).1) ∧
      ∀ i, (follow obeys E (n + 1)).1.pos i ≠ (follow obeys E n).1.pos i →
        ∃ agent : Machine.Agent Group waves, agent.Serves (S.site i).1 (S.site i).2 ∧ agent.Acts program (run n) (run (n + 1)) :=
  ((follow obeys E n).2.follow obeys (E.reachable n) (E.step n)).choose_spec.2

theorem follow_run (obeys : Obeys program start S) {run : Nat → Machine Group waves} (E : Execution program start run) :
    S.model.Run fun n => (follow obeys E n).1 := ⟨rfl, fun n => (follow_step obeys E n).1⟩

theorem follows_expected : FollowsExpected := by
  intro Group _ waves ι _ _ program start S obeys run E
  exact ⟨fun n => (follow obeys E n).1, follow_run obeys E, fun n => ⟨(follow obeys E n).2.stage, (follow obeys E n).2.word⟩⟩

theorem reachable_linked (obeys : Obeys program start S) {m : Machine Group waves} (reachable : start.Reachable program m) :
    ∃ s, S.model.Reachable s ∧ Linked S m s := by
  induction reachable with
  | start => exact ⟨_, .start, .first obeys⟩
  | step before step ih =>
    obtain ⟨s, reached, linked⟩ := ih
    obtain ⟨s', linked', same | ⟨i, by_⟩, -⟩ := linked.step obeys before step
    · exact ⟨s', same ▸ reached, linked'⟩
    · exact ⟨s', reached.step i by_, linked'⟩

theorem passed_expected : PassedExpected := by
  intro Group _ waves ι _ _ program start S P obeys plan m reachable
  obtain ⟨s, reached, linked⟩ := reachable_linked obeys reachable
  exact ⟨s, reached, linked.stage, (ordered_expected _ _ P plan s reached).2.2.2⟩

theorem separate_of_order {P : Model.Plan ι} {uses : ι → Nat → Space → Nat → Use → Prop} {m : Machine Group waves} {s : State ι}
    (stage : ∀ i, S.stage i (s.pos i) (s.ticket i) (S.wave m i)) (order : ∀ a b, S.model.Before P a b → s.Performed b → s.Performed a)
    (covered : ∀ i k t w, S.stage i k t w → ∀ op ∈ w.outstanding, ∀ space byte,
      (op.WritesAt space byte → uses i k space byte (.of op .write)) ∧ (op.ReadsAt space byte → uses i k space byte (.of op .read)))
    (apart : ∀ i j k l space byte a b, i ≠ j → (space = .lds → (S.site i).1 = (S.site j).1) → uses i k space byte a → uses j l space byte b →
      a.Clashes b → Apart S.model P (i, k) (j, l) ∨ Apart S.model P (j, l) (i, k)) {i j : ι} (other : i ≠ j) {a b : Pending}
    (first : a ∈ (S.wave m i).outstanding) (second : b ∈ (S.wave m j).outstanding) {space : Space} {byte : Nat}
    (shared : space = .lds → (S.site i).1 = (S.site j).1) : ¬a.Conflicts b space byte := by
  intro conflict
  -- One of the waves has passed the action that the other still has to do.
  have never {i j : ι} (h : Apart S.model P (i, s.pos i) (j, s.pos j)) : False := by
    obtain ⟨last, same, before⟩ := h
    have done : s.Performed (j, last) := by show last < s.pos j; dsimp only at same; omega
    exact not_performed i (order _ _ before done)
  obtain ⟨writes, touches, both⟩ := conflict
  have one := (covered i _ _ _ (stage i) a first space byte).1 writes
  have two : uses j (s.pos j) space byte (Use.of b .write) ∨ uses j (s.pos j) space byte (Use.of b .read) :=
    touches.elim (fun reads => .inr ((covered j _ _ _ (stage j) b second space byte).2 reads))
      fun writes => .inl ((covered j _ _ _ (stage j) b second space byte).1 writes)
  have clash (kind : Use) (plain : kind ≠ .atomic) : (Use.of a .write).Clashes (Use.of b kind) := by
    unfold Use.of Use.Clashes
    cases x : a.isAtomic <;> cases y : b.isAtomic
    any_goals simp [plain]
    exact absurd ⟨x, y⟩ both
  rcases two with two | two <;>
    exact (apart i j _ _ space byte _ _ other shared one two (clash _ (by decide))).elim never never

theorem separate_expected : SeparateExpected := by
  intro Group _ waves ι _ _ program start S P uses obeys plan Shared covered apart m reachable i j other a first b second space byte shared
  obtain ⟨s, -, stage, order⟩ := passed_expected Group waves ι program start S P obeys plan m reachable
  exact separate_of_order stage order covered apart other first second shared

/-- A wave with an operation outstanding can complete one, whatever the other waves do. -/
theorem serving {w : Wave} (some_ : w.outstanding ≠ []) (g : Group) (i : Fin waves) : ∃ agent : Machine.Agent Group waves,
    agent.Serves g i ∧ ∀ m : Machine Group waves, m.wave g i = w → ∃ m', agent.Acts program m m' := by
  cases vm : w.vm with
  | cons head rest =>
    exact ⟨.vm g i, rfl, fun m same => ⟨_, head, rest, _, by rw [same]; exact vm, m.allows_coherent g head, rfl⟩⟩
  | nil => cases lgkm : w.lgkm with
    | cons head rest =>
      exact ⟨.lgkm g i 0, rfl, fun m same => ⟨_, [], head, rest, _, rfl, by rw [same]; exact lgkm, .inr (by simp),
        m.allows_coherent g head, rfl⟩⟩
    | nil => cases flat : w.flat with
      | cons head rest =>
        exact ⟨.flat g i 0, rfl, fun m same => ⟨_, [], head, rest, _, rfl, by rw [same]; exact flat,
          m.allows_coherent g head, rfl⟩⟩
      | nil => exact absurd (by rw [Wave.outstanding, vm, lgkm, flat]; rfl) some_

/-- A wave that has not ended takes a step at some time. -/
theorem own_step (obeys : Obeys program start S) {run : Nat → Machine Group waves} (E : Execution program start run)
    (fair : Machine.Fair program run) (i : ι) (n : Nat) (running : (S.wave (run n) i).status = .running) :
    ∃ k, n ≤ k ∧ (follow obeys E k).1.pos i = (follow obeys E n).1.pos i ∧ S.wave (run k) i = S.wave (run n) i ∧
      Moves S i (run k) (run (k + 1)) (follow obeys E k).1 (follow obeys E (k + 1)).1 := by
  by_contra never
  have fixed : ∀ k, n ≤ k → S.wave (run k) i = S.wave (run n) i ∧ (follow obeys E k).1.pos i = (follow obeys E n).1.pos i := by
    intro k later
    induction k, later using Nat.le_induction with
    | base => exact ⟨rfl, rfl⟩
    | succ k later ih =>
      rcases (follow_step obeys E k).2.1 i with ⟨wave, position⟩ | ⟨-, moves⟩
      · exact ⟨wave.trans ih.1, position.trans ih.2⟩
      · exact absurd ⟨k, later, ih.2, ih.1, moves⟩ never
  obtain ⟨agent, concerns, able⟩ : ∃ agent, Concerns S i agent ∧ ∀ k, n ≤ k → ∃ m', agent.Acts program (run k) m' := by
    rcases obeys.awake i _ _ _ ((follow obeys E n).2.stage i) with ⟨done, -⟩ | ⟨-, some_ | ⟨w, issue⟩⟩
    · rw [running] at done; cases done
    · obtain ⟨agent, serves, able⟩ := serving (program := program) some_ (S.site i).1 (S.site i).2
      exact ⟨agent, .inr serves, fun k later => able _ (fixed k later).1⟩
    · exact ⟨.issue (S.site i).1 (S.site i).2, .inl rfl, fun k later => ⟨_, w, by show Machine.Issue program (S.wave (run k) i) w; rw [(fixed k later).1]; exact issue, rfl⟩⟩
  obtain ⟨k, later, acts⟩ := fair agent n able
  rcases (follow_step obeys E k).2.1 i with ⟨wave, -⟩ | ⟨-, moves⟩
  · -- The step changes the wave.
    rcases concerns with rfl | serves
    · obtain ⟨w, issue, next⟩ := acts
      have self : S.wave (run (k + 1)) i = w := by rw [next]; exact Machine.setWave_self ..
      have less := (obeys.issue i _ _ _ _ ((follow obeys E k).2.stage i) issue).2
      rw [← self, wave] at less
      exact lt_irrefl _ less
    · have less : (S.wave (run (k + 1)) i).outstanding.length < (S.wave (run k) i).outstanding.length := (serves_shorter acts serves).1
      rw [wave] at less
      exact lt_irrefl _ less
  · exact never ⟨k, later, (fixed k later).2, (fixed k later).1, moves⟩

/-- A wave that has not ended does its next action, or looks at a phase that has not ended, or ends. -/
theorem next_action (obeys : Obeys program start S) {run : Nat → Machine Group waves} (E : Execution program start run)
    (fair : Machine.Fair program run) (i : ι) : ∀ (fuel n : Nat), S.fuel i (S.wave (run n) i) ≤ fuel →
    ∃ k, n ≤ k ∧ ((S.wave (run k) i).status = .done ∨
      S.model.StepBy i (follow obeys E k).1 (follow obeys E (k + 1)).1 ∨
      ¬S.model.Enabled i (follow obeys E k).1 ∧ (follow obeys E k).1.pos i < (S.prog i).length) := by
  intro fuel
  induction fuel with
  | zero =>
    intro n small
    rcases obeys.awake i _ _ _ ((follow obeys E n).2.stage i) with ⟨done, -⟩ | ⟨running, -⟩
    · exact ⟨n, le_rfl, .inl done⟩
    · obtain ⟨k, later, -, wave, step | ⟨-, less | blocked⟩⟩ := own_step obeys E fair i n running
      · exact ⟨k, later, .inr (.inl step)⟩
      · rw [wave] at less; omega
      · exact ⟨k, later, .inr (.inr blocked)⟩
  | succ fuel ih =>
    intro n small
    rcases obeys.awake i _ _ _ ((follow obeys E n).2.stage i) with ⟨done, -⟩ | ⟨running, -⟩
    · exact ⟨n, le_rfl, .inl done⟩
    · obtain ⟨k, later, -, wave, step | ⟨-, less | blocked⟩⟩ := own_step obeys E fair i n running
      · exact ⟨k, later, .inr (.inl step)⟩
      · rw [wave] at less
        obtain ⟨k', later', rest⟩ := ih (k + 1) (by omega)
        exact ⟨k', by omega, rest⟩
      · exact ⟨k, later, .inr (.inr blocked)⟩

theorem enabled_inside {i : ι} {s : State ι} (h : S.model.Enabled i s) : s.pos i < (S.prog i).length := by
  unfold Enabled at h
  split at h
  any_goals exact act_inside ‹_›
  exact h.elim

/-- The machine is fair to the waves of the model. -/
theorem follow_fair (obeys : Obeys program start S) {run : Nat → Machine Group waves} (E : Execution program start run)
    (fair : Machine.Fair program run) : S.model.Fair fun n => (follow obeys E n).1 := by
  intro i n enabled
  obtain ⟨k, later, done | step | ⟨not, -⟩⟩ := next_action obeys E fair i _ n le_rfl
  · rcases obeys.awake i _ _ _ ((follow obeys E k).2.stage i) with ⟨-, -, all⟩ | ⟨running, -⟩
    · exact absurd (enabled_inside (enabled k later)) (Nat.not_lt.mpr all)
    · rw [done] at running; cases running
  · exact ⟨k, later, step⟩
  · exact absurd (enabled k later) not

/-- A wave that has ended stays as it is. -/
theorem ended_stays (obeys : Obeys program start S) {run : Nat → Machine Group waves} (E : Execution program start run)
    {i : ι} {n : Nat} (done : (S.wave (run n) i).status = .done) : ∀ k, n ≤ k → (S.wave (run k) i).status = .done := by
  intro k later
  induction k, later using Nat.le_induction with
  | base => exact done
  | succ k later ih =>
    rcases (follow_step obeys E k).2.1 i with ⟨wave, -⟩ | ⟨⟨agent, rfl | serves, acts⟩, -⟩
    · rw [wave]; exact ih
    · obtain ⟨w, issue, -⟩ := acts
      have running : (S.wave (run k) i).status = .running := by cases issue <;> assumption
      rw [ih] at running; cases running
    · exact (serves_shorter acts serves).2.trans ih

theorem ends_expected : EndsExpected := by
  intro Group _ waves ι _ _ program start S P obeys plan
  refine ⟨fun m reachable stuck i => ?_, fun run E fair => ?_⟩
  · obtain ⟨s, -, linked⟩ := reachable_linked obeys reachable
    rcases obeys.awake i _ _ _ (linked.stage i) with ⟨done, -⟩ | ⟨-, some_ | ⟨w, issue⟩⟩
    · exact done
    · obtain ⟨agent, -, able⟩ := serving (program := program) some_ (S.site i).1 (S.site i).2
      obtain ⟨m', acts⟩ := able m rfl
      exact absurd ((Machine.agent_expected _ _ _ _ _).mpr ⟨agent, acts⟩) (stuck m')
    · exact absurd (.issue (S.site i).1 (S.site i).2 issue) (stuck _)
  · obtain ⟨n, finished⟩ := (finishes_expected _ _ P plan).2 _ (follow_run obeys E) (follow_fair obeys E fair)
    have each (i : ι) : ∃ k, (S.wave (run k) i).status = .done := by
      obtain ⟨k, later, done | ⟨enabled, -⟩ | ⟨-, inside⟩⟩ := next_action obeys E fair i _ n le_rfl
      · exact ⟨k, done⟩
      · exact absurd (enabled_inside enabled) (Nat.not_lt.mpr (finished k later i))
      · exact absurd inside (Nat.not_lt.mpr (finished k later i))
    choose k done using each
    refine ⟨Finset.univ.sup k, fun n later i => ?_⟩
    have ended := ended_stays obeys E (done i) n ((Finset.le_sup (Finset.mem_univ i)).trans later)
    refine ⟨ended, ?_⟩
    rcases obeys.awake i _ _ _ ((follow obeys E n).2.stage i) with ⟨-, idle, -⟩ | ⟨running, -⟩
    · exact idle
    · rw [ended] at running; cases running

end AMDGPU.Pipeline
