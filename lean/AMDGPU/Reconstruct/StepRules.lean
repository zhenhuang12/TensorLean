import AMDGPU.Lowering.Instr.ArriveRow
import AMDGPU.Reconstruct.PipelineRun
import AMDGPU.Reconstruct.StepRulesSpec

/-! Proofs of the statements in `StepRulesSpec`. -/

set_option linter.unusedSectionVars false

namespace AMDGPU.Pipeline

open Lowering.Rows Model

/-- The phase after `count` arrivals. -/
theorem phase_after {size : Nat} (positive : 0 < size) (small : size ≤ 2 ^ 20 - 1) (count : Nat) :
    let p := (Phase.init size).arrivals count
    p.Valid ∧ p.tx = 0 ∧ p.expected = size ∧ p.number = count / size ∧ p.pending = size - count % size := by
  induction count with
  | zero => exact ⟨⟨positive, le_rfl, small⟩, rfl, rfl, by simp [Phase.arrivals, Phase.init], by simp [Phase.arrivals, Phase.init]⟩
  | succ count ih =>
    obtain ⟨valid, none_, same, number, pending⟩ := ih
    dsimp only at valid none_ same number pending ⊢
    have step : (Phase.init size).arrivals (count + 1) = ((Phase.init size).arrivals count).arrive 1 :=
      Function.iterate_succ_apply' ..
    obtain ⟨valid', none', same'⟩ := Phase.arrive_valid _ valid none_
    rw [step]
    refine ⟨valid', none', same'.trans same, ?_⟩
    have split := Nat.div_add_mod count size
    have less := Nat.mod_lt count positive
    rw [Phase.arrive_one _ valid none_, pending]
    split_ifs with last
    · have rest : count + 1 = size * (count / size + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
      refine ⟨?_, ?_⟩
      · rw [rest, Nat.mul_div_cancel_left _ positive]; exact congrArg (· + 1) number
      · rw [rest, Nat.mul_mod_right]; exact same
    · have rest : count + 1 = size * (count / size) + (count % size + 1) := by omega
      refine ⟨?_, ?_⟩
      · rw [rest, Nat.mul_add_div positive, Nat.div_eq_of_lt (show count % size + 1 < size by omega), Nat.add_zero]
        exact number
      · rw [rest, Nat.mul_add_mod, Nat.mod_eq_of_lt (show count % size + 1 < size by omega)]
        show size - count % size - 1 = _
        omega

variable {Group : Type} [DecidableEq Group] {waves : Nat} {ι : Type} [Fintype ι] [DecidableEq ι] {program : Program}
  {start : Machine Group waves} {S : Stages Group waves ι}

theorem phase_number {s : State ι} {o : Nat} (positive : 0 < S.counters.expected o)
    (small : S.counters.expected o ≤ 2 ^ 20 - 1) : (S.phase s o).number = S.model.ended s o := by
  rw [ended_quotient positive (fun _ => rfl)]
  exact (phase_after positive small _).2.2.2.1

theorem complete_iff {p : Phase} {parity : Nat} : p.complete parity = true ↔ p.number % 2 ≠ parity % 2 := by
  simp [Phase.complete]

theorem enabled_expected : EnabledExpected := by
  intro Group _ waves ι _ _ S s i o positive small
  have number := phase_number (S := S) (s := s) positive small
  refine ⟨fun amount act => by unfold Enabled; rw [act]; trivial, fun p act => ?_, fun act => ?_, number,
    (phase_after positive small _).2.2.2.2⟩
  · rw [complete_iff, number]; unfold Enabled; rw [act]
  · rw [complete_iff, number]; unfold Enabled; rw [act]

theorem arrivals_add (p : Phase) (a b : Nat) : p.arrivals (a + b) = (p.arrivals a).arrivals b := by
  unfold Phase.arrivals
  rw [Nat.add_comm, Function.iterate_add_apply]

/-- A step of the model is one of the rules. -/
theorem rule_of_step (known : ∀ e o, S.model.Arrives o e ∨ S.model.Waits o e → 0 < S.counters.expected o ∧ S.counters.expected o ≤ 2 ^ 20 - 1)
    {i : ι} {s s' : State ι} (step : S.model.StepBy i s s') :
    s'.pos = Function.update s.pos i (s.pos i + 1) ∧ Rule S i s s' := by
  obtain ⟨enabled, rfl⟩ := step
  refine ⟨rfl, ?_⟩
  have still (none_ : ∀ o, S.model.amount o (i, s.pos i) = 0) {a : Act} (act : S.model.act (i, s.pos i) = some a) (o : Nat) :
      S.phase (S.model.advance i s) o = S.phase s o := by
    unfold Stages.phase; rw [count_advance act, none_, Nat.add_zero]
  cases act : S.model.act (i, s.pos i) with
  | none => unfold Enabled at enabled; rw [act] at enabled; exact enabled.elim
  | some a =>
    cases a with
    | arrive o amount =>
      obtain ⟨positive, small⟩ := known _ o (.inl ⟨amount, act⟩)
      refine .arrive o amount act ?_ (fun o' other => ?_) ?_
      · unfold Stages.phase; rw [count_advance act, amount_arrive act, arrivals_add]
      · unfold Stages.phase
        rw [count_advance act, Model.amount, act]
        dsimp only
        rw [ite_eq_right (Ne.symm other), Nat.add_zero]
      · rw [phase_number positive small]
        unfold advance; rw [act]
        exact Function.update_self (β := fun _ : ι => Nat) ..
    | parity o p =>
      obtain ⟨positive, small⟩ := known _ o (.inr (.inl ⟨p, act⟩))
      exact .wait o p act (((enabled_expected _ _ _ S s i o positive small).2.1 p act).mp enabled)
        (still (fun o' => by rw [Model.amount, act]) act)
    | round o =>
      obtain ⟨positive, small⟩ := known _ o (.inr (.inr act))
      exact .sync o act (((enabled_expected _ _ _ S s i o positive small).2.2.1 act).mp enabled)
        (still (fun o' => by rw [Model.amount, act]) act)

/-- The actions that are done. -/
def progress (s : State ι) : Nat := ∑ i, s.pos i

theorem progress_step {i : ι} {s s' : State ι} (step : S.model.StepBy i s s') : progress s' = progress s + 1 := by
  obtain ⟨-, rfl⟩ := step
  show ∑ j, Function.update s.pos i (s.pos i + 1) j = _
  rw [Finset.sum_update_of_mem (Finset.mem_univ i), progress, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase]
  omega

/-- After some time no wave does an action. -/
theorem settles {run : Nat → State ι} (R : S.model.Run run) : ∃ n, ∀ k, n ≤ k → run k = run n := by
  have inside : ∀ k i, (run k).pos i ≤ (S.prog i).length := fun k => by
    induction k with
    | zero => intro i; rw [R.start]; exact Nat.zero_le _
    | succ k ih =>
      intro i
      rcases R.step k with same | ⟨j, enabled, step⟩
      · rw [same]; exact ih i
      · rw [step]
        show Function.update (run k).pos j _ i ≤ _
        by_cases here : i = j
        · subst here; rw [Function.update_self]; exact enabled_inside enabled
        · rw [Function.update_of_ne here]; exact ih i
  have bound : ∀ k, progress (run k) ≤ ∑ i, (S.prog i).length := fun k => Finset.sum_le_sum fun i _ => inside k i
  have mono : ∀ n k, n ≤ k → progress (run n) ≤ progress (run k) ∧ (progress (run k) = progress (run n) → run k = run n) := by
    intro n k later
    induction k, later using Nat.le_induction with
    | base => exact ⟨le_rfl, fun _ => rfl⟩
    | succ k later ih =>
      rcases R.step k with same | ⟨j, step⟩
      · rw [same]; exact ih
      · have := progress_step step
        exact ⟨by omega, fun equal => by omega⟩
  suffices rest : ∀ gap n, (∑ i, (S.prog i).length) - progress (run n) ≤ gap → ∃ n, ∀ k, n ≤ k → run k = run n from rest _ 0 le_rfl
  intro gap
  induction gap with
  | zero =>
    intro n small
    refine ⟨n, fun k later => (mono n k later).2 ?_⟩
    have := bound k; have := (mono n k later).1; omega
  | succ gap ih =>
    intro n small
    by_cases still : ∀ k, n ≤ k → progress (run k) = progress (run n)
    · exact ⟨n, fun k later => (mono n k later).2 (still k later)⟩
    · push Not at still
      obtain ⟨k, later, differs⟩ := still
      have := (mono n k later).1
      exact ih k (by omega)

theorem step_rules_expected : StepRulesExpected := by
  intro Group _ waves ι _ _ program start S obeys small inside run E
  have run_ := follow_run obeys E
  have known : ∀ e o, S.model.Arrives o e ∨ S.model.Waits o e → 0 < S.counters.expected o ∧ S.counters.expected o ≤ 2 ^ 20 - 1 := by
    intro e o h
    have less : o < S.counters.number := by
      rcases h with ⟨_, act⟩ | ⟨_, act⟩ | act <;> exact inside e.1 _ (List.mem_of_getElem? act)
    exact ⟨obeys.expected o less, small o less⟩
  refine ⟨fun n => (follow obeys E n).1, rfl, fun n => (follow obeys E n).2.stage, fun n o less => ?_, fun n => ?_, fun n stuck => ?_,
    fun fair => ?_⟩
  · obtain ⟨valid, -, same, number, pending⟩ := phase_after (obeys.expected o less) (small o less) (S.model.count (follow obeys E n).1 o)
    refine ⟨valid, ?_⟩
    rw [(follow obeys E n).2.word o less]
    show _ = ((Phase.init (S.counters.expected o)).arrivals _).word
    rw [Phase.word, number, pending, same, Nat.mul_comm 2, Nat.mod_mul, Nat.mul_comm (S.counters.expected o)]
    have := Nat.mod_lt (S.model.count (follow obeys E n).1 o) (obeys.expected o less)
    omega
  · rcases run_.step n with same | ⟨i, step⟩
    · exact .inr same
    · exact .inl ⟨i, rule_of_step known step⟩
  · have same : ∀ k, n ≤ k → (follow obeys E k).1 = (follow obeys E n).1 := by
      intro k later
      induction k, later using Nat.le_induction with
      | base => rfl
      | succ k later ih =>
        rcases run_.step k with same | ⟨i, enabled, -⟩
        · exact same.trans ih
        · rw [ih] at enabled; exact absurd enabled (stuck i)
    refine fun k later => ⟨same k later, fun i less => ?_⟩
    have stage := (follow obeys E k).2.stage i
    rw [same k later] at stage
    rcases obeys.awake i _ _ _ stage with ⟨-, -, all⟩ | ⟨running, -⟩
    · exact absurd less (Nat.not_lt.mpr all)
    · exact running
  · obtain ⟨n, still⟩ := settles run_
    have stuck : ∀ i, ¬S.model.Enabled i (follow obeys E n).1 := fun i enabled => by
      obtain ⟨k, later, step⟩ := follow_fair obeys E fair i n fun k later => by
        show S.model.Enabled i (follow obeys E k).1
        rw [still k later]; exact enabled
      have : progress (follow obeys E (k + 1)).1 = progress (follow obeys E k).1 + 1 := progress_step step
      rw [still k later, still (k + 1) (by omega)] at this
      omega
    by_cases finished : ∃ i, (follow obeys E n).1.pos i < (S.prog i).length
    · exact ⟨n, .inr ⟨stuck, finished⟩⟩
    · push Not at finished
      have each (i : ι) : ∃ k, (S.wave (run k) i).status = .done := by
        obtain ⟨k, later, done | ⟨enabled, -⟩ | ⟨-, inside⟩⟩ := next_action obeys E fair i _ n le_rfl
        · exact ⟨k, done⟩
        · rw [still k later] at enabled; exact absurd enabled (stuck i)
        · rw [still k later] at inside; exact absurd inside (Nat.not_lt.mpr (finished i))
      choose k done using each
      exact ⟨Finset.univ.sup k, .inl fun n later i => ended_stays obeys E (done i) n ((Finset.le_sup (Finset.mem_univ i)).trans later)⟩

/-- With the next arrival the count is still within the phase that is open. -/
theorem count_within {ι : Type} [Fintype ι] [DecidableEq ι] {M : Model ι} {P : Model.Plan ι} (plan : M.Scheduled P) {s : State ι}
    (reached : M.Reachable s) {i : ι} {o amount : Nat} (act : M.act (i, s.pos i) = some (.arrive o amount)) :
    M.count s o + amount ≤ M.total o (M.ended s o + 1) := by
  have inv := reached.inv plan
  have here := inv.arrival plan act
  have arrives : M.Arrives o (i, s.pos i) := ⟨amount, act⟩
  have top : M.ended s o ≤ P.phases o := here ▸ (plan.arrives o _ arrives).2
  rw [← amount_arrive (M := M) act, ← count_advance act]
  -- What has arrived belongs to the phases up to this one.
  have part : M.count (M.advance i s) o ≤ ∑ e ∈ M.events with P.num e < M.ended s o + 1, M.amount o e := by
    refine Finset.sum_le_sum_of_ne_zero fun e member some => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp member).1, ?_⟩
    rcases performed_advance.mp (Finset.mem_filter.mp member).2 with done | rfl
    · exact Nat.lt_succ_of_le (inv.closed.le_ended plan (arrives_of_amount some) done)
    · omega
  refine part.trans ?_
  rcases Nat.lt_or_eq_of_le top with less | equal
  · exact (total_eq plan o _ less).ge
  · rw [total_succ, total_eq plan o _ top]
    have rest := plan.rest o
    rw [← equal] at rest
    refine le_trans (le_of_eq ?_) (Nat.add_le_add_left rest.le _)
    rw [← Finset.sum_union]
    · refine Finset.sum_congr (Finset.ext fun e => ?_) fun _ _ => rfl
      simp only [Finset.mem_union, Finset.mem_filter, Nat.lt_succ_iff_lt_or_eq]
      tauto
    · rw [Finset.disjoint_filter]
      intro e _ a b; omega

theorem no_excess_expected : NoExcessExpected := by
  intro Group _ waves ι _ _ S P plan s reached i o amount act ⟨_, small⟩
  have positive : 0 < S.counters.expected o := plan.need o 0
  have within := count_within plan reached act
  have ended := ended_quotient (M := S.model) (o := o) positive (fun _ => rfl) s
  have total : S.model.total o (S.model.ended s o + 1) = (S.model.ended s o + 1) * S.counters.expected o := by
    simp [Model.total, Stages.model, Finset.sum_const]
  obtain ⟨-, -, -, -, pending⟩ := phase_after positive small (S.model.count s o)
  show amount ≤ ((Phase.init (S.counters.expected o)).arrivals _).pending
  rw [pending]
  rw [total, ended, Nat.add_mul, Nat.one_mul] at within
  have := Nat.div_add_mod' (S.model.count s o) (S.counters.expected o)
  omega

section Solo

variable {Group : Type} [DecidableEq Group] {waves : Nat} {ι : Type} [Fintype ι] [DecidableEq ι] {program : Program}
  {start : Machine Group waves} {S : Stages Group waves ι}

/-- A wave that runs can take a step of its own, in which the other waves stay as they are. -/
theorem solo (obeys : Obeys program start S) {m : Machine Group waves} {s : State ι} (linked : Linked S m s)
    (reachable : start.Reachable program m) {i : ι} (running : (S.wave m i).status = .running) :
    ∃ m' s', m.Step program m' ∧ Linked S m' s' ∧ Moves S i m m' s s' ∧ ∀ j ≠ i, S.wave m' j = S.wave m j := by
  have differ {j : ι} (other : j ≠ i) : S.site j ≠ S.site i := fun same => other (obeys.apart same)
  rcases obeys.awake i _ _ _ (linked.stage i) with ⟨done, -⟩ | ⟨-, some_ | ⟨w, issue⟩⟩
  · rw [running] at done; cases done
  · obtain ⟨agent, serves, able⟩ := serving (program := program) some_ (S.site i).1 (S.site i).2
    obtain ⟨m', acts⟩ := able m rfl
    have others : ∀ j ≠ i, S.wave m' j = S.wave m j := fun j other => by
      have local_ := Machine.locality_expected Group waves program m m' agent acts
      cases agent with
      | issue | barrier => exact serves.elim
      | _ =>
        have same : (S.site i) = _ := (show (_, _) = ((S.site i).1, (S.site i).2) from serves).symm
        exact local_.2 _ _ fun here => differ other (Prod.ext_iff.mpr (Prod.ext_iff.mp (here.trans same.symm)))
    obtain ⟨s', linked', moves, -⟩ := linked.serve obeys.core reachable acts serves others
    exact ⟨m', s', (Machine.agent_expected _ _ _ _ _).mpr ⟨agent, acts⟩, linked', moves, others⟩
  · have others : ∀ j ≠ i, S.wave (m.setWave (S.site i).1 (S.site i).2 w) j = S.wave m j := fun j other =>
      Machine.setWave_other _ _ (differ other)
    have self : S.wave (m.setWave (S.site i).1 (S.site i).2 w) i = w := Machine.setWave_self ..
    obtain ⟨stage, less⟩ := obeys.issue i _ _ _ _ (linked.stage i) issue
    refine ⟨_, s, .issue _ _ issue, ⟨fun j => ?_, fun o known => (word_same _ rfl rfl o).trans (linked.word o known), linked.clean⟩,
      .inr ⟨rfl, .inl (by rw [self]; exact less)⟩, others⟩
    by_cases same : j = i
    · subst same; rw [self]; exact stage
    · rw [others j same]; exact linked.stage j

/-- Alone, a wave whose next action is possible does it. -/
theorem solo_action (obeys : Obeys program start S) {i : ι} : ∀ (fuel : Nat) {m : Machine Group waves} {s : State ι}, Linked S m s →
    start.Reachable program m → S.model.Enabled i s → S.fuel i (S.wave m i) ≤ fuel →
    ∃ m' s', m.Reachable program m' ∧ Linked S m' s' ∧ S.model.StepBy i s s' := by
  intro fuel
  induction fuel with
  | zero =>
    intro m s linked reachable enabled small
    obtain ⟨m', s', step, linked', moves, -⟩ := solo obeys linked reachable (i := i) (by
      rcases obeys.awake i _ _ _ (linked.stage i) with ⟨-, -, all⟩ | ⟨running, -⟩
      · exact absurd (enabled_inside enabled) (Nat.not_lt.mpr all)
      · exact running)
    rcases moves with action | ⟨-, less | ⟨not, -⟩⟩
    · exact ⟨m', s', .step .start step, linked', action⟩
    · omega
    · exact absurd enabled not
  | succ fuel ih =>
    intro m s linked reachable enabled small
    obtain ⟨m', s', step, linked', moves, -⟩ := solo obeys linked reachable (i := i) (by
      rcases obeys.awake i _ _ _ (linked.stage i) with ⟨-, -, all⟩ | ⟨running, -⟩
      · exact absurd (enabled_inside enabled) (Nat.not_lt.mpr all)
      · exact running)
    rcases moves with action | ⟨same, less | ⟨not, -⟩⟩
    · exact ⟨m', s', .step .start step, linked', action⟩
    · subst same
      obtain ⟨m'', s'', later, rest⟩ := ih linked' (reachable.step step) enabled (by omega)
      exact ⟨m'', s'', (Machine.Reachable.step .start step).trans later, rest⟩
    · exact absurd enabled not

/-- When all lists are finished, the waves end one after the other. -/
theorem solo_end (obeys : Obeys program start S) : ∀ (fuel : Nat) {m : Machine Group waves} {s : State ι}, Linked S m s →
    start.Reachable program m → S.model.Finished s → ∑ i, S.fuel i (S.wave m i) ≤ fuel →
    ∃ m', m.Reachable program m' ∧ ∀ i, (S.wave m' i).status = .done ∧ (S.wave m' i).outstanding = [] := by
  intro fuel
  induction fuel with
  | zero | succ fuel ih =>
    intro m s linked reachable finished small
    by_cases all : ∀ i, (S.wave m i).status = .done
    · refine ⟨m, .start, fun i => ⟨all i, ?_⟩⟩
      rcases obeys.awake i _ _ _ (linked.stage i) with ⟨-, idle, -⟩ | ⟨running, -⟩
      · exact idle
      · rw [all] at running; cases running
    push Not at all
    obtain ⟨i, open_⟩ := all
    have running : (S.wave m i).status = .running := by
      rcases obeys.awake i _ _ _ (linked.stage i) with ⟨done, -⟩ | ⟨running, -⟩
      · exact absurd done open_
      · exact running
    obtain ⟨m', s', step, linked', moves, others⟩ := solo obeys linked reachable running
    obtain ⟨rfl, less⟩ : s' = s ∧ S.fuel i (S.wave m' i) < S.fuel i (S.wave m i) := by
      rcases moves with ⟨enabled, -⟩ | ⟨same, less | ⟨-, inside⟩⟩
      · exact absurd (enabled_inside enabled) (Nat.not_lt.mpr (finished i))
      · exact ⟨same, less⟩
      · exact absurd inside (Nat.not_lt.mpr (finished i))
    have smaller : ∑ j, S.fuel j (S.wave m' j) < ∑ j, S.fuel j (S.wave m j) :=
      Finset.sum_lt_sum (fun j _ => by
        by_cases same : j = i
        · subst same; exact less.le
        · rw [others j same]) ⟨i, Finset.mem_univ i, less⟩
    first
    | omega
    | obtain ⟨m'', later, rest⟩ := ih linked' (reachable.step step) finished (by omega)
      exact ⟨m'', (Machine.Reachable.step .start step).trans later, rest⟩

theorem deadlock_free_expected : DeadlockFreeExpected := by
  intro Group _ waves ι _ _ program start S P obeys plan m reachable
  obtain ⟨s, reached, linked⟩ := reachable_linked obeys reachable
  have bound {s : State ι} (reached : S.model.Reachable s) : progress s ≤ ∑ i, (S.prog i).length :=
    Finset.sum_le_sum fun i _ => (reached.inv plan).inside i
  induction left : (∑ i, (S.prog i).length) - progress s generalizing m s with
  | zero | succ left ih =>
    by_cases finished : S.model.Finished s
    · exact solo_end obeys _ linked reachable finished le_rfl
    obtain ⟨i, enabled⟩ := (finishes_expected _ _ P plan).1 s reached finished
    obtain ⟨m', s', later, linked', step⟩ := solo_action obeys _ linked reachable enabled le_rfl
    have more := progress_step step
    have reached' := reached.step i step
    have := bound reached'
    first
    | omega
    | obtain ⟨m'', later', rest⟩ := ih m' (reachable.trans later) s' reached' linked' (by omega)
      exact ⟨m'', later.trans later', rest⟩

end Solo

end AMDGPU.Pipeline
