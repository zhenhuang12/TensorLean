import AMDGPU.Reconstruct.PipelineRun
import AMDGPU.Reconstruct.PipelineMixedSpec

/-! Proofs of the statements in `PipelineMixedSpec`. -/

set_option linter.unusedSectionVars false

namespace AMDGPU.Pipeline

open Lowering.Rows Model

section Paths

variable {ι : Type} [Fintype ι] [DecidableEq ι] {M : Model ι}

/-- Some steps of the model. -/
abbrev Path (M : Model ι) : State ι → State ι → Prop := Relation.ReflTransGen fun a b => ∃ i, M.StepBy i a b

theorem Path.reachable {s s' : State ι} (path : Path M s s') (h : M.Reachable s) : M.Reachable s' := by
  induction path with
  | refl => exact h
  | tail _ step ih => obtain ⟨i, step⟩ := step; exact ih.step i step

theorem StepBy.sum {i : ι} {s s' : State ι} (step : M.StepBy i s s') : ∑ j, s'.pos j = ∑ j, s.pos j + 1 := by
  rw [step.2]
  show ∑ j, Function.update s.pos i (s.pos i + 1) j = _
  rw [Finset.sum_update_of_mem (Finset.mem_univ i), ← Finset.add_sum_erase _ s.pos (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase]
  omega

theorem Path.sum {s s' : State ι} (path : Path M s s') : s' = s ∨ ∑ j, s.pos j < ∑ j, s'.pos j := by
  induction path with
  | refl => exact .inl rfl
  | tail _ step ih =>
    obtain ⟨i, step⟩ := step
    have := StepBy.sum step
    rcases ih with rfl | ih <;> exact .inr (by omega)

theorem StepBy.inside {i : ι} {s s' : State ι} (step : M.StepBy i s s') : s.pos i < (M.prog i).length := by
  have h := step.1
  unfold Enabled at h
  split at h
  any_goals exact act_lt ‹_›
  exact h.elim

theorem reachable_pos {s : State ι} (h : M.Reachable s) (i : ι) : s.pos i ≤ (M.prog i).length := by
  induction h with
  | start => exact Nat.zero_le _
  | @step r _ j _ step ih =>
    have low := StepBy.inside step
    rw [step.2]
    show Function.update r.pos j (r.pos j + 1) i ≤ _
    by_cases same : i = j
    · subst same; rw [Function.update_self]; exact low
    · rw [Function.update_of_ne same]; exact ih

/-- The actions `a` that wave `i` has done. -/
def doneOf (M : Model ι) (s : State ι) (i : ι) (a : Act) : Nat := ((M.prog i).take (s.pos i)).count a

theorem doneOf_advance {s : State ι} {i : ι} {b : Act} (act : M.act (i, s.pos i) = some b) (a : Act) :
    doneOf M (M.advance i s) i a = doneOf M s i a + if b = a then 1 else 0 := by
  have position : (M.advance i s).pos i = s.pos i + 1 := Function.update_self (β := fun _ : ι => Nat) ..
  unfold doneOf
  have get : (M.prog i)[s.pos i]? = some b := act
  rw [position, List.take_add_one, get, List.count_append]
  simp [List.count_singleton]

theorem doneOf_other {s : State ι} {i j : ι} (other : j ≠ i) (a : Act) : doneOf M (M.advance i s) j a = doneOf M s j a := by
  have position : (M.advance i s).pos j = s.pos j := Function.update_of_ne other ..
  unfold doneOf
  rw [position]

end Paths

variable {Group : Type} [DecidableEq Group] {waves : Nat} {ι : Type} [Fintype ι] [DecidableEq ι] {program : Program}
  {start : Machine Group waves} {S : Stages Group waves ι} {gate : Group → Nat}

theorem Mixes.core (mixes : Mixes program start S gate) : Core program start S := ⟨mixes.expected, mixes.complete⟩

/-- The waves of workgroup `g` that wait at the barrier. -/
def held (S : Stages Group waves ι) (m : Machine Group waves) (g : Group) : Finset ι :=
  Finset.univ.filter fun i => (S.site i).1 = g ∧ (S.wave m i).status = .barrier

theorem mem_held {m : Machine Group waves} {g : Group} {i : ι} : i ∈ held S m g ↔ (S.site i).1 = g ∧ (S.wave m i).status = .barrier := by
  simp [held]

/-- The barrier of workgroup `g` has opened `round` times, and the waves that wait have arrived once more. -/
structure Level (S : Stages Group waves ι) (gate : Group → Nat) (m : Machine Group waves) (s : State ι) (g : Group) (round : Nat) : Prop where
  count : S.model.count s (gate g) = round * waves + (held S m g).card
  each : ∀ i, (S.site i).1 = g → doneOf S.model s i (.arrive (gate g) 1) = round + if (S.wave m i).status = .barrier then 1 else 0
  ticket : ∀ i, (S.site i).1 = g → (S.wave m i).status = .barrier → s.ticket i = round % 2

/-- The state of the machine and that of the model agree, also about the barriers. -/
structure Joined (S : Stages Group waves ι) (gate : Group → Nat) (m : Machine Group waves) (s : State ι) : Prop extends Linked S m s where
  level : ∀ g, ∃ round, Level S gate m s g round

theorem group_card (mixes : Mixes program start S gate) (i : ι) : (Finset.univ.filter fun j => (S.site j).1 = (S.site i).1).card = waves := by
  refine Eq.trans ?_ (Finset.card_univ.trans (Fintype.card_fin waves))
  refine Finset.card_bij (fun j _ => (S.site j).2) (fun _ _ => Finset.mem_univ _) ?_ ?_
  · intro a ha b hb same
    exact mixes.apart (Prod.ext ((Finset.mem_filter.1 ha).2.trans (Finset.mem_filter.1 hb).2.symm) same)
  · intro j _
    obtain ⟨i', here⟩ := mixes.whole i j
    exact ⟨i', Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [here]⟩, by rw [here]⟩

theorem held_sub {m : Machine Group waves} {g : Group} : held S m g ⊆ Finset.univ.filter fun j => (S.site j).1 = g := fun _ h =>
  Finset.mem_filter.2 ⟨Finset.mem_univ _, (mem_held.1 h).1⟩

theorem held_le (mixes : Mixes program start S gate) (m : Machine Group waves) (i : ι) : (held S m (S.site i).1).card ≤ waves :=
  (Finset.card_le_card held_sub).trans (group_card mixes i).le

/-- If as many wait as the workgroup has waves, all wait. -/
theorem held_all (mixes : Mixes program start S gate) {m : Machine Group waves} {i : ι} (full : (held S m (S.site i).1).card = waves) {j : ι}
    (same : (S.site j).1 = (S.site i).1) : (S.wave m j).status = .barrier := by
  have whole := Finset.eq_of_subset_of_card_le (held_sub (S := S) (m := m) (g := (S.site i).1)) ((group_card mixes i).trans full.symm).le
  have : j ∈ held S m (S.site i).1 := by rw [whole]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, same⟩
  exact (mem_held.1 this).2

theorem waves_pos (i : ι) (S : Stages Group waves ι) : 0 < waves := Nat.lt_of_le_of_lt (Nat.zero_le _) (S.site i).2.isLt

theorem Level.ended (mixes : Mixes program start S gate) {m : Machine Group waves} {s : State ι} {i : ι} {round : Nat}
    (h : Level S gate m s (S.site i).1 round) : S.model.ended s (gate (S.site i).1) = round + (held S m (S.site i).1).card / waves := by
  have pos := waves_pos i S
  rw [ended_quotient (size := waves) pos (fun _ => mixes.size _), h.count, Nat.mul_comm, Nat.mul_add_div pos]

/-- A wave at the barrier can go on in the model when all are there. -/
theorem Level.enabled (mixes : Mixes program start S gate) {m : Machine Group waves} {s : State ι} {i : ι} {round : Nat}
    (h : Level S gate m s (S.site i).1 round) (act : S.model.act (i, s.pos i) = some (.round (gate (S.site i).1)))
    (waits : (S.wave m i).status = .barrier) : S.model.Enabled i s ↔ (held S m (S.site i).1).card = waves := by
  have pos := waves_pos i S
  have le := held_le mixes m i
  unfold Enabled
  rw [act]
  dsimp only
  rw [h.ended mixes, h.ticket i rfl waits]
  rcases Nat.lt_or_eq_of_le le with less | same
  · rw [Nat.div_eq_of_lt less]; omega
  · rw [same, Nat.div_self pos]; omega

/-- Nothing about the barriers changes. -/
theorem Level.keep {m m' : Machine Group waves} {s s' : State ι} {g : Group} {round : Nat} (h : Level S gate m s g round)
    (count : S.model.count s' (gate g) = S.model.count s (gate g)) (each : ∀ i, (S.site i).1 = g → doneOf S.model s' i (.arrive (gate g) 1) = doneOf S.model s i (.arrive (gate g) 1))
    (status : ∀ i, (S.site i).1 = g → ((S.wave m' i).status = .barrier ↔ (S.wave m i).status = .barrier))
    (ticket : ∀ i, (S.site i).1 = g → (S.wave m i).status = .barrier → s'.ticket i = s.ticket i) : Level S gate m' s' g round := by
  have same : held S m' g = held S m g := by
    ext i; rw [mem_held, mem_held]; exact and_congr_right (status i)
  refine ⟨by rw [count, same]; exact h.count, fun i here => ?_, fun i here waits => ?_⟩
  · rw [each i here, h.each i here]; simp only [status i here]
  · have waits := (status i here).1 waits
    rw [ticket i here waits]; exact h.ticket i here waits

theorem Joined.first (mixes : Mixes program start S gate) : Joined S gate start (.start ι) where
  stage i := (mixes.first i).1
  word o known := by
    have : S.model.count (.start ι) o = 0 := Finset.sum_eq_zero fun e member => absurd (Finset.mem_filter.mp member).2 (Nat.not_lt_zero _)
    rw [mixes.zero o known, this, Nat.zero_mod]
  clean := mixes.clean
  level g := by
    have none : held S start g = ∅ := by
      ext i; rw [mem_held]; simp [(mixes.first i).2]
    refine ⟨0, ?_, fun i _ => ?_, fun i _ waits => absurd waits (mixes.first i).2⟩
    · rw [none, Finset.card_empty, Nat.zero_mul]
      exact Finset.sum_eq_zero fun e member => absurd (Finset.mem_filter.mp member).2 (Nat.not_lt_zero _)
    · rw [ite_eq_right (mixes.first i).2]; simp [doneOf, State.start]

theorem ticket_other {M : Model ι} {s : State ι} {i j : ι} (other : j ≠ i) : (M.advance i s).ticket j = s.ticket j := by
  unfold advance
  dsimp only
  generalize M.act (i, s.pos i) = next
  rcases next with _ | ⟨_ | _ | _⟩
  · rfl
  · exact Function.update_of_ne other ..
  · rfl
  · rfl

/-! ### The barrier opens -/

/-- The waves in `set` go on by one action. -/
def passed (s : State ι) (set : Finset ι) : State ι := ⟨fun i => if i ∈ set then s.pos i + 1 else s.pos i, s.ticket⟩

theorem passed_path {M : Model ι} {s : State ι} (o : Nat) : ∀ set : Finset ι, (∀ i ∈ set, M.act (i, s.pos i) = some (.round o) ∧ M.ended s o % 2 ≠ s.ticket i % 2) →
    Path M s (passed s set) ∧ ∀ o', M.count (passed s set) o' = M.count s o' := by
  intro set
  induction set using Finset.induction_on with
  | empty =>
    intro _
    have : passed s ∅ = s := by simp [passed]
    rw [this]; exact ⟨.refl, fun _ => rfl⟩
  | insert i set fresh ih =>
    intro waits
    obtain ⟨path, count⟩ := ih fun j h => waits j (Finset.mem_insert_of_mem h)
    obtain ⟨act, odd⟩ := waits i (Finset.mem_insert_self ..)
    have here : (passed s set).pos i = s.pos i := ite_eq_right fresh
    have act' : M.act (i, (passed s set).pos i) = some (.round o) := by rw [here]; exact act
    have next : M.advance i (passed s set) = passed s (insert i set) := by
      unfold advance
      rw [act', here]
      simp only [passed, State.mk.injEq, and_true]
      funext j
      by_cases same : j = i
      · subst same; rw [Function.update_self]; simp
      · rw [Function.update_of_ne same]; simp [same]
    have ended : M.ended (passed s set) o = M.ended s o := by unfold ended; rw [count]
    refine ⟨path.tail ⟨i, ?_, next.symm⟩, fun o' => ?_⟩
    · unfold Enabled; rw [act']; dsimp only; rw [ended]; exact odd
    · rw [← next, count_advance act', count]
      simp [Model.amount, act']

/-- What a step means for one wave. -/
structure Goes (S : Stages Group waves ι) (i : ι) (m m' : Machine Group waves) (s s' : State ι) : Prop where
  /-- It gets on, or looks at a phase that has not ended, or the model goes on. -/
  moves : S.wave m' i = S.wave m i ∨ s' ≠ s ∨ S.fuel i (S.wave m' i) < S.fuel i (S.wave m i) ∨ ¬S.model.Enabled i s ∧ s.pos i < (S.prog i).length
  /-- Only the model lets a wave through a barrier. -/
  waits : (S.wave m i).status = .barrier → (S.wave m' i).status = .barrier ∨ s' ≠ s
  ends : (S.wave m i).status = .done → (S.wave m' i).status = .done

theorem step_differs {M : Model ι} {i : ι} {s s' : State ι} (step : M.StepBy i s s') : s' ≠ s := by
  rintro rfl
  have := StepBy.sum step
  omega

theorem gate_far (mixes : Mixes program start S gate) {a : Act} (low : a.counter < S.counters.number) (g : Group) (amount : Nat) : a ≠ .arrive (gate g) amount := by
  rintro rfl
  exact absurd low (Nat.not_lt.2 (mixes.beyond g))

/-- Every step of the machine is some steps of the model. -/
theorem Joined.step (mixes : Mixes program start S gate) {m m' : Machine Group waves} {s : State ι}
    (h : Joined S gate m s) (reachable : start.Reachable program m) (step : m.Step program m') :
    ∃ s', Joined S gate m' s' ∧ Path S.model s s' ∧ ∀ i, Goes S i m m' s s' := by
  obtain ⟨agent, acts⟩ := (Machine.agent_expected _ _ _ _ _).mp step
  have local_ := Machine.locality_expected Group waves program m m' agent acts
  have differ {i j : ι} (other : j ≠ i) : S.site j ≠ S.site i := fun same => other (mixes.apart same)
  have still {m' : Machine Group waves} {i : ι} {s' : State ι} (same : S.wave m' i = S.wave m i) : Goes S i m m' s s' :=
    ⟨.inl same, fun waits => .inl (by rw [same]; exact waits), fun done => by rw [same]; exact done⟩
  have away (words : (∀ o < S.counters.number, S.counters.word m' o = S.counters.word m o) ∧ (S.counters.Clean m → S.counters.Clean m')) (same : ∀ i, S.wave m' i = S.wave m i) :
      ∃ s', Joined S gate m' s' ∧ Path S.model s s' ∧ ∀ i, Goes S i m m' s s' :=
    ⟨s, ⟨⟨fun i => by rw [same]; exact h.stage i, fun o known => (words.1 o known).trans (h.word o known), words.2 h.clean⟩, fun g => (h.level g).imp fun _ level =>
      level.keep rfl (fun _ _ => rfl) (fun i _ => by rw [same]) fun _ _ _ => rfl⟩, .refl, fun i => still (same i)⟩
  have completes (h' : Group) (j' : Fin waves) (serves : ∀ g j, agent.Serves g j ↔ (h', j') = (g, j))
      (local_ : ∀ h j, (h, j) ≠ (h', j') → m'.wave h j = m.wave h j) :
      ∃ s', Joined S gate m' s' ∧ Path S.model s s' ∧ ∀ i, Goes S i m m' s s' := by
    by_cases here : ∃ i, S.site i = (h', j')
    · obtain ⟨i, here⟩ := here
      have own : agent.Serves (S.site i).1 (S.site i).2 := (serves _ _).mpr here.symm
      have others : ∀ j, j ≠ i → S.wave m' j = S.wave m j := fun j other => local_ _ _ fun same => differ other (same.trans here.symm)
      have status : (S.wave m' i).status = (S.wave m i).status := (serves_shorter acts own).2
      have statuses (j : ι) : (S.wave m' j).status = (S.wave m j).status := by
        by_cases same : j = i
        · rw [same]; exact status
        · rw [others j same]
      obtain ⟨s', linked, moves, known⟩ := h.toLinked.serve mixes.core reachable acts own others
      refine ⟨s', ⟨linked, fun g => (h.level g).imp fun _ level => ?_⟩, ?_, fun j => ?_⟩
      · rcases known with rfl | ⟨a, act, low, rfl⟩
        · exact level.keep rfl (fun _ _ => rfl) (fun j _ => by rw [statuses]) fun _ _ _ => rfl
        · have far := gate_far mixes low g
          refine level.keep ?_ (fun j _ => ?_) (fun j _ => by rw [statuses]) fun j at_ waits => ?_
          · rw [count_advance act]
            have : S.model.amount (gate g) (i, s.pos i) = 0 := by
              by_contra some_
              obtain ⟨n, arrive⟩ := arrives_of_amount some_
              rw [act] at arrive
              exact far n (Option.some.inj arrive)
            rw [this, Nat.add_zero]
          · by_cases same : j = i
            · rw [same, doneOf_advance act, ite_eq_right (far 1), Nat.add_zero]
            · exact doneOf_other same _
          · by_cases same : j = i
            · subst same
              have := (mixes.release j _ _ _ (h.stage j) waits).1
              have known : some a = some (.round _) := act.symm.trans this
              rw [Option.some.inj known] at low
              exact absurd low (Nat.not_lt.2 (mixes.beyond _))
            · exact ticket_other same
      · rcases moves with step | ⟨rfl, -⟩
        · exact .single ⟨i, step⟩
        · exact .refl
      · by_cases same : j = i
        · subst same
          refine ⟨.inr ?_, fun waits => .inl (by rw [status]; exact waits), fun done => by rw [status]; exact done⟩
          rcases moves with step | ⟨-, rest⟩
          · exact .inl (step_differs step)
          · exact .inr rest
        · exact still (others j same)
    · push Not at here
      exact away (mixes.alone m m' agent reachable acts fun i own => here i ((serves _ _).mp own).symm) fun i => local_ _ _ (here i)
  cases agent with
  | vm h' i => exact completes h' i (fun _ _ => Iff.rfl) local_.2
  | lgkm h' i position => exact completes h' i (fun _ _ => Iff.rfl) local_.2
  | flat h' i position => exact completes h' i (fun _ _ => Iff.rfl) local_.2
  | barrier g =>
    have words : ∀ o, S.counters.word m' o = S.counters.word m o := word_same _ local_.1 local_.2.1
    obtain ⟨⟨j, waits⟩, arrived, rfl⟩ := acts
    by_cases member : ∃ i, (S.site i).1 = g
    swap
    · push Not at member
      exact away ⟨fun o _ => words o, id⟩ fun i => congrFun (local_.2.2 _ (member i)) _
    obtain ⟨i₀, rfl⟩ := member
    obtain ⟨i, here⟩ := mixes.whole i₀ j
    have at_i : (S.site i).1 = (S.site i₀).1 := by rw [here]
    have waits : (S.wave m i).status = .barrier := by unfold Stages.wave; rw [here]; exact waits
    obtain ⟨round, level⟩ := h.level (S.site i₀).1
    -- No wave has ended, as all have the same number of barriers.
    have all : ∀ j, (S.site j).1 = (S.site i₀).1 → (S.wave m j).status = .barrier := by
      intro j same
      rcases mixes.awake j _ _ _ (h.stage j) with ⟨done, -, past⟩ | waits' | ⟨running, -⟩
      · exfalso
        have one := level.each j same
        rw [done, ite_eq_right (by decide)] at one
        have two := level.each i at_i
        rw [waits, ite_eq_left rfl] at two
        have total := mixes.level i j (at_i.trans same.symm)
        have part : doneOf S.model s i (.arrive (gate (S.site i₀).1) 1) ≤ (S.prog i).count (.arrive (gate (S.site i₀).1) 1) :=
          (List.take_sublist _ _).count_le _
        have whole : doneOf S.model s j (.arrive (gate (S.site i₀).1) 1) = (S.prog j).count (.arrive (gate (S.site i₀).1) 1) := by
          unfold doneOf; rw [List.take_of_length_le (show (S.model.prog j).length ≤ s.pos j from past)]; rfl
        rw [at_i] at total
        omega
      · exact waits'
      · exact absurd running (by have := arrived (S.site j).2; rw [← same] at this; exact this)
    have full : held S m (S.site i₀).1 = Finset.univ.filter fun j => (S.site j).1 = (S.site i₀).1 := by
      ext j; rw [mem_held, Finset.mem_filter]
      exact ⟨fun h => ⟨Finset.mem_univ _, h.1⟩, fun h => ⟨h.2, all j h.2⟩⟩
    have card : (held S m (S.site i₀).1).card = waves := by rw [full]; exact group_card mixes i₀
    have acts_ (j : ι) (same : (S.site j).1 = (S.site i₀).1) := mixes.release j _ _ _ (h.stage j) (all j same)
    obtain ⟨path, count⟩ := passed_path (M := S.model) (s := s) (gate (S.site i₀).1) (held S m (S.site i₀).1) fun j mem => by
      obtain ⟨same, waits'⟩ := mem_held.1 mem
      have act := (acts_ j same).1
      have level' : Level S gate m s (S.site j).1 round := by rw [same]; exact level
      have enabled := (level'.enabled mixes act waits').2 (by rw [same]; exact card)
      unfold Enabled at enabled
      rw [act] at enabled
      rw [same] at act enabled
      exact ⟨act, enabled⟩
    have opened (j : ι) (same : (S.site j).1 = (S.site i₀).1) : S.wave (m.openBarrier (S.site i₀).1) j = { S.wave m j with status := .running } := by
      have waits' := all j same
      unfold Stages.wave at waits' ⊢
      simp only [Machine.openBarrier, same, Function.update_self]
      rw [same] at waits'
      rw [ite_eq_left waits']
    have outside (j : ι) (other : (S.site j).1 ≠ (S.site i₀).1) : S.wave (m.openBarrier (S.site i₀).1) j = S.wave m j := congrFun (local_.2.2 _ other) _
    have position (j : ι) : (passed s (held S m (S.site i₀).1)).pos j = if (S.site j).1 = (S.site i₀).1 then s.pos j + 1 else s.pos j := by
      simp only [passed, full, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨_, ⟨⟨fun j => ?_, fun o known => ?_, h.clean⟩, fun g => ?_⟩, path, fun j => ?_⟩
    · rw [position]
      by_cases same : (S.site j).1 = (S.site i₀).1
      · rw [ite_eq_left same, opened j same]; exact (acts_ j same).2
      · rw [ite_eq_right same, outside j same]; exact h.stage j
    · rw [words o, h.word o known, count]
    · by_cases same : g = (S.site i₀).1
      · subst same
        have none : held S (m.openBarrier (S.site i₀).1) (S.site i₀).1 = ∅ := by
          ext j; rw [mem_held]
          simp only [Finset.notMem_empty, iff_false, not_and]
          intro same; rw [opened j same]; nofun
        refine ⟨round + 1, ?_, fun j same => ?_, fun j same waits' => ?_⟩
        · rw [count, level.count, none, card, Finset.card_empty, Nat.succ_mul, Nat.add_zero]
        · have act := (acts_ j same).1
          have one := level.each j same
          rw [all j same, ite_eq_left rfl] at one
          rw [opened j same, ite_eq_right (by nofun), ← one]
          unfold doneOf
          rw [position, ite_eq_left same]
          have get : (S.model.prog j)[s.pos j]? = some _ := act
          rw [List.take_add_one, get, List.count_append]
          simp
        · rw [opened j same] at waits'; cases waits'
      · obtain ⟨round', level'⟩ := h.level g
        refine ⟨round', level'.keep (count _) (fun j at_ => ?_) (fun j at_ => ?_) fun _ _ _ => rfl⟩
        · unfold doneOf; rw [position, ite_eq_right (by rw [at_]; exact same)]
        · rw [outside j (by rw [at_]; exact same)]
    · by_cases same : (S.site j).1 = (S.site i₀).1
      · have changed : passed s (held S m (S.site i₀).1) ≠ s := fun equal => by
          have := position j
          rw [equal, ite_eq_left same] at this
          omega
        exact ⟨.inr (.inl changed), fun _ => .inr changed, fun done => by rw [all j same] at done; cases done⟩
      · exact still (outside j same)
  | issue h' j' =>
    have words : ∀ o, S.counters.word m' o = S.counters.word m o := word_same _ local_.1 local_.2.1
    by_cases here : ∃ i, S.site i = (h', j')
    · obtain ⟨i, here⟩ := here
      obtain ⟨rfl, rfl⟩ : (S.site i).1 = h' ∧ (S.site i).2 = j' := by rw [here]; exact ⟨rfl, rfl⟩
      obtain ⟨w, issue, rfl⟩ := acts
      have self : S.wave (m.setWave (S.site i).1 (S.site i).2 w) i = w := Machine.setWave_self m (S.site i).1 (S.site i).2 w
      have others (j : ι) (other : j ≠ i) : S.wave (m.setWave (S.site i).1 (S.site i).2 w) j = S.wave m j := local_.2.2 _ _ (differ other)
      have running : (S.wave m i).status = .running := by cases issue <;> assumption
      have free : (S.wave m i).status ≠ .barrier := by rw [running]; decide
      rcases mixes.issue i _ _ _ _ (h.stage i) issue with ⟨status, stage, less⟩ | ⟨status, act, stage⟩
      · refine ⟨s, ⟨⟨fun j => ?_, fun o known => (words o).trans (h.word o known), h.clean⟩, fun g => (h.level g).imp fun _ level =>
          level.keep rfl (fun _ _ => rfl) (fun j _ => ?_) fun _ _ _ => rfl⟩, .refl, fun j => ?_⟩
        · by_cases same : j = i
          · subst same; rw [self]; exact stage
          · rw [others j same]; exact h.stage j
        · by_cases same : j = i
          · subst same
            exact ⟨.inr (.inr (.inl (by rw [self]; exact less))), fun waits => absurd waits free, fun done => by rw [running] at done; cases done⟩
          · exact still (others j same)
        · by_cases same : j = i
          · subst same; rw [self]; exact iff_of_false status free
          · rw [others j same]
      · have step : S.model.StepBy i s (S.model.advance i s) := ⟨by unfold Enabled; rw [act]; trivial, rfl⟩
        have position : (S.model.advance i s).pos i = s.pos i + 1 := Function.update_self (β := fun _ : ι => Nat) ..
        have position' (j : ι) (other : j ≠ i) : (S.model.advance i s).pos j = s.pos j := Function.update_of_ne other ..
        have amount (o : Nat) : S.model.amount o (i, s.pos i) = if gate (S.site i).1 = o then 1 else 0 := by
          rw [Model.amount, act]
        refine ⟨_, ⟨⟨fun j => ?_, fun o known => ?_, h.clean⟩, fun g => ?_⟩, .single ⟨i, step⟩, fun j => ?_⟩
        · by_cases same : j = i
          · subst same; rw [self, position]; exact stage _
          · rw [others j same, position' j same, ticket_other same]; exact h.stage j
        · rw [words o, h.word o known, count_advance act, amount, ite_eq_right (fun same => absurd known (Nat.not_lt.2 ((mixes.beyond _).trans_eq same))), Nat.add_zero]
        · obtain ⟨round, level⟩ := h.level g
          by_cases same : (S.site i).1 = g
          · subst same
            have grown : held S (m.setWave (S.site i).1 (S.site i).2 w) (S.site i).1 = insert i (held S m (S.site i).1) := by
              ext j
              rw [Finset.mem_insert, mem_held, mem_held]
              by_cases same : j = i
              · subst same; rw [self]; simp [status]
              · rw [others j same]; simp [same]
            have fresh : i ∉ held S m (S.site i).1 := fun mem => free (mem_held.1 mem).2
            have card : (held S (m.setWave (S.site i).1 (S.site i).2 w) (S.site i).1).card = (held S m (S.site i).1).card + 1 := by
              rw [grown, Finset.card_insert_of_notMem fresh]
            have few : (held S m (S.site i).1).card < waves := by
              rcases Nat.lt_or_eq_of_le (held_le mixes m i) with less | full
              · exact less
              · exact absurd (held_all mixes full rfl) free
            refine ⟨round, ?_, fun j same => ?_, fun j same waits => ?_⟩
            · rw [count_advance act, amount, ite_eq_left rfl, level.count, card, Nat.add_assoc]
            · by_cases other : j = i
              · subst other
                rw [doneOf_advance act, ite_eq_left rfl, level.each j rfl, ite_eq_right free, self, status, ite_eq_left rfl]
              · rw [doneOf_other other, others j other]; exact level.each j same
            · by_cases other : j = i
              · subst other
                have ticket : (S.model.advance j s).ticket j = S.model.ended s (gate (S.site j).1) % 2 := by
                  unfold advance; rw [act]; exact Function.update_self (β := fun _ : ι => Nat) ..
                rw [ticket, level.ended mixes, Nat.div_eq_of_lt few, Nat.add_zero]
              · rw [others j other] at waits
                rw [ticket_other other]; exact level.ticket j same waits
          · have far : gate (S.site i).1 ≠ gate g := fun equal => same (mixes.distinct equal)
            have other (j : ι) (at_ : (S.site j).1 = g) : j ≠ i := fun equal => same (equal ▸ at_)
            refine ⟨round, level.keep ?_ (fun j at_ => doneOf_other (other j at_) _) (fun j at_ => by rw [others j (other j at_)]) fun j at_ _ => ticket_other (other j at_)⟩
            rw [count_advance act, amount, ite_eq_right far, Nat.add_zero]
        · by_cases same : j = i
          · subst same
            exact ⟨.inr (.inl (step_differs step)), fun waits => absurd waits free, fun done => by rw [running] at done; cases done⟩
          · exact still (others j same)
    · push Not at here
      have keeps : S.counters.Clean m → S.counters.Clean m' := by obtain ⟨-, -, rfl⟩ := acts; exact id
      exact away ⟨fun o _ => words o, keeps⟩ fun i => local_.2.2 _ _ (here i)

/-- The same in an execution. -/
theorem Joined.follow (mixes : Mixes program start S gate) {m m' : Machine Group waves} {s : State ι}
    (h : Joined S gate m s) (reachable : start.Reachable program m) (step : m' = m ∨ m.Step program m') :
    ∃ s', Joined S gate m' s' ∧ Path S.model s s' ∧ ∀ i, Goes S i m m' s s' := by
  rcases step with rfl | step
  · exact ⟨s, h, .refl, fun _ => ⟨.inl rfl, .inl, id⟩⟩
  · exact h.step mixes reachable step

theorem reachable_joined (mixes : Mixes program start S gate) {m : Machine Group waves} (reachable : start.Reachable program m) :
    ∃ s, S.model.Reachable s ∧ Joined S gate m s := by
  induction reachable with
  | start => exact ⟨_, .start, .first mixes⟩
  | step before step ih =>
    obtain ⟨s, reached, joined⟩ := ih
    obtain ⟨s', joined', path, -⟩ := joined.step mixes before step
    exact ⟨s', path.reachable reached, joined'⟩

theorem mixed_passed_expected : MixedPassedExpected := by
  intro Group _ waves ι _ _ program start S gate P mixes plan m reachable
  obtain ⟨s, reached, joined⟩ := reachable_joined mixes reachable
  exact ⟨s, reached, joined.stage, (ordered_expected _ _ P plan s reached).2.2.2⟩

theorem mixed_separate_expected : MixedSeparateExpected := by
  intro Group _ waves ι _ _ program start S gate P uses mixes plan Shared covered apart m reachable i j other a first b second space byte shared
  obtain ⟨s, -, stage, order⟩ := mixed_passed_expected Group waves ι program start S gate P mixes plan m reachable
  exact separate_of_order stage order covered apart other first second shared

/-! ### Fair executions -/

/-- The states of the model along an execution. -/
noncomputable def along (mixes : Mixes program start S gate) {run : Nat → Machine Group waves} (E : Execution program start run) :
    ∀ n, { s : State ι // Joined S gate (run n) s }
  | 0 => ⟨.start _, E.start ▸ .first mixes⟩
  | n + 1 =>
    have next := (along mixes E n).2.follow mixes (E.reachable n) (E.step n)
    ⟨next.choose, next.choose_spec.1⟩

theorem along_step (mixes : Mixes program start S gate) {run : Nat → Machine Group waves} (E : Execution program start run) (n : Nat) :
    Path S.model (along mixes E n).1 (along mixes E (n + 1)).1 ∧ ∀ i, Goes S i (run n) (run (n + 1)) (along mixes E n).1 (along mixes E (n + 1)).1 :=
  ((along mixes E n).2.follow mixes (E.reachable n) (E.step n)).choose_spec.2

theorem along_reachable (mixes : Mixes program start S gate) {run : Nat → Machine Group waves} (E : Execution program start run) :
    ∀ n, S.model.Reachable (along mixes E n).1
  | 0 => .start
  | n + 1 => (along_step mixes E n).1.reachable (along_reachable mixes E n)

/-- From some time on the model stays where it is. -/
theorem rests_at_last (mixes : Mixes program start S gate) {run : Nat → Machine Group waves} (E : Execution program start run) :
    ∃ n, ∀ k, n ≤ k → (along mixes E k).1 = (along mixes E n).1 := by
  let sum (n : Nat) : Nat := ∑ i, (along mixes E n).1.pos i
  have bound (n : Nat) : sum n ≤ ∑ i, (S.prog i).length := Finset.sum_le_sum fun i _ => reachable_pos (along_reachable mixes E n) i
  have grows (n : Nat) : (along mixes E (n + 1)).1 = (along mixes E n).1 ∨ sum n < sum (n + 1) := (along_step mixes E n).1.sum
  have exists_max : ∃ n, ∀ k, sum k ≤ sum n := by
    by_contra none
    push Not at none
    have high : ∀ v, ∃ n, v ≤ sum n := by
      intro v
      induction v with
      | zero => exact ⟨0, Nat.zero_le _⟩
      | succ v ih => obtain ⟨n, h⟩ := ih; obtain ⟨k, more⟩ := none n; exact ⟨k, by omega⟩
    obtain ⟨n, h⟩ := high (∑ i, (S.prog i).length + 1)
    have := bound n
    omega
  obtain ⟨n, top⟩ := exists_max
  refine ⟨n, fun k later => ?_⟩
  induction k, later using Nat.le_induction with
  | base => rfl
  | succ k later ih =>
    rcases grows k with same | more
    · exact same.trans ih
    · have := top (k + 1)
      have : sum k = sum n := by show ∑ i, _ = ∑ i, _; rw [ih]
      omega

section Settled

variable {run : Nat → Machine Group waves} {n : Nat} {s : State ι}

/-- The model stays at `s` from `n` on. -/
structure Settled (S : Stages Group waves ι) (gate : Group → Nat) (run : Nat → Machine Group waves) (n : Nat) (s : State ι) : Prop where
  joined : ∀ k, n ≤ k → Joined S gate (run k) s
  goes : ∀ k, n ≤ k → ∀ i, Goes S i (run k) (run (k + 1)) s s

theorem Settled.own_step (mixes : Mixes program start S gate) (settled : Settled S gate run n s) (fair : Machine.Fair program run) (i : ι) {k : Nat} (later : n ≤ k)
    (running : (S.wave (run k) i).status = .running) : ∃ l, k ≤ l ∧ S.wave (run l) i = S.wave (run k) i ∧
      (S.fuel i (S.wave (run (l + 1)) i) < S.fuel i (S.wave (run l) i) ∨ ¬S.model.Enabled i s ∧ s.pos i < (S.prog i).length) := by
  by_contra never
  have fixed : ∀ l, k ≤ l → S.wave (run l) i = S.wave (run k) i := by
    intro l more
    induction l, more using Nat.le_induction with
    | base => rfl
    | succ l more ih =>
      rcases (settled.goes l (later.trans more) i).moves with same | changed | rest
      · exact same.trans ih
      · exact absurd rfl changed
      · exact absurd ⟨l, more, ih, rest⟩ never
  obtain ⟨agent, concerns, able⟩ : ∃ agent, Concerns S i agent ∧ ∀ l, k ≤ l → ∃ m', agent.Acts program (run l) m' := by
    rcases mixes.awake i _ _ _ ((settled.joined k later).stage i) with ⟨done, -⟩ | waits | ⟨-, some_ | ⟨w, issue⟩⟩
    · rw [running] at done; cases done
    · rw [running] at waits; cases waits
    · obtain ⟨agent, serves, able⟩ := serving (program := program) some_ (S.site i).1 (S.site i).2
      exact ⟨agent, .inr serves, fun l more => able _ (fixed l more)⟩
    · exact ⟨.issue (S.site i).1 (S.site i).2, .inl rfl, fun l more => ⟨_, w, by show Machine.Issue program (S.wave (run l) i) w; rw [fixed l more]; exact issue, rfl⟩⟩
  obtain ⟨l, more, acts⟩ := fair agent k able
  have same : S.wave (run (l + 1)) i = S.wave (run l) i := (fixed (l + 1) (by omega)).trans (fixed l more).symm
  rcases concerns with rfl | serves
  · obtain ⟨w, issue, next⟩ := acts
    have self : S.wave (run (l + 1)) i = w := by rw [next]; exact Machine.setWave_self ..
    rcases mixes.issue i _ _ _ _ ((settled.joined l (later.trans more)).stage i) issue with ⟨-, -, less⟩ | ⟨status, -⟩
    · rw [← self, same] at less; exact lt_irrefl _ less
    · rw [← self, same, fixed l more, running] at status; cases status
  · have less : (S.wave (run (l + 1)) i).outstanding.length < (S.wave (run l) i).outstanding.length := (serves_shorter acts serves).1
    rw [same] at less
    exact lt_irrefl _ less

/-- A wave ends, or comes to a barrier, or looks at a phase that has not ended. -/
theorem Settled.comes (mixes : Mixes program start S gate) (settled : Settled S gate run n s) (fair : Machine.Fair program run) (i : ι) : ∀ (fuel k : Nat), n ≤ k →
    S.fuel i (S.wave (run k) i) ≤ fuel → ∃ l, n ≤ l ∧ ((S.wave (run l) i).status = .done ∨ (S.wave (run l) i).status = .barrier ∨
      ¬S.model.Enabled i s ∧ s.pos i < (S.prog i).length) := by
  intro fuel
  induction fuel with
  | zero =>
    intro k later small
    rcases mixes.awake i _ _ _ ((settled.joined k later).stage i) with ⟨done, -⟩ | waits | ⟨running, -⟩
    · exact ⟨k, later, .inl done⟩
    · exact ⟨k, later, .inr (.inl waits)⟩
    · obtain ⟨l, more, wave, less | blocked⟩ := settled.own_step mixes fair i later running
      · rw [wave] at less; omega
      · exact ⟨l, later.trans more, .inr (.inr blocked)⟩
  | succ fuel ih =>
    intro k later small
    rcases mixes.awake i _ _ _ ((settled.joined k later).stage i) with ⟨done, -⟩ | waits | ⟨running, -⟩
    · exact ⟨k, later, .inl done⟩
    · exact ⟨k, later, .inr (.inl waits)⟩
    · obtain ⟨l, more, wave, less | blocked⟩ := settled.own_step mixes fair i later running
      · rw [wave] at less
        exact ih (l + 1) (by omega) (by omega)
      · exact ⟨l, later.trans more, .inr (.inr blocked)⟩

/-- No wave that could go on waits at a barrier forever. -/
theorem Settled.opens (mixes : Mixes program start S gate) (settled : Settled S gate run n s) (fair : Machine.Fair program run) (i : ι) {k : Nat} (later : n ≤ k)
    (waits : (S.wave (run k) i).status = .barrier) : ¬S.model.Enabled i s := by
  intro enabled
  have stays : ∀ l, k ≤ l → (S.wave (run l) i).status = .barrier := by
    intro l more
    induction l, more using Nat.le_induction with
    | base => exact waits
    | succ l more ih =>
      rcases (settled.goes l (later.trans more) i).waits ih with same | changed
      · exact same
      · exact absurd rfl changed
  have able : ∀ l, k ≤ l → ∃ m', Machine.Agent.Acts program (run l) m' (.barrier (S.site i).1) := by
    intro l more
    have joined := settled.joined l (later.trans more)
    obtain ⟨round, level⟩ := joined.level (S.site i).1
    have act := (mixes.release i _ _ _ (joined.stage i) (stays l more)).1
    have full := (level.enabled mixes act (stays l more)).1 enabled
    refine ⟨_, ⟨_, stays l more⟩, fun j running => ?_, rfl⟩
    obtain ⟨i', here⟩ := mixes.whole i j
    have := held_all mixes full (j := i') (by rw [here])
    unfold Stages.wave at this
    rw [here] at this
    rw [running] at this
    cases this
  obtain ⟨l, more, acts⟩ := fair _ k able
  have open_ : (S.wave (run (l + 1)) i).status = .running := by
    have waits := stays l more
    unfold Stages.wave at waits ⊢
    rw [acts.2.2]
    simp only [Machine.openBarrier, Function.update_self]
    rw [ite_eq_left waits]
  rw [stays (l + 1) (by omega)] at open_
  cases open_

end Settled

theorem mixed_ends_expected : MixedEndsExpected := by
  intro Group _ waves ι _ _ program start S gate P mixes plan
  refine ⟨fun m reachable stuck i => ?_, fun run E fair => ?_⟩
  · obtain ⟨s, -, joined⟩ := reachable_joined mixes reachable
    have each (i : ι) : (S.wave m i).status = .done ∨ (S.wave m i).status = .barrier := by
      rcases mixes.awake i _ _ _ (joined.stage i) with ⟨done, -⟩ | waits | ⟨-, some_ | ⟨w, issue⟩⟩
      · exact .inl done
      · exact .inr waits
      · obtain ⟨agent, -, able⟩ := serving (program := program) some_ (S.site i).1 (S.site i).2
        obtain ⟨m', acts⟩ := able m rfl
        exact absurd ((Machine.agent_expected _ _ _ _ _).mpr ⟨agent, acts⟩) (stuck m')
      · exact absurd (.issue (S.site i).1 (S.site i).2 issue) (stuck _)
    rcases each i with done | waits
    · exact done
    · refine absurd (.release (S.site i).1 ⟨_, waits⟩ fun j running => ?_) (stuck _)
      obtain ⟨i', here⟩ := mixes.whole i j
      have := each i'
      unfold Stages.wave at this
      rw [here] at this
      rcases this with h | h <;> rw [running] at h <;> cases h
  · obtain ⟨n, still⟩ := rests_at_last mixes E
    generalize state : (along mixes E n).1 = s at still
    have settled : Settled S gate run n s := by
      refine ⟨fun k later => still k later ▸ (along mixes E k).2, fun k later i => ?_⟩
      have := (along_step mixes E k).2 i
      rwa [still k later, still (k + 1) (by omega)] at this
    have reached : S.model.Reachable s := state ▸ along_reachable mixes E n
    have finished : S.model.Finished s := by
      by_contra open_
      obtain ⟨i, enabled⟩ := (finishes_expected _ _ P plan).1 s reached open_
      obtain ⟨k, later, done | waits | ⟨blocked, -⟩⟩ := settled.comes mixes fair i _ n le_rfl le_rfl
      · rcases mixes.awake i _ _ _ ((settled.joined k later).stage i) with ⟨-, -, past⟩ | waits | ⟨running, -⟩
        · exact absurd (enabled_inside enabled) (Nat.not_lt.2 past)
        · rw [done] at waits; cases waits
        · rw [done] at running; cases running
      · exact settled.opens mixes fair i later waits enabled
      · exact blocked enabled
    have each (i : ι) : ∃ k, n ≤ k ∧ (S.wave (run k) i).status = .done := by
      obtain ⟨k, later, done | waits | ⟨-, inside⟩⟩ := settled.comes mixes fair i _ n le_rfl le_rfl
      · exact ⟨k, later, done⟩
      · have act := (mixes.release i _ _ _ ((settled.joined k later).stage i) waits).1
        exact absurd (act_inside act) (Nat.not_lt.2 (finished i))
      · exact absurd inside (Nat.not_lt.2 (finished i))
    choose k later done using each
    refine ⟨max n (Finset.univ.sup k), fun l more i => ?_⟩
    have ended : ∀ l, k i ≤ l → (S.wave (run l) i).status = .done := by
      intro l more
      induction l, more using Nat.le_induction with
      | base => exact done i
      | succ l more ih => exact (settled.goes l ((later i).trans more) i).ends ih
    have ended := ended l ((Finset.le_sup (Finset.mem_univ i)).trans ((Nat.le_max_right _ _).trans more))
    refine ⟨ended, ?_⟩
    rcases mixes.awake i _ _ _ ((settled.joined l ((Nat.le_max_left _ _).trans more)).stage i) with ⟨-, idle, -⟩ | waits | ⟨running, -⟩
    · exact idle
    · rw [ended] at waits; cases waits
    · rw [ended] at running; cases running

theorem mixed_polls_expected : MixedPollsExpected := by
  intro Group _ waves ι _ _ program start S gate obeys whole beyond distinct low
  have free {i : ι} {k t : Nat} {w : Wave} (stage : S.stage i k t w) : w.status ≠ .barrier := by
    rcases obeys.awake i k t w stage with ⟨done, -⟩ | ⟨running, -⟩
    · rw [done]; decide
    · rw [running]; decide
  have none (i : ι) (g : Group) : .arrive (gate g) 1 ∉ S.prog i := fun mem => absurd (low i _ mem) (Nat.not_lt.2 (beyond g).1)
  refine ⟨obeys.apart, obeys.expected, obeys.zero, obeys.clean, fun i => ⟨obeys.first i, free (obeys.first i)⟩, fun g => (beyond g).1, distinct, fun g => (beyond g).2, whole, ?_, ?_, ?_,
    fun i k t w stage waits => absurd waits (free stage), obeys.complete, obeys.alone, fun i k t w stage => (obeys.awake i k t w stage).imp id .inr⟩
  · rintro i k g ⟨n, act⟩
    exact absurd (low i _ (List.mem_of_getElem? act)) (Nat.not_lt.2 (beyond g).1)
  · intro i j _
    rw [List.count_eq_zero_of_not_mem (none i _), List.count_eq_zero_of_not_mem (none j _)]
  · intro i k t w w' stage issue
    obtain ⟨stage', less⟩ := obeys.issue i k t w w' stage issue
    exact .inl ⟨free stage', stage', less⟩

end AMDGPU.Pipeline
