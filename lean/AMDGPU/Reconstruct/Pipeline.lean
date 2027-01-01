import AMDGPU.Reconstruct.PipelineSpec
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Push
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! Proofs of the statements in `PipelineSpec`.

The set of performed actions is closed under the edges of the plan. That alone fixes how many phases of each counter
have ended, and so what a wave sees. -/

set_option linter.unusedSectionVars false

namespace AMDGPU.Pipeline.Model

variable {ι : Type} [Fintype ι] [DecidableEq ι] {M : Model ι} {P : Plan ι}

instance (i : ι) (s : State ι) : Decidable (M.Enabled i s) := by unfold Enabled; split <;> infer_instance

instance (s : State ι) : Decidable (M.Finished s) := inferInstanceAs (Decidable (∀ _, _))

theorem act_lt {e : Event ι} {a : Act} (h : M.act e = some a) : e.2 < (M.prog e.1).length :=
  (List.getElem?_eq_some_iff.mp h).1

theorem mem_events {e : Event ι} : e ∈ M.events ↔ e.2 < (M.prog e.1).length := by
  obtain ⟨i, k⟩ := e
  simp [events]

theorem arrives_of_amount {o : Nat} {e : Event ι} (h : M.amount o e ≠ 0) : M.Arrives o e := by
  unfold amount at h
  split at h
  · rename_i o' amount found
    by_cases same : o' = o
    · exact ⟨amount, same ▸ found⟩
    · rw [ite_eq_right same] at h; exact absurd rfl h
  · exact absurd rfl h

theorem amount_arrive {o amount : Nat} {e : Event ι} (h : M.act e = some (.arrive o amount)) : M.amount o e = amount := by
  rw [Model.amount, h]; exact ite_eq_left rfl

theorem Arrives.mem {o : Nat} {e : Event ι} (h : M.Arrives o e) : e ∈ M.events :=
  mem_events.mpr (act_lt h.choose_spec)

theorem Waits.lt {o : Nat} {e : Event ι} (h : M.Waits o e) : e.2 < (M.prog e.1).length := by
  rcases h with ⟨_, h⟩ | h <;> exact act_lt h

theorem Arrives.not_waits {o o' : Nat} {e : Event ι} (h : M.Arrives o e) : ¬M.Waits o' e := by
  obtain ⟨_, h⟩ := h
  rintro (⟨_, wait⟩ | wait) <;> rw [h] at wait <;> cases wait

theorem Edge.valid {a b : Event ι} (h : M.Edge P a b) : a ∈ M.events ∧ b ∈ M.events := by
  cases h with
  | next inside => exact ⟨mem_events.mpr (Nat.lt_of_succ_lt inside), mem_events.mpr inside⟩
  | phase arrives waits => exact ⟨arrives.mem, mem_events.mpr waits.lt⟩

theorem Edge.elim {a b : Event ι} (h : M.Edge P a b) :
    (∃ i k, a = (i, k) ∧ b = (i, k + 1)) ∨ ∃ o, M.Arrives o a ∧ M.Waits o b ∧ P.num a = P.num b := by
  cases h with
  | next _ => exact .inl ⟨_, _, rfl, rfl⟩
  | phase arrives waits num => exact .inr ⟨_, arrives, waits, num⟩

theorem Before.valid {a b : Event ι} (h : M.Before P a b) : b ∈ M.events := by
  cases h with
  | single edge => exact edge.valid.2
  | tail _ edge => exact edge.valid.2

/-- The performed actions of a state with everything that the plan puts before them. -/
def Closed (M : Model ι) (P : Plan ι) (s : State ι) : Prop := ∀ a b, M.Edge P a b → s.Performed b → s.Performed a

theorem Closed.before {s : State ι} (h : M.Closed P s) {a b : Event ι} (order : M.Before P a b)
    (done : s.Performed b) : s.Performed a := by
  induction order with
  | single edge => exact h _ _ edge done
  | tail _ edge ih => exact ih (h _ _ edge done)

theorem Scheduled.batch (S : M.Scheduled P) {o phase : Nat} (inside : phase < P.phases o) :
    ∃ e, M.Arrives o e ∧ P.num e = phase := by
  have positive : (∑ e ∈ M.events with P.num e = phase, M.amount o e) ≠ 0 := by
    rw [S.exact o phase inside]; exact (S.need o phase).ne'
  obtain ⟨e, member, some⟩ := Finset.exists_ne_zero_of_sum_ne_zero positive
  exact ⟨e, arrives_of_amount some, (Finset.mem_filter.mp member).2⟩

/-- The arrivals of the earlier phases have been made when one of a later phase has. -/
theorem Closed.earlier (S : M.Scheduled P) {s : State ι} (h : M.Closed P s) {o : Nat} :
    ∀ (gap : Nat) {a b : Event ι}, M.Arrives o a → M.Arrives o b → P.num b = P.num a + gap + 1 →
      s.Performed b → s.Performed a
  | 0, _, _, first, second, same, done => h.before (S.early o _ _ first second (by omega)) done
  | gap + 1, a, b, first, second, same, done => by
    obtain ⟨e, arrives, num⟩ := S.batch (o := o) (phase := P.num a + 1) (by have := (S.arrives o b second).2; omega)
    exact h.before (S.early o _ _ first arrives num) (Closed.earlier S h gap arrives second (by omega) done)

theorem Closed.earlier' (S : M.Scheduled P) {s : State ι} (h : M.Closed P s) {o : Nat} {a b : Event ι}
    (first : M.Arrives o a) (second : M.Arrives o b) (less : P.num a < P.num b) (done : s.Performed b) :
    s.Performed a :=
  h.earlier S (P.num b - P.num a - 1) first second (by omega) done

theorem total_mono (o : Nat) : Monotone (M.total o) := fun _ _ le =>
  Finset.sum_le_sum_of_subset (Finset.range_mono le)

theorem total_succ (o phases : Nat) : M.total o (phases + 1) = M.total o phases + M.need o phases :=
  Finset.sum_range_succ _ _

theorem le_total (S : M.Scheduled P) (o : Nat) : ∀ phases, phases ≤ M.total o phases
  | 0 => Nat.zero_le _
  | phases + 1 => by
    have := le_total S o phases
    have := S.need o phases
    rw [total_succ]; omega

theorem ended_eq (S : M.Scheduled P) {s : State ι} {o phase : Nat} (low : M.total o phase ≤ M.count s o)
    (high : M.count s o < M.total o (phase + 1)) : M.ended s o = phase := by
  refine le_antisymm ?_ (Nat.le_findGreatest ((le_total S o phase).trans low) low)
  by_contra more
  have spec : M.total o (M.ended s o) ≤ M.count s o :=
    Nat.findGreatest_spec (P := fun phases => M.total o phases ≤ M.count s o) (Nat.zero_le _) (by simp [total])
  have := total_mono (M := M) o (show phase + 1 ≤ M.ended s o by omega)
  omega

theorem total_eq (S : M.Scheduled P) (o : Nat) : ∀ phase ≤ P.phases o,
    M.total o phase = ∑ e ∈ M.events with P.num e < phase, M.amount o e
  | 0, _ => by simp [total]
  | phase + 1, inside => by
    rw [total_succ, total_eq S o phase (by omega), ← S.exact o phase (by omega), ← Finset.sum_union]
    · refine Finset.sum_congr (Finset.ext fun e => ?_) fun _ _ => rfl
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨a, b⟩ | ⟨a, b⟩) <;> exact ⟨a, by omega⟩
      · rintro ⟨a, b⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp b with b | b
        · exact .inl ⟨a, b⟩
        · exact .inr ⟨a, b⟩
    · rw [Finset.disjoint_filter]
      intro e _ a b; omega

/-- The phases that have ended are those whose arrivals have all been made. -/
theorem Closed.ended (S : M.Scheduled P) {s : State ι} (h : M.Closed P s) (o : Nat) :
    M.ended s o ≤ P.phases o ∧ (∀ a, M.Arrives o a → P.num a < M.ended s o → s.Performed a) ∧
      (M.ended s o = P.phases o ∨ ∃ a, M.Arrives o a ∧ P.num a = M.ended s o ∧ ¬s.Performed a) := by
  classical
  -- The first phase with an arrival that is missing.
  have some : ∃ phase, phase = P.phases o ∨ ∃ a, M.Arrives o a ∧ P.num a = phase ∧ ¬s.Performed a := ⟨_, .inl rfl⟩
  let phase := Nat.find some
  have least : ∀ less < phase, ¬(less = P.phases o ∨ ∃ a, M.Arrives o a ∧ P.num a = less ∧ ¬s.Performed a) :=
    fun less => Nat.find_min some
  have inside : phase ≤ P.phases o := Nat.find_min' some (.inl rfl)
  have made : ∀ a, M.Arrives o a → P.num a < phase → s.Performed a := by
    intro a arrives less
    by_contra missing
    exact least _ less (.inr ⟨a, arrives, rfl, missing⟩)
  have last : ∀ a, M.Arrives o a → s.Performed a → P.num a ≤ phase := by
    intro a arrives done
    by_contra more
    rcases Nat.find_spec some with top | ⟨b, first, num, missing⟩
    · have := (S.arrives o a arrives).2
      change phase = _ at top
      omega
    · exact missing (h.earlier' S first arrives (by change P.num b = phase at num; omega) done)
  have found : M.ended s o = phase := by
    apply ended_eq S
    · rw [total_eq S o phase inside]
      refine Finset.sum_le_sum_of_ne_zero fun e member positive => ?_
      obtain ⟨valid, less⟩ := Finset.mem_filter.mp member
      exact Finset.mem_filter.mpr ⟨valid, made e (arrives_of_amount positive) less⟩
    · -- Those of this phase are not all there, or the last phase has too few.
      have split : M.count s o ≤ M.total o phase + ∑ e ∈ M.events with P.num e = phase ∧ s.Performed e, M.amount o e := by
        rw [total_eq S o phase inside, ← Finset.sum_union]
        · refine Finset.sum_le_sum_of_ne_zero fun e member positive => ?_
          obtain ⟨valid, done⟩ := Finset.mem_filter.mp member
          have := last e (arrives_of_amount positive) done
          rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
          rcases Nat.lt_or_eq_of_le this with less | same
          · exact .inl ⟨valid, less⟩
          · exact .inr ⟨valid, same, done⟩
        · rw [Finset.disjoint_filter]
          rintro e _ a ⟨b, -⟩; omega
      have few : ∑ e ∈ M.events with P.num e = phase ∧ s.Performed e, M.amount o e < M.need o phase := by
        have part : (M.events.filter fun e => P.num e = phase ∧ s.Performed e) ⊆ M.events.filter fun e => P.num e = phase :=
          Finset.monotone_filter_right _ fun _ _ h => h.1
        rcases Nat.lt_or_eq_of_le inside with less | top
        · rcases Nat.find_spec some with top | ⟨a, arrives, num, missing⟩
          · exact absurd top less.ne
          · rw [← S.exact o phase less]
            refine Finset.sum_lt_sum_of_subset part (Finset.mem_filter.mpr ⟨arrives.mem, num⟩)
              (fun member => missing (Finset.mem_filter.mp member).2.2) (S.arrives o a arrives).1 fun _ _ _ => Nat.zero_le _
        · have := S.rest o
          rw [← top] at this
          exact (Finset.sum_le_sum_of_subset part).trans_lt this
      rw [total_succ]; omega
  rw [found]
  exact ⟨inside, made, Nat.find_spec some⟩

theorem Closed.ended_le (S : M.Scheduled P) {s : State ι} (h : M.Closed P s) {o : Nat} {a : Event ι}
    (arrives : M.Arrives o a) (missing : ¬s.Performed a) : M.ended s o ≤ P.num a := by
  by_contra more
  exact missing ((h.ended S o).2.1 a arrives (by omega))

theorem Closed.le_ended (S : M.Scheduled P) {s : State ι} (h : M.Closed P s) {o : Nat} {a : Event ι}
    (arrives : M.Arrives o a) (done : s.Performed a) : P.num a ≤ M.ended s o := by
  rcases (h.ended S o).2.2 with top | ⟨b, first, num, missing⟩
  · rw [top]; exact (S.arrives o a arrives).2
  · by_contra more
    exact missing (h.earlier' S first arrives (by omega) done)

theorem Closed.ended_gt (S : M.Scheduled P) {s : State ι} (h : M.Closed P s) {o : Nat} {w : Event ι}
    (waits : M.Waits o w) (all : ∀ a, M.Arrives o a → P.num a = P.num w → s.Performed a) : P.num w < M.ended s o := by
  obtain ⟨a, arrives, num⟩ := S.batch (S.enough o w waits)
  rcases (h.ended S o).2.2 with top | ⟨b, first, same, missing⟩
  · rw [top]; exact S.enough o w waits
  · have := h.le_ended S arrives (all a arrives num)
    rcases Nat.lt_or_eq_of_le this with less | equal
    · omega
    · exact absurd (all b first (by omega)) missing

theorem performed_advance {s : State ι} {i : ι} {e : Event ι} :
    (M.advance i s).Performed e ↔ s.Performed e ∨ e = (i, s.pos i) := by
  obtain ⟨j, k⟩ := e
  unfold State.Performed advance
  by_cases same : j = i
  · subst same; simp; omega
  · simp [same]

/-- What holds in every reachable state. -/
structure Inv (M : Model ι) (P : Plan ι) (s : State ι) : Prop where
  closed : M.Closed P s
  inside : ∀ i, s.pos i ≤ (M.prog i).length
  ticket : ∀ i o, M.act (i, s.pos i) = some (.round o) → s.ticket i % 2 = P.num (i, s.pos i) % 2 ∧
    P.num (i, s.pos i) ≤ M.ended s o

theorem not_performed {s : State ι} (i : ι) : ¬s.Performed (i, s.pos i) := Nat.lt_irrefl _

/-- Adding the next action of a wave keeps the order, if the arrivals before a wait have been made. -/
theorem Closed.advance {s : State ι} (h : M.Closed P s) (i : ι)
    (all : ∀ o a, M.Arrives o a → M.Waits o (i, s.pos i) → P.num a = P.num (i, s.pos i) → s.Performed a) :
    M.Closed P (M.advance i s) := by
  intro a b edge done
  rw [performed_advance] at done ⊢
  rcases done with done | rfl
  · exact .inl (h a b edge done)
  · left
    rcases edge.elim with ⟨j, k, rfl, same⟩ | ⟨o, arrives, waits, num⟩
    · obtain ⟨rfl, next⟩ := Prod.mk.inj same
      show k < s.pos i
      omega
    · exact all _ _ arrives waits num

/-- An arrival belongs to the phase that is open. -/
theorem Inv.arrival (S : M.Scheduled P) {s : State ι} (h : M.Inv P s) {i : ι} {o amount : Nat}
    (act : M.act (i, s.pos i) = some (.arrive o amount)) : M.ended s o = P.num (i, s.pos i) := by
  have arrives : M.Arrives o (i, s.pos i) := ⟨amount, act⟩
  have after : M.Closed P (M.advance i s) := h.closed.advance i fun _ _ _ waits => absurd waits arrives.not_waits
  refine le_antisymm (h.closed.ended_le S arrives (not_performed i)) ?_
  rcases (h.closed.ended S o).2.2 with top | ⟨b, first, num, missing⟩
  · rw [top]; exact (S.arrives o _ arrives).2
  · by_contra more
    rcases performed_advance.mp (after.earlier' S first arrives (by omega) (performed_advance.mpr (.inr rfl))) with done | rfl
    · exact missing done
    · omega

/-- What a wave sees tells whether its phase has ended. -/
theorem Inv.sees (S : M.Scheduled P) {s : State ι} (h : M.Inv P s) {i : ι} {o : Nat}
    (waits : M.Waits o (i, s.pos i)) : M.Enabled i s ↔ P.num (i, s.pos i) < M.ended s o := by
  -- The counter is at most one phase ahead, because the wave has not seen the end of its own.
  have high : M.ended s o ≤ P.num (i, s.pos i) + 1 := by
    by_cases more : P.num (i, s.pos i) + 1 < P.phases o
    · obtain ⟨a, arrives, num, order⟩ := S.lapping o _ waits more
      exact num ▸ h.closed.ended_le S arrives fun done => not_performed i (h.closed.before order done)
    · have := (h.closed.ended S o).1; omega
  rcases waits with ⟨p, act⟩ | act
  · obtain ⟨parity, previous⟩ := S.parity _ _ o p act
    have low : P.num (i, s.pos i) ≤ M.ended s o := by
      rcases previous with zero | ⟨w, waits, less, earlier, before, order⟩
      · omega
      · have done : s.Performed w := by
          have here : s.Performed (i, earlier) := before
          rcases order with rfl | order
          · exact here
          · exact h.closed.before order here
        have := h.closed.ended_gt S waits fun a arrives num => h.closed _ _ (.phase arrives waits num) done
        omega
    unfold Enabled; rw [act]; dsimp only
    omega
  · obtain ⟨ticket, low⟩ := h.ticket i o act
    unfold Enabled; rw [act]; dsimp only
    omega

theorem ended_advance_le (S : M.Scheduled P) {s : State ι} {i : ι} (h : M.Closed P s) (o : Nat)
    (h' : M.Closed P (M.advance i s)) : M.ended s o ≤ M.ended (M.advance i s) o := by
  rcases (h'.ended S o).2.2 with top | ⟨a, arrives, num, missing⟩
  · rw [top]; exact (h.ended S o).1
  · rw [← num]
    exact h.ended_le S arrives fun done => missing (performed_advance.mpr (.inl done))

theorem Inv.start (S : M.Scheduled P) : M.Inv P (.start ι) where
  closed _ _ _ done := absurd done (Nat.not_lt_zero _)
  inside _ := Nat.zero_le _
  ticket i o act := by
    obtain ⟨before, none, -⟩ := S.round i 0 o act
    omega

theorem Inv.step (S : M.Scheduled P) {s s' : State ι} (h : M.Inv P s) {i : ι} (step : M.StepBy i s s') : M.Inv P s' := by
  obtain ⟨enabled, rfl⟩ := step
  have closed : M.Closed P (M.advance i s) := h.closed.advance i fun o a arrives waits num =>
    (h.closed.ended S o).2.1 a arrives (num ▸ (h.sees S waits).mp enabled)
  refine ⟨closed, fun j => ?_, fun j o act => ?_⟩
  · show Function.update s.pos i (s.pos i + 1) j ≤ _
    by_cases same : j = i
    · subst same
      rw [Function.update_self]
      unfold Enabled at enabled
      split at enabled
      any_goals exact act_lt ‹_›
      exact enabled.elim
    · rw [Function.update_of_ne same]; exact h.inside j
  · by_cases same : j = i
    · subst same
      have position : (M.advance j s).pos j = s.pos j + 1 := Function.update_self (β := fun _ : ι => Nat) ..
      rw [position] at act ⊢
      obtain ⟨before, next, arrives, num⟩ := S.round j _ o act
      obtain rfl : s.pos j = before := by omega
      obtain ⟨amount, arrive⟩ := arrives
      have now := h.arrival S arrive
      have ticket : (M.advance j s).ticket j = M.ended s o % 2 := by
        unfold advance; rw [arrive]; exact Function.update_self ..
      rw [ticket, ← num, now]
      exact ⟨Nat.mod_mod _ _, now ▸ ended_advance_le S h.closed o closed⟩
    · have position : (M.advance i s).pos j = s.pos j := Function.update_of_ne same ..
      have ticket : (M.advance i s).ticket j = s.ticket j := by
        unfold advance; dsimp only
        generalize M.act (i, s.pos i) = next
        rcases next with _ | ⟨_ | _ | _⟩
        · rfl
        · exact Function.update_of_ne same ..
        · rfl
        · rfl
      rw [position] at act ⊢
      rw [ticket]
      exact ⟨(h.ticket j o act).1, (h.ticket j o act).2.trans (ended_advance_le S h.closed o closed)⟩

theorem Reachable.inv (S : M.Scheduled P) {s : State ι} (h : M.Reachable s) : M.Inv P s := by
  induction h with
  | start => exact .start S
  | step _ _ step ih => exact ih.step S step

theorem Inv.stable (S : M.Scheduled P) {s s' : State ι} (h : M.Inv P s) {i j : ι} (enabled : M.Enabled i s) (other : j ≠ i)
    (step : M.StepBy j s s') : M.Enabled i s' := by
  have after := h.step S step
  obtain ⟨-, rfl⟩ := step
  have position : (M.advance j s).pos i = s.pos i := Function.update_of_ne other.symm ..
  cases act : M.act (i, s.pos i) with
  | none => unfold Enabled at enabled; rw [act] at enabled; exact enabled.elim
  | some a =>
    have seen {o} (waits : M.Waits o (i, s.pos i)) : M.Enabled i (M.advance j s) := by
      have waits' : M.Waits o (i, (M.advance j s).pos i) := position ▸ waits
      rw [after.sees S waits', position]
      exact ((h.sees S waits).mp enabled).trans_le (ended_advance_le S h.closed o after.closed)
    cases a with
    | arrive => unfold Enabled; rw [position, act]; trivial
    | parity o p => exact seen (.inl ⟨p, act⟩)
    | round o => exact seen (.inr act)

/-- The first action that is missing can be done. -/
theorem Inv.progress (S : M.Scheduled P) {s : State ι} (h : M.Inv P s) (open_ : ¬M.Finished s) : ∃ i, M.Enabled i s := by
  classical
  obtain ⟨rank, order⟩ := S.acyclic
  unfold Finished at open_
  push Not at open_
  obtain ⟨j, short⟩ := open_
  obtain ⟨e, member, least⟩ := Finset.exists_min_image (M.events.filter fun e => ¬s.Performed e) rank
    ⟨(j, s.pos j), Finset.mem_filter.mpr ⟨mem_events.mpr short, not_performed j⟩⟩
  obtain ⟨valid, missing⟩ := Finset.mem_filter.mp member
  have before {a} (edge : M.Edge P a e) : s.Performed a := by
    by_contra not
    exact absurd (order _ _ edge) (Nat.not_lt.mpr (least a (Finset.mem_filter.mpr ⟨edge.valid.1, not⟩)))
  obtain ⟨i, k⟩ := e
  have inside : k < (M.prog i).length := mem_events.mp valid
  obtain rfl : k = s.pos i := by
    refine le_antisymm ?_ (Nat.not_lt.mp missing)
    cases k with
    | zero => exact Nat.zero_le _
    | succ k => exact before (.next inside)
  refine ⟨i, ?_⟩
  have found : M.act (i, s.pos i) = some (M.prog i)[s.pos i] := List.getElem?_eq_getElem inside
  generalize (M.prog i)[s.pos i] = a at found
  have ready {o} (waits : M.Waits o (i, s.pos i)) : M.Enabled i s :=
    (h.sees S waits).mpr (h.closed.ended_gt S waits fun a arrives num => before (.phase arrives waits num))
  cases a with
  | arrive => unfold Enabled; rw [found]; trivial
  | parity o p => exact ready (.inl ⟨p, found⟩)
  | round o => exact ready (.inr found)

theorem Run.reachable {run : Nat → State ι} (R : M.Run run) : ∀ k, M.Reachable (run k)
  | 0 => R.start ▸ .start
  | k + 1 => by
    rcases R.step k with same | ⟨i, step⟩
    · exact same ▸ R.reachable k
    · exact .step i (R.reachable k) step

/-- A wave that can go on does so at some time. -/
theorem Run.acts (S : M.Scheduled P) {run : Nat → State ι} (R : M.Run run) (fair : M.Fair run) {k : Nat} {i : ι}
    (enabled : M.Enabled i (run k)) : ∃ n, k ≤ n ∧ M.StepBy i (run n) (run (n + 1)) := by
  by_contra none
  push Not at none
  refine absurd (fair i k fun n le => ?_) (by push Not; exact none)
  induction n, le using Nat.le_induction with
  | base => exact enabled
  | succ n le ih =>
    rcases R.step n with same | ⟨j, step⟩
    · exact same ▸ ih
    · by_cases other : j = i
      · exact absurd (other ▸ step) (none n le)
      · exact ((R.reachable n).inv S).stable S ih other step

/-- The actions that are left. -/
def left (M : Model ι) (s : State ι) : Nat := ∑ i, ((M.prog i).length - s.pos i)

theorem Run.pos_mono {run : Nat → State ι} (R : M.Run run) (i : ι) : Monotone fun k => (run k).pos i :=
  monotone_nat_of_le_succ fun k => by
    rcases R.step k with same | ⟨j, -, step⟩
    · rw [same]
    · rw [step]
      show _ ≤ Function.update (run k).pos j ((run k).pos j + 1) i
      by_cases other : i = j
      · subst other; rw [Function.update_self]; exact Nat.le_succ _
      · rw [Function.update_of_ne other]

theorem Run.finishes (S : M.Scheduled P) {run : Nat → State ι} (R : M.Run run) (fair : M.Fair run) :
    ∀ (budget k : Nat), M.left (run k) ≤ budget → ∃ n, M.Finished (run n)
  | 0, k, small => ⟨k, fun i => by
      have := Finset.sum_eq_zero_iff.mp (Nat.le_zero.mp small) i (Finset.mem_univ i)
      omega⟩
  | budget + 1, k, small => by
    by_cases done : M.Finished (run k)
    · exact ⟨k, done⟩
    obtain ⟨i, enabled⟩ := ((R.reachable k).inv S).progress S done
    obtain ⟨n, le, step⟩ := R.acts S fair enabled
    refine R.finishes S fair budget (n + 1) (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le ?_ small))
    have inside := ((R.reachable (n + 1)).inv S).inside i
    refine Finset.sum_lt_sum (fun j _ => Nat.sub_le_sub_left (R.pos_mono j (by omega : k ≤ n + 1)) _)
      ⟨i, Finset.mem_univ i, ?_⟩
    have := R.pos_mono i le
    have next : (run (n + 1)).pos i = (run n).pos i + 1 := by rw [step.2]; exact Function.update_self ..
    dsimp only at this
    omega

end Model

open Model

theorem ordered_expected : OrderedExpected := by
  intro ι _ _ M P S s reachable
  have h := reachable.inv S
  exact ⟨fun o w waits done => h.closed.ended_gt S waits fun a arrives num => h.closed _ _ (.phase arrives waits num) done,
    fun o a arrives done => h.closed.le_ended S arrives done, fun i o amount act => h.arrival S act,
    fun a b order done => h.closed.before order done⟩

theorem stable_expected : StableExpected := fun _ _ _ _ _ S _ reachable _ enabled _ _ other step =>
  (reachable.inv S).stable S enabled other step

theorem finishes_expected : FinishesExpected := by
  intro ι _ _ M P S
  refine ⟨fun s reachable open_ => (reachable.inv S).progress S open_, fun run R fair => ?_⟩
  obtain ⟨n, done⟩ := R.finishes S fair _ 0 le_rfl
  exact ⟨n, fun k le i => (done i).trans (R.pos_mono i le)⟩

theorem transport_expected : TransportExpected := by
  intro ι _ _ M P need S positive same
  have edge {a b} : Model.Edge ⟨M.prog, need⟩ P a b ↔ M.Edge P a b := by
    constructor <;> rintro (inside | ⟨arrives, waits, num⟩)
    · exact .next inside
    · exact .phase arrives waits num
    · exact .next inside
    · exact .phase arrives waits num
  have before {a b} (h : M.Before P a b) : Model.Before ⟨M.prog, need⟩ P a b := Relation.TransGen.mono (fun _ _ => edge.mpr) _ _ h
  refine ⟨positive, S.arrives, fun o phase inside => (S.exact o phase inside).trans (same o phase (.inr inside)).symm, fun o => ?_, S.enough,
    fun o a b first second next => before (S.early o a b first second next), fun o w waits inside => ?_, ?_, fun i k o p act => ?_, S.round⟩
  · by_cases used : ∃ e, M.Arrives o e
    · exact lt_of_lt_of_eq (S.rest o) (same o _ (.inl used)).symm
    · refine lt_of_eq_of_lt (Finset.sum_eq_zero fun e _ => ?_) (positive o _)
      by_contra some_
      exact used ⟨e, arrives_of_amount (M := M) some_⟩
  · obtain ⟨a, arrives, num, order⟩ := S.lapping o w waits inside
    exact ⟨a, arrives, num, before order⟩
  · obtain ⟨rank, increasing⟩ := S.acyclic
    exact ⟨rank, fun a b h => increasing a b (edge.mp h)⟩
  · obtain ⟨parity, first | ⟨w, waits, num, earlier, less, here | order⟩⟩ := S.parity i k o p act
    · exact ⟨parity, .inl first⟩
    · exact ⟨parity, .inr ⟨w, waits, num, earlier, less, .inl here⟩⟩
    · exact ⟨parity, .inr ⟨w, waits, num, earlier, less, .inr (before order)⟩⟩

theorem circular_expected : CircularExpected := by
  unfold CircularExpected
  intro M
  have stuck : ∀ i, ¬M.Enabled i (.start (Fin 2)) := by decide
  refine ⟨fun P S => ?_, fun s reachable => ?_⟩
  · obtain ⟨i, enabled⟩ := (finishes_expected _ M P S).1 _ .start (by decide)
    exact stuck i enabled
  · have : s = .start (Fin 2) := by
      induction reachable with
      | start => rfl
      | step i _ step ih => exact absurd (ih ▸ step.1) (stuck i)
    rw [this]; rfl

theorem lapping_expected : LappingExpected := by
  unfold LappingExpected
  intro M
  let s := M.advance 0 (M.advance 0 (.start (Fin 2)))
  have reachable : M.Reachable s := .step 0 (.step 0 .start ⟨by decide, rfl⟩) ⟨by decide, rfl⟩
  have open_ : ¬M.Finished s := by decide
  have stuck : ∀ i, ¬M.Enabled i s := by decide
  refine ⟨fun P S => ?_, s, reachable, open_, stuck⟩
  obtain ⟨i, enabled⟩ := (finishes_expected _ M P S).1 _ reachable open_
  exact stuck i enabled

theorem bounded_expected : BoundedExpected := by
  intro ι _ _ M run n start steps
  have inside {i : ι} {s : State ι} (enabled : M.Enabled i s) : s.pos i < (M.prog i).length := by
    unfold Model.Enabled at enabled
    split at enabled
    any_goals exact act_lt ‹_›
    exact enabled.elim
  have count : ∀ k ≤ n, ∑ i, (run k).pos i = k ∧ ∀ i, (run k).pos i ≤ (M.prog i).length := by
    intro k small
    induction k with
    | zero => rw [start]; exact ⟨by simp [State.start], fun _ => Nat.zero_le _⟩
    | succ k ih =>
      obtain ⟨total, most⟩ := ih (by omega)
      obtain ⟨i, enabled, next⟩ := steps k (by omega)
      rw [next]
      refine ⟨?_, fun j => ?_⟩
      · have one : Function.update (run k).pos i ((run k).pos i + 1) = fun j => (run k).pos j + if j = i then 1 else 0 := by
          funext j
          by_cases here : j = i
          · subst here; simp
          · simp [here]
        show ∑ j, Function.update (run k).pos i ((run k).pos i + 1) j = k + 1
        rw [one, Finset.sum_add_distrib, total, Finset.sum_ite_eq' Finset.univ i fun _ => 1, ite_eq_left (Finset.mem_univ i)]
      · show Function.update (run k).pos i ((run k).pos i + 1) j ≤ _
        by_cases here : j = i
        · subst here; rw [Function.update_self]; exact inside enabled
        · rw [Function.update_of_ne here]; exact most j
  obtain ⟨total, most⟩ := count n le_rfl
  rw [← total]
  exact Finset.sum_le_sum fun i _ => most i

end AMDGPU.Pipeline
