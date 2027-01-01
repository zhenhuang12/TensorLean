import AMDGPU.Lowering.Instr.ArriveRow
import AMDGPU.Lowering.Instr.NamedBarrier
import AMDGPU.Reconstruct.BarHistorySpec
import AMDGPU.Reconstruct.NumberedCode

/-! Proofs for the histories of an mbarrier and of a numbered barrier. -/

namespace AMDGPU.Lowering.Rows

variable {Group : Type} [DecidableEq Group] {waves : Nat}

/-- Arrivals up to the end of the phase. -/
theorem Phase.arrivals_within (p : Phase) (valid : p.Valid) (none_ : p.tx = 0) (count : Nat) (few : count ≤ p.pending) : p.arrivals count =
    if count = p.pending then { p with number := p.number + 1, pending := p.expected } else { p with pending := p.pending - count } := by
  have positive := valid.open_
  rcases Nat.eq_zero_or_pos count with zero | some_
  · subst zero
    rw [ite_eq_right (by omega)]
    rfl
  · rw [Phase.arrivals, ← (phase_word_expected p valid none_).2.2.2.2.2.2.1 count some_ few, Phase.arrive, Phase.close, none_]
    by_cases last : count = p.pending
    · rw [ite_eq_left ⟨by simp only; omega, rfl⟩, ite_eq_left last]
    · rw [ite_eq_right (fun both => by have := both.1; simp only at this; omega), ite_eq_right last]

theorem Phase.turns_word (count : Nat) : ∀ (p : Phase) (old : Word), p.Valid → p.tx = 0 → old.toNat = p.word →
    ((AtomicOp.inc.eval · (phaseLimit p.expected) 0)^[count] old).toNat = (p.arrivals count).word := by
  induction count with
  | zero => exact fun p old _ _ same => same
  | succ count step =>
    intro p old valid none_ same
    obtain ⟨valid', none', expected⟩ := p.arrive_valid valid none_
    rw [Function.iterate_succ_apply, Phase.arrivals, Function.iterate_succ_apply, ← expected]
    exact step _ _ valid' none' (by rw [expected]; exact p.arrive_word valid none_ old same)

/-- The arrivals since the first phase began. -/
theorem Phase.arrivals_position (count : Nat) : ∀ p : Phase, p.Valid → p.tx = 0 → (p.arrivals count).Valid ∧ (p.arrivals count).expected = p.expected ∧
    p.number ≤ (p.arrivals count).number ∧
    (p.arrivals count).number * p.expected + (p.expected - (p.arrivals count).pending) = p.number * p.expected + (p.expected - p.pending) + count := by
  induction count with
  | zero => exact fun p valid _ => ⟨valid, rfl, le_rfl, rfl⟩
  | succ count step =>
    intro p valid none_
    obtain ⟨valid', none', expected⟩ := p.arrive_valid valid none_
    obtain ⟨a, b, c, d⟩ := step _ valid' none'
    have positive := valid.open_
    have most := valid.most
    rw [expected] at b d
    have all : p.arrivals (count + 1) = (p.arrive 1).arrivals count := Function.iterate_succ_apply ..
    rw [all, d]
    have one := p.arrive_one valid none_
    by_cases last : p.pending = 1
    · rw [ite_eq_left last] at one
      rw [one] at c ⊢
      refine ⟨one ▸ a, one ▸ b, by simp only at c; omega, ?_⟩
      simp only [Nat.add_mul, Nat.one_mul]
      omega
    · rw [ite_eq_right last] at one
      rw [one] at c ⊢
      exact ⟨one ▸ a, one ▸ b, c, by simp only; omega⟩

theorem excess_expected : ExcessExpected := by
  intro p count valid none_
  obtain ⟨valid', expected, rises, position⟩ := p.arrivals_position count valid none_
  have a := valid.open_
  have b := valid.most
  have c := valid'.open_
  have d := valid'.most
  obtain ⟨more, number⟩ := Nat.exists_eq_add_of_le rises
  rw [number, Nat.add_mul] at position
  rw [number]
  rcases more with _ | _ | more
  · simp only [Nat.zero_mul] at position
    omega
  · simp only [Nat.one_mul, Nat.zero_add] at position
    omega
  · have : (more + 1 + 1) * p.expected = more * p.expected + 2 * p.expected := by ring
    rw [this] at position
    have := Nat.zero_le (more * p.expected)
    omega

/-! ### The mbarrier -/

/-- What the state of AMD knows of the barrier of PTX. -/
def Follows (extra : Nat) (state : BarState) : Prop :=
  ∀ p, state.phase = some p → state.limit = p.expected + extra ∧ p.tx = (state.asked.sum : Nat) ∧ (∀ bytes ∈ state.asked, 0 < bytes) ∧
    Phase.Valid ⟨p.number, p.pending + state.asked.length + state.coming, state.limit, 0⟩ ∧
    p.pending ≤ p.expected ∧ state.word.toNat = Phase.word ⟨p.number, p.pending + state.asked.length + state.coming, state.limit, 0⟩ ∧
    0 < p.expected ∧ 0 < p.pending + state.asked.length

theorem sum_zero {asked : List Nat} (sizes : ∀ bytes ∈ asked, 0 < bytes) : asked.sum = 0 ↔ asked.length = 0 := by
  cases asked with
  | nil => simp
  | cons first rest =>
    have := sizes first List.mem_cons_self
    simp only [List.sum_cons, List.length_cons]
    omega

/-- `n` turns at the word, where PTX has the phase `p'` afterwards. -/
theorem follows_turns {extra n coming : Nat} {state : BarState} {p p' : Phase} {asked : List Nat} {word : Word} (old : Follows extra state) (here : state.phase = some p)
    (few : n ≤ p.pending + state.asked.length + state.coming) (sizes : ∀ bytes ∈ asked, 0 < bytes) (tx : p'.tx = (asked.sum : Nat)) (expected : p'.expected = p.expected)
    (turned : word.toNat = ((Phase.mk p.number (p.pending + state.asked.length + state.coming) state.limit 0).arrivals n).word)
    (ends : n = p.pending + state.asked.length + state.coming → p'.number = p.number + 1 ∧ p'.pending = p.expected ∧ asked = [] ∧ coming = extra)
    (goes : n ≠ p.pending + state.asked.length + state.coming → p'.number = p.number ∧
      p'.pending + asked.length + coming = p.pending + state.asked.length + state.coming - n ∧ p'.pending ≤ p.pending ∧
      0 < p'.pending + asked.length) :
    Follows extra ⟨some p', asked, coming, state.limit, word⟩ := by
  obtain ⟨limit, -, -, valid, most, -, some_, -⟩ := old p here
  rintro _ ⟨rfl⟩
  have within := Phase.arrivals_within _ valid rfl n few
  have open_ := valid.open_
  have bound := valid.most
  have small := valid.small
  simp only at open_ bound small within
  refine ⟨by simp only [expected, limit], tx, sizes, ?_, ?_, ?_, expected ▸ some_, ?_⟩
  · by_cases last : n = p.pending + state.asked.length + state.coming
    · obtain ⟨-, b, c, d⟩ := ends last
      refine ⟨?_, ?_, small⟩ <;> simp only [b, c, d, List.length_nil] <;> omega
    · obtain ⟨-, b, -, -⟩ := goes last
      refine ⟨?_, ?_, small⟩ <;> simp only [b] <;> omega
  · by_cases last : n = p.pending + state.asked.length + state.coming
    · rw [(ends last).2.1, expected]
    · rw [expected]
      exact (goes last).2.2.1.trans most
  · simp only
    rw [turned, within]
    by_cases last : n = p.pending + state.asked.length + state.coming
    · obtain ⟨a, b, c, d⟩ := ends last
      rw [ite_eq_left last, a, b, c, d]
      simp only [List.length_nil, Nat.add_zero, limit]
    · obtain ⟨a, b, -⟩ := goes last
      rw [ite_eq_right last, a, b]
  · by_cases last : n = p.pending + state.asked.length + state.coming
    · simp only [(ends last).2.1]
      omega
    · exact (goes last).2.2.2

theorem follows_next {extra : Nat} {state : BarState} {event : BarEvent} (old : Follows extra state) (right : ¬event.Wrong state.phase)
    (planned : ¬event.Unplanned extra state) : Follows extra (state.next extra event) := by
  classical
  obtain ⟨phase, asked, coming, limit, word⟩ := state
  obtain ⟨onTime, planned⟩ := not_or.mp planned
  cases event with
  | init count =>
    rintro _ ⟨rfl⟩
    cases phase with
    | some p => exact absurd trivial right
    | none =>
      simp only [BarEvent.Wrong, not_or] at right
      simp only at planned
      simp only [BarState.next, Phase.init, List.sum_nil, List.length_nil, BarEvent.write]
      refine ⟨trivial, rfl, by simp, ⟨?_, ?_, ?_⟩, le_rfl, ?_, by omega, by omega⟩
      · simp only; omega
      · simp only; omega
      · simp only [phaseMost] at planned ⊢; omega
      · simp [Phase.word]
  | inval => exact fun p here => by cases here
  | test =>
    have same : BarState.next extra ⟨phase, asked, coming, limit, word⟩ .test = ⟨phase, asked, coming, limit, word⟩ := by
      have still : ¬BarEvent.test.Ends phase := fun ⟨p, p', here, there, differ⟩ => differ (by
        rw [show BarEvent.test.next phase = phase from by cases phase <;> rfl, here] at there
        cases there
        rfl)
      simp only [BarState.next, still, ite_false, BarEvent.left, BarEvent.write, BarEvent.turns, Function.iterate_zero, id]
      cases phase <;> rfl
    rw [same]
    exact old
  | fill =>
    cases phase with
    | none => exact absurd trivial right
    | some p =>
      have still : ¬BarEvent.fill.Ends (some p) := fun ⟨q, q', here, there, differ⟩ => differ (by cases here; cases there; rfl)
      obtain ⟨-, tx, sizes, valid, -, same, -, open_⟩ := old p rfl
      simp only at planned tx sizes same open_
      have turned := Phase.turns_word BarEvent.fill.turns _ word valid rfl same
      simp only [BarState.next, still, ite_false, BarEvent.left, BarEvent.write, BarEvent.next]
      refine follows_turns (n := 1) old rfl (by simp only; omega) sizes tx rfl turned (fun last => ?_) fun _ => ⟨rfl, by simp only; omega, le_rfl, open_⟩
      simp only at last
      omega
  | expect bytes =>
    cases phase with
    | none => exact absurd trivial right
    | some p =>
      have still : ¬(BarEvent.expect bytes).Ends (some p) := fun ⟨q, q', here, there, differ⟩ => differ (by cases here; cases there; rfl)
      obtain ⟨-, tx, sizes, -, -, same, -, more⟩ := old p rfl
      simp only at planned tx sizes same more
      simp only [BarState.next, still, ite_false, BarEvent.left, BarEvent.write, BarEvent.turns, Function.iterate_zero, id, BarEvent.next, Option.map_some]
      have open_ := (old p rfl).2.2.2.1.open_
      simp only at open_
      by_cases zero : bytes = 0
      · subst zero
        rw [ite_eq_left rfl, ite_eq_left rfl]
        refine follows_turns (n := 0) old rfl (Nat.zero_le _) sizes (by simpa [Phase.expectTx] using tx) rfl same (fun last => ?_) fun _ => ⟨rfl, rfl, le_rfl, more⟩
        simp only at last
        omega
      · rw [ite_eq_right zero, ite_eq_right zero]
        refine follows_turns (n := 0) old rfl (Nat.zero_le _) (fun size member => ?_) ?_ rfl same (fun last => ?_) fun _ => ⟨rfl, ?_, le_rfl, by simp⟩
        · rcases List.mem_cons.mp member with rfl | member
          · omega
          · exact sizes size member
        · simp only [Phase.expectTx, tx, List.sum_cons]
          push_cast
          ring
        · simp only at last
          omega
        · have : coming ≠ 0 := fun none_ => planned ⟨zero, none_⟩
          simp only [Phase.expectTx, List.length_cons]
          omega
  | arrive count bytes =>
    cases phase with
    | none => exact absurd trivial right
    | some p =>
      obtain ⟨expected, tx, sizes, valid, most, same, -, more⟩ := old p rfl
      simp only [BarEvent.Wrong, not_or, Nat.not_lt] at right
      simp only at tx sizes same expected more
      have open_ := valid.open_
      simp only at open_
      have turned := Phase.turns_word (BarEvent.arrive count bytes).turns _ word valid rfl same
      simp only at turned
      by_cases zero : bytes = 0
      · subst zero
        have next : (p.expectTx 0).arrive count = if p.pending - count = 0 ∧ asked.length = 0 then { p with number := p.number + 1, pending := p.expected }
            else { p with pending := p.pending - count } := by
          simp only [Phase.arrive, Phase.close, Phase.expectTx, Nat.cast_zero, add_zero, tx, Nat.cast_eq_zero, sum_zero sizes]
        by_cases last : p.pending - count = 0 ∧ asked.length = 0
        · rw [ite_eq_left last] at next
          have ends : (BarEvent.arrive count 0).Ends (some p) := ⟨p, _, rfl, rfl, by
            change ((p.expectTx 0).arrive count).number ≠ p.number
            rw [next]
            simp⟩
          have none_ : coming = 0 := by
            by_contra more
            exact onTime ⟨ends, more⟩
          simp only [BarState.next, ends, ite_true, BarEvent.next, Option.map_some, BarEvent.write, next]
          have empty : asked = [] := List.eq_nil_of_length_eq_zero last.2
          refine follows_turns (n := count) old rfl (by simp only; omega) sizes tx rfl turned (fun _ => ⟨rfl, rfl, empty, rfl⟩) fun differ => ?_
          simp only at differ
          omega
        · rw [ite_eq_right last] at next
          have ends : ¬(BarEvent.arrive count 0).Ends (some p) := fun ⟨q, q', here, there, differ⟩ => differ (by
            cases here
            cases there
            change ((p.expectTx 0).arrive count).number = p.number
            rw [next])
          simp only [BarState.next, ends, ite_false, ite_true, BarEvent.next, Option.map_some, BarEvent.write, next, BarEvent.left]
          refine follows_turns (n := count) old rfl (by simp only; omega) sizes tx rfl turned (fun all => ?_) fun _ => ⟨rfl, by simp only; omega, by simp only; omega, by
            have : p.pending - count ≠ 0 ∨ asked.length ≠ 0 := by tauto
            simp only
            omega⟩
          simp only at all
          have none_ : coming ≠ 0 ∨ p.pending - count ≠ 0 ∨ asked.length ≠ 0 := by tauto
          omega
      · have next : (p.expectTx bytes).arrive count = { p with tx := p.tx + bytes, pending := p.pending - count } :=
          ite_eq_right fun both => by
            have : p.tx + (bytes : Int) = 0 := both.2
            omega
        have ends : ¬(BarEvent.arrive count bytes).Ends (some p) := fun ⟨q, q', here, there, differ⟩ => differ (by
          cases here
          cases there
          change ((p.expectTx bytes).arrive count).number = p.number
          rw [next])
        simp only [BarEvent.turns, ite_eq_right zero] at turned
        simp only [BarState.next, ends, ite_false, ite_eq_right zero, BarEvent.next, Option.map_some, BarEvent.write, next, BarEvent.left]
        refine follows_turns (n := count - 1) old rfl (by simp only; omega) (fun size member => ?_) ?_ rfl (by simpa only [BarEvent.turns, ite_eq_right zero] using turned)
          (fun all => ?_) fun _ => ⟨rfl, by simp only [List.length_cons]; omega, by simp only; omega, by simp⟩
        · rcases List.mem_cons.mp member with rfl | member
          · omega
          · exact sizes size member
        · simp only [tx, List.sum_cons]
          push_cast
          ring
        · simp only at all
          omega
  | done bytes =>
    cases phase with
    | none => exact absurd trivial right
    | some p =>
      obtain ⟨expected, tx, sizes, valid, most, same, -, more⟩ := old p rfl
      simp only [not_not] at tx sizes same expected planned more
      have open_ := valid.open_
      simp only at open_
      have turned := Phase.turns_word (BarEvent.done bytes).turns _ word valid rfl same
      simp only at turned
      have total : bytes + (asked.erase bytes).sum = asked.sum := List.sum_erase planned
      have fewer : (asked.erase bytes).length + 1 = asked.length := by
        have := List.length_erase_of_mem planned
        have := List.length_pos_of_mem planned
        omega
      have sizes' : ∀ size ∈ asked.erase bytes, 0 < size := fun size inside => sizes size (List.mem_of_mem_erase inside)
      have left : p.tx - bytes = ((asked.erase bytes).sum : Nat) := by
        rw [tx, ← total]
        push_cast
        ring
      have next : p.completeTx bytes = if p.pending = 0 ∧ (asked.erase bytes).length = 0 then ⟨p.number + 1, p.expected, p.expected, ((asked.erase bytes).sum : Nat)⟩
          else ⟨p.number, p.pending, p.expected, ((asked.erase bytes).sum : Nat)⟩ := by
        simp only [Phase.completeTx, Phase.close, left, Nat.cast_eq_zero, sum_zero sizes']
      by_cases last : p.pending = 0 ∧ (asked.erase bytes).length = 0
      · rw [ite_eq_left last] at next
        have ends : (BarEvent.done bytes).Ends (some p) := ⟨p, _, rfl, rfl, by
          change (p.completeTx bytes).number ≠ p.number
          rw [next]
          simp⟩
        have none_ : coming = 0 := by
          by_contra more
          exact onTime ⟨ends, more⟩
        simp only [BarState.next, ends, ite_true, BarEvent.next, Option.map_some, BarEvent.write, next]
        refine follows_turns (n := 1) old rfl (by simp only; omega) sizes' rfl rfl turned (fun _ => ⟨rfl, rfl, List.eq_nil_of_length_eq_zero last.2, rfl⟩) fun differ => ?_
        simp only at differ
        omega
      · rw [ite_eq_right last] at next
        have ends : ¬(BarEvent.done bytes).Ends (some p) := fun ⟨q, q', here, there, differ⟩ => differ (by
          cases here
          cases there
          change (p.completeTx bytes).number = p.number
          rw [next])
        simp only [BarState.next, ends, ite_false, BarEvent.next, Option.map_some, BarEvent.write, next, BarEvent.left]
        refine follows_turns (n := 1) old rfl (by simp only; omega) sizes' rfl rfl turned (fun all => ?_) fun _ => ⟨rfl, by simp only; omega, le_rfl, by
          have : p.pending ≠ 0 ∨ (asked.erase bytes).length ≠ 0 := by tauto
          simp only
          omega⟩
        simp only at all
        have : p.pending ≠ 0 ∨ (asked.erase bytes).length ≠ 0 := by tauto
        omega

theorem follows_after {extra : Nat} (events : List BarEvent) : ∀ state : BarState, Follows extra state → ¬BarFails extra state events →
    Follows extra (state.after extra events) := by
  induction events with
  | nil => exact fun state old _ => old
  | cons event events ih =>
    intro state old fine
    have first := not_or.mp fun wrong => fine ⟨[], event, events, rfl, wrong⟩
    exact ih _ (follows_next old first.1 first.2) fun ⟨before, event', rest, same, wrong⟩ => fine ⟨event :: before, event', rest, by rw [same]; rfl, wrong⟩

theorem phase_after {extra : Nat} (events : List BarEvent) : ∀ state : BarState, (state.after extra events).phase = events.foldl BarEvent.next state.phase := by
  induction events with
  | nil => exact fun _ => rfl
  | cons event events ih => exact fun state => ih _

/-- The word does not matter for the rest of the state. -/
theorem after_word {extra : Nat} (events : List BarEvent) : ∀ (state : BarState) (word : Word),
    ∃ word', BarState.after extra { state with word := word } events = { state.after extra events with word := word' } := by
  induction events with
  | nil => exact fun _ word => ⟨word, rfl⟩
  | cons event events ih => exact fun state word => ih (state.next extra event) _

theorem after_append {extra : Nat} (state : BarState) (a b : List BarEvent) : state.after extra (a ++ b) = (state.after extra a).after extra b := List.foldl_append ..

theorem bar_history_expected : BarHistoryExpected Group waves := by
  intro run g place extra events record k past fine state
  have follows : ∀ k, ¬BarFails extra {} ((List.range k).flatMap events) →
      Follows extra { ({} : BarState).after extra ((List.range k).flatMap events) with word := ((run k).lds g).read place } := by
    intro k
    induction k with
    | zero => exact fun _ p here => by cases here
    | succ k ih =>
      intro fine
      have split : (List.range (k + 1)).flatMap events = (List.range k).flatMap events ++ events k := by
        simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      rw [split] at fine ⊢
      have before := ih fun ⟨before, event, rest, same, wrong⟩ => fine ⟨before, event, rest ++ events k, by rw [same]; simp, wrong⟩
      have next := follows_after (events k) _ before fun ⟨part, event, rest, same, wrong⟩ => by
        refine fine ⟨(List.range k).flatMap events ++ part, event, rest, by rw [same]; simp, ?_⟩
        obtain ⟨word, equal⟩ := after_word (extra := extra) part (({} : BarState).after extra ((List.range k).flatMap events)) (((run k).lds g).read place)
        rw [after_append]
        simp only [equal] at wrong
        exact wrong
      obtain ⟨word, equal⟩ := after_word (extra := extra) (events k) (({} : BarState).after extra ((List.range k).flatMap events)) (((run k).lds g).read place)
      have value := record k
      simp only [equal] at value
      rw [equal] at next
      rw [after_append, value]
      exact next
  refine ⟨phase_after past {}, fun p here => ?_⟩
  obtain ⟨limit, tx, -, valid, -, word, -, -⟩ := follows k fine p here
  refine ⟨limit, tx, word, fun parity => ?_⟩
  have last := (phase_word_expected _ valid rfl).2.2.2.2.2.2.2 parity
  rw [← word] at last
  exact last

/-! ### The numbered barrier -/

/-- The words have the rounds, and an open round still misses arrivals. -/
structure Counted (rounds : CountedRounds) (words : Nat → Phase) : Prop where
  open_ : rounds.warps ≠ [] → 32 * rounds.warps.length < rounds.count
  words : ∀ count, 0 < count → count % 32 = 0 → count ≤ 32 * phaseMost →
    (words count).Valid ∧ (words count).tx = 0 ∧ (words count).expected = count / 32 ∧ (words count).number = rounds.ended count ∧
    (words count).pending = count / 32 - if count = rounds.count then rounds.warps.length else 0

theorem Counted.next {rounds : CountedRounds} {words : Nat → Phase} {arrival : Nat × Nat} (old : Counted rounds words) (right : ¬rounds.Wrong arrival)
    (small : arrival.2 ≤ 32 * phaseMost) : Counted (rounds.next arrival) (Function.update words arrival.2 ((words arrival.2).arrive 1)) := by
  obtain ⟨warp, count⟩ := arrival
  simp only [CountedRounds.Wrong, not_or, not_not, not_and] at right small ⊢
  obtain ⟨positive, whole, same⟩ := right
  obtain ⟨valid, none_, expected, number, pending⟩ := old.words count (by omega) whole small
  have pending : (words count).pending = count / 32 - rounds.warps.length := by
    rw [pending]
    by_cases empty : rounds.warps = []
    · simp [empty]
    · rw [ite_eq_left (same empty)]
  have room := old.open_
  have one := (words count).arrive_one valid none_
  obtain ⟨valid', none', expected'⟩ := (words count).arrive_valid valid none_
  have others : ∀ other, other ≠ count → (if other = rounds.count then rounds.warps.length else 0) = 0 := fun other differ => by
    split_ifs with is
    · by_contra some_
      exact differ (is.trans (same fun empty => some_ (by rw [empty]; rfl)).symm)
    · rfl
  have open_ := valid.open_
  by_cases last : count ≤ 32 * (rounds.warps.length + 1)
  · have next : rounds.next (warp, count) = ⟨Function.update rounds.ended count (rounds.ended count + 1), [], count⟩ := by
      simp only [CountedRounds.next, List.length_append, List.length_singleton, last, ite_true]
    rw [next]
    refine ⟨fun some_ => absurd rfl some_, fun other some_ whole' small' => ?_⟩
    by_cases is : other = count
    · subst is
      rw [ite_eq_left (by omega)] at one
      simp only [Function.update_self, List.length_nil, ite_self, Nat.sub_zero]
      refine ⟨valid', none', expected'.trans expected, ?_, ?_⟩ <;> rw [one] <;> simp only [number, expected]
    · have there := old.words other some_ whole' small'
      rw [others other is] at there
      simpa only [Function.update_of_ne is, List.length_nil, ite_self] using there
  · have next : rounds.next (warp, count) = ⟨rounds.ended, rounds.warps ++ [warp], count⟩ := by
      simp only [CountedRounds.next, List.length_append, List.length_singleton, last, ite_false]
    rw [next]
    refine ⟨fun _ => by simp only [List.length_append, List.length_singleton]; omega, fun other some_ whole' small' => ?_⟩
    by_cases is : other = count
    · subst is
      rw [ite_eq_right (by omega)] at one
      simp only [Function.update_self, List.length_append, List.length_singleton, ite_true]
      refine ⟨valid', none', expected'.trans expected, ?_, ?_⟩ <;> rw [one] <;> simp only [number, pending]
      omega
    · have there := old.words other some_ whole' small'
      rw [others other is] at there
      simpa only [Function.update_of_ne is, ite_eq_right is] using there

theorem counted_after (arrivals : List (Nat × Nat)) : ∀ (rounds : CountedRounds) (words : Nat → Phase), Counted rounds words →
    (∀ arrival ∈ arrivals, arrival.2 ≤ 32 * phaseMost) →
    (∀ before arrival rest, arrivals = before ++ arrival :: rest → ¬(rounds.after before).Wrong arrival) →
    Counted (rounds.after arrivals) (countedWords words arrivals) := by
  induction arrivals with
  | nil => exact fun _ _ old _ _ => old
  | cons arrival arrivals ih =>
    intro rounds words old small right
    exact ih _ _ (old.next (right [] arrival arrivals rfl) (small _ List.mem_cons_self)) (fun other member => small other (List.mem_cons_of_mem _ member))
      fun before other rest same => right (arrival :: before) other rest (by rw [same]; rfl)

theorem counted_rounds_expected : CountedRoundsExpected := by
  intro arrivals small fine
  refine (counted_after arrivals {} _ ⟨fun some_ => absurd rfl some_, fun count positive whole few => ?_⟩ small
    fun before arrival rest same wrong => fine ⟨before, arrival, rest, same, wrong⟩).words
  refine ⟨⟨?_, le_rfl, ?_⟩, rfl, rfl, rfl, ?_⟩
  · simp only [Phase.init]; omega
  · simp only [Phase.init, phaseMost] at few ⊢; omega
  · simp [Phase.init]

/-- The step of the numbers of the warps. -/
theorem levels_next {warps : Nat} (some_ : 0 < warps) {rounds : BarRounds} {words : BarWords} {event : RoundEvent} (stand : LevelsStand warps rounds.free words.over words.level)
    (present : ∀ warp, event.warp = warp → warp < warps ∧ warp ∉ rounds.free.ended) :
    LevelsStand warps (rounds.next warps event).free (words.next warps event).over (words.next warps event).level := by
  obtain ⟨low, live⟩ := present _ rfl
  have step := (barrier_levels_expected warps some_).2 _ _ _ stand _ low live
  cases event with
  | counted warp count => exact stand
  | free warp => exact step.1
  | exit warp => exact step.2.1

theorem mixed_rounds_expected : MixedRoundsExpected := by
  intro warps some_ events
  suffices all : ∀ (rounds : BarRounds) (words : BarWords), Counted rounds.counted words.counts → LevelsStand warps rounds.free words.over words.level →
      (∀ event ∈ events, ∀ warp count, event = .counted warp count → count ≤ 32 * phaseMost) →
      (∀ before event rest, events = before ++ event :: rest → ¬event.Wrong warps (rounds.after warps before)) →
      Counted (rounds.after warps events).counted (words.after warps events).counts ∧
        LevelsStand warps (rounds.after warps events).free (words.after warps events).over (words.after warps events).level by
    intro small fine
    obtain ⟨counted, levels⟩ := all {} {} ⟨fun some_ => absurd rfl some_, (counted_rounds_expected [] (by simp) fun ⟨before, _, _, same, _⟩ => by simp at same)⟩
      (barrier_levels_expected warps some_).1 small fun before event rest same wrong => fine ⟨before, event, rest, same, wrong⟩
    exact ⟨counted.words, levels⟩
  induction events with
  | nil => exact fun _ _ counted levels _ _ => ⟨counted, levels⟩
  | cons event events ih =>
    intro rounds words counted levels small right
    have first := right [] event events rfl
    have present : ∀ warp, event.warp = warp → warp < warps ∧ warp ∉ rounds.free.ended := by
      rintro _ rfl
      exact not_not.mp (not_or.mp first).1
    refine ih _ _ ?_ (levels_next some_ levels present) (fun other member => small other (List.mem_cons_of_mem _ member))
      fun before other rest same => right (event :: before) other rest (by rw [same]; rfl)
    have first := (not_or.mp first).2
    cases event with
    | counted warp count => exact counted.next (not_or.mp first).1 (small _ List.mem_cons_self warp count rfl)
    | free warp => exact counted
    | exit warp => exact counted

end AMDGPU.Lowering.Rows
