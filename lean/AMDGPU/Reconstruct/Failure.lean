import AMDGPU.Lowering.Instr.WarpBarrier
import AMDGPU.Reconstruct.FailureSpec
import AMDGPU.Reconstruct.RemoteCode

/-! Proofs for the failure states of the allocator and of `clusterlaunchcontrol`. -/

namespace AMDGPU.Lowering.Rows

variable {Group : Type} [DecidableEq Group] {waves : Nat}

theorem AllocState.after_append (state : AllocState) (a b : List AllocEvent) : state.after (a ++ b) = (state.after a).after b := List.foldl_append ..

theorem closed_iff (events : List AllocEvent) (rank : Bool) : ∀ state : AllocState, (state.after events).closed rank = true ↔
    state.closed rank = true ∨ ∃ gone, .relinquish gone ∈ events ∧ rank ∈ ranksOf gone := by
  induction events with
  | nil => simp [AllocState.after]
  | cons event events ih =>
    intro state
    change ((state.next event).after events).closed rank = true ↔ _
    rw [ih]
    cases event with
    | alloc which n first => simp [AllocState.next]
    | dealloc which first n => simp [AllocState.next]
    | relinquish which =>
      simp only [AllocState.next, Bool.or_eq_true, decide_eq_true_eq, List.mem_cons, AllocEvent.relinquish.injEq]
      constructor
      · rintro ((here | old) | ⟨gone, member, here⟩)
        · exact .inr ⟨which, .inl rfl, here⟩
        · exact .inl old
        · exact .inr ⟨gone, .inr member, here⟩
      · rintro (old | ⟨gone, rfl | member, here⟩)
        · exact .inl (.inr old)
        · exact .inl (.inl here)
        · exact .inr ⟨gone, member, here⟩

theorem alloc_fails_expected : AllocFailsExpected := by
  intro before which
  refine ⟨fun n first => or_congr_left ?_, id⟩
  simp only [closed_iff, Bool.false_eq_true, false_or]
  exact ⟨fun ⟨rank, here, gone, member, same⟩ => ⟨gone, member, rank, here, same⟩, fun ⟨gone, member, rank, here, same⟩ => ⟨rank, here, gone, member, same⟩⟩

/-- Operations that leave the word leave the live allocations. -/
theorem live_still : ∀ (events : List AllocEvent) (state : AllocState), events.filter AllocEvent.moves = [] → (state.after events).live = state.live := by
  intro events
  induction events with
  | nil => exact fun _ _ => rfl
  | cons event events ih =>
    intro state none
    cases event with
    | relinquish which => exact ih _ (by simpa [AllocEvent.moves] using none)
    | alloc which n first => simp [AllocEvent.moves] at none
    | dealloc which first n => simp [AllocEvent.moves] at none

/-- One step of a run. -/
theorem history_step {events : List AllocEvent} {state : AllocState} {before after : Word} (one : (events.filter AllocEvent.moves).length ≤ 1)
    (lands : ∀ event ∈ events, event.Lands before after) (quiet : events.filter AllocEvent.moves = [] → after = before)
    (fine : ∀ pre event rest, events = pre ++ event :: rest → ¬event.Wrong (state.after pre)) (columns : Columns state.live before) :
    Columns (state.after events).live after ∧
      ∀ pre which n first rest, events = pre ++ .alloc which n first :: rest → Lowest (state.after pre).live (ranksOf which) n first := by
  -- At the event that changes the word, the live allocations are still those of the state before.
  have only : ∀ pre event rest, events = pre ++ event :: rest → event.moves = true →
      (state.after pre).live = state.live ∧ (state.after events).live = ((state.after pre).next event).live := fun pre event rest same move => by
    subst same
    simp only [List.filter_append, List.filter_cons, move, if_true, List.length_append, List.length_cons] at one
    have left : pre.filter AllocEvent.moves = [] := List.eq_nil_of_length_eq_zero (by omega)
    have right : rest.filter AllocEvent.moves = [] := List.eq_nil_of_length_eq_zero (by omega)
    refine ⟨live_still pre state left, ?_⟩
    rw [AllocState.after_append]
    exact live_still rest _ right
  refine ⟨?_, fun pre which n first rest same => ?_⟩
  · by_cases none : events.filter AllocEvent.moves = []
    · rw [live_still events state none, quiet none]
      exact columns
    · obtain ⟨event, member⟩ := List.exists_mem_of_ne_nil _ none
      obtain ⟨member, move⟩ := List.mem_filter.mp member
      obtain ⟨pre, rest, same⟩ := List.append_of_mem member
      obtain ⟨live, last⟩ := only pre event rest same move
      have land := lands event member
      have right := fine pre event rest same
      rw [last]
      cases event with
      | relinquish which => exact absurd move Bool.false_ne_true
      | alloc which n first =>
        change Columns ((state.after pre).live.alloc _ _ _) after
        rw [live]
        exact (land _ columns).2
      | dealloc which first n =>
        change Columns ((state.after pre).live.dealloc _ _ _) after
        simp only [AllocEvent.Wrong, not_exists, not_and, not_not, live] at right
        rw [live]
        exact land _ columns right
  · rw [(only pre _ rest same rfl).1]
    exact (lands (.alloc which n first) (by rw [same]; simp) _ columns).1

theorem alloc_history_expected : AllocHistoryExpected Group waves := by
  intro run place events history start k
  induction k with
  | zero => exact fun _ => ⟨start, fun before which n first rest same => by simp at same⟩
  | succ k ih =>
    intro past fine
    have split : past = (List.range k).flatMap events ++ events k := by simp only [past, List.range_succ, List.flatMap_append, List.flatMap_singleton]
    obtain ⟨columns, lowest⟩ := ih fun ⟨before, event, rest, same, wrong⟩ => fine ⟨before, event, rest ++ events k, by rw [split, same]; simp, wrong⟩
    have step := history_step (history.one k) (history.lands k) (history.quiet k) (fun pre event rest same wrong =>
      fine ⟨(List.range k).flatMap events ++ pre, event, rest, by rw [split, same]; simp, by rw [AllocState.after_append]; exact wrong⟩) columns
    refine ⟨by rw [split, AllocState.after_append]; exact step.1, fun before which n first rest same => ?_⟩
    rw [split] at same
    rcases List.append_eq_append_iff.mp same with ⟨more, here, there⟩ | ⟨more, here, there⟩
    · rw [here, AllocState.after_append]
      exact step.2 more which n first rest there
    · cases more with
      | nil =>
        have := step.2 [] which n first rest (by simpa using there.symm)
        rw [List.append_nil] at here
        rw [← here]
        exact this
      | cons event more =>
        rw [List.cons_append, List.cons.injEq] at there
        exact lowest before which n first more (by rw [here, there.1])

theorem late_request_expected : LateRequestExpected Group waves := by
  intro program place clusters handed m claims few earlier later number number' order here there none
  have all := (claims_expected program place clusters handed m claims few).1
  have bound := (List.getElem?_eq_some_iff.mp here).1
  have bound' := (List.getElem?_eq_some_iff.mp there).1
  rw [all, List.getElem?_range bound] at here
  rw [all, List.getElem?_range bound'] at there
  cases here
  cases there
  have answer : ∀ number, clusters ≤ number → decodeAnswer (answerWord clusters number) = Option.none := fun number none => by
    simp [decodeAnswer, answerWord, Nat.not_lt.mpr none]
  exact ⟨answer _ none, answer _ (by omega)⟩

/-- The counter and the numbers, also after the counter has wrapped. -/
theorem claims_counter {program : Program} {place : Nat} {handed : List Nat} {m : Machine Group waves} (claims : Claims program place handed m) :
    counter m place = handed.length % 2 ^ 32 ∧ (0 < handed.length → handed[0]? = some 0) := by
  induction claims with
  | start zero => exact ⟨zero, fun never => absurd never (Nat.lt_irrefl 0)⟩
  | other _ _ same ih => exact ⟨same.trans ih.1, ih.2⟩
  | @claim handed m m' _ _ next ih =>
    refine ⟨by rw [next, ih.1, List.length_append, List.length_singleton, Nat.mod_add_mod], fun _ => ?_⟩
    cases handed with
    | nil => rw [ih.1]; rfl
    | cons first rest => simpa using ih.2 (by simp)

theorem claims_wrap_expected : ClaimsWrapExpected Group waves := by
  intro program place handed m m' claims full step next
  have here := claims_counter claims
  rw [full] at here
  have zero : counter m place = 0 := here.1
  have all := Claims.claim claims step next
  rw [zero] at all
  exact ⟨all, here.2 (by decide)⟩

end AMDGPU.Lowering.Rows
