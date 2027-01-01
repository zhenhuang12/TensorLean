import AMDGPU.Reconstruct.Streams

/-! The three pipelines of `StreamsSpec`, and the need for its condition on rings that are filled ahead. -/

namespace AMDGPU.Pipeline

namespace Streams

theorem count_all (n : Nat) : Nat.count (fun _ => (true : Bool) = true) n = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.count_succ, ih]; simp

/-- A condition that holds in one turn of each tile. -/
theorem count_tiles {p : Nat → Bool} {N m : Nat} (inside : m < N) (h : ∀ k r, r < N → (p (k * N + r) = true ↔ r = m)) (T : Nat) :
    Nat.count (p ·) (T * N) = T := by
  induction T with
  | zero => simp
  | succ T ih =>
    have one : ∀ n ≤ N, Nat.count (fun r => p (T * N + r) = true) n = if m < n then 1 else 0 := by
      intro n le
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Nat.count_succ, ih (by omega)]
        simp only [h T n (by omega)]
        split_ifs <;> omega
    rw [Nat.succ_mul, Nat.count_add, ih, one N le_rfl, ite_eq_left inside]

theorem count_not (p : Nat → Bool) (n : Nat) : Nat.count (fun k => (!p k) = true) n + Nat.count (p ·) n = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.count_succ, Nat.count_succ]
    cases value : p n <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true, ite_false] <;> omega

/-! ### Nested loops -/

theorem inner_succ (K : Nat → Nat) (i : Nat) : inner K (i + 1) = inner K i + K i := Finset.sum_range_succ _ _

theorem inner_mono (K : Nat → Nat) {i j : Nat} (le : i ≤ j) : inner K i ≤ inner K j := by
  induction le with
  | refl => exact le_rfl
  | step _ ih => rw [Nat.succ_eq_add_one, inner_succ]; omega

/-- The turn of a query is none of a block. -/
theorem no_query {K : Nat → Nat} {q k : Nat} (inside : k < K q) (i : Nat) : q + inner K q + 1 + k ≠ i + inner K i := by
  rcases Nat.lt_or_ge q i with less | le
  · have := inner_mono K (show q + 1 ≤ i from less)
    rw [inner_succ] at this; omega
  · have := inner_mono K le; omega

theorem count_queries (N : Nat) (K : Nat → Nat) : ∀ q ≤ N,
    Nat.count (fun s => decide (∃ i < N, s = i + inner K i) = true) (q + inner K q) = q
  | 0, _ => by simp [inner]
  | q + 1, le => by
    have none : ∀ n ≤ K q, Nat.count (fun k => decide (∃ i < N, q + inner K q + 1 + k = i + inner K i) = true) n = 0 := by
      intro n le
      rw [Nat.count_iff_forall_not]
      intro k less
      simp only [decide_eq_true_eq]
      rintro ⟨i, -, same⟩
      exact no_query (by omega) i same
    rw [inner_succ, show q + 1 + (inner K q + K q) = q + inner K q + 1 + K q by omega, Nat.count_add, Nat.count_succ,
      count_queries N K q (by omega), none _ le_rfl, ite_eq_left (by simpa using ⟨q, by omega, rfl⟩)]

end Streams

open Streams

theorem hopper_valid {P C T N : Nat} (hP : 0 < P) (hC : 0 < C) : (hopper P C T N).Valid where
  slots r := by simp only [hopper]; split <;> decide
  ahead r _ h := by
    simp only [hopper, decide_eq_true_eq] at h ⊢
    rw [ite_eq_left (by omega)]
  producer r h := by
    change r < 6 at h
    by_cases first : r = 3 ∨ r = 5
    · exact ⟨.inr (0, ⟨0, hC⟩), by simpa only [hopper, decide_eq_true_eq, and_true] using first⟩
    · exact ⟨.inl ⟨0, hP⟩, by simp only [hopper, decide_eq_true_eq]; omega⟩
  consumer r h := by
    change r < 6 at h
    by_cases first : r = 2
    · exact ⟨.inl ⟨0, hP⟩, by simpa only [hopper, decide_eq_true_eq] using first⟩
    · exact ⟨.inr (1, ⟨0, hC⟩), by simp only [hopper, decide_eq_true_eq, and_true]; omega⟩
  member b h := by
    change b < 2 at h
    by_cases first : b = 0
    · exact ⟨.inl ⟨0, hP⟩, by simpa only [hopper, decide_eq_true_eq] using first⟩
    · exact ⟨.inr (0, ⟨0, hC⟩), by simp only [hopper, decide_eq_true_eq]; omega⟩

theorem hopper_items {P C T N : Nat} (hN : 0 < N) :
    (List.range 6).map (hopper P C T N).total = [T, T * N, T * N, T * (N - 1), T * N, T] := by
  have rest (k r : Nat) (less : r < N) : (k * N + r) % N = r := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt less]
  have last (k r : Nat) (less : r < N) : (k * N + r + 1) % N = 0 ↔ r = N - 1 := by
    rw [Nat.add_assoc, Nat.mul_comm, Nat.mul_add_mod]
    rcases Nat.lt_or_ge (r + 1) N with more | end_
    · rw [Nat.mod_eq_of_lt more]; omega
    · rw [show r + 1 = N by omega, Nat.mod_self]; omega
  have first : (hopper P C T N).total 0 = T := by
    show Nat.count (fun b => decide (b % N = 0) = true) (T * N) = T
    exact count_tiles (p := fun b => decide (b % N = 0)) hN (fun k r less => by simp [rest k r less]) T
  have final : Nat.count (fun b => decide ((b + 1) % N = 0) = true) (T * N) = T :=
    count_tiles (p := fun b => decide ((b + 1) % N = 0)) (m := N - 1) (by omega) (fun k r less => by simp [last k r less]) T
  have turns : (hopper P C T N).total 3 = T * (N - 1) := by
    have := count_not (fun b => decide ((b + 1) % N = 0)) (T * N)
    rw [final] at this
    have same : (hopper P C T N).total 3 = Nat.count (fun b => (!decide ((b + 1) % N = 0)) = true) (T * N) := by
      show Nat.count (fun b => decide ((b + 1) % N ≠ 0) = true) (T * N) = _
      simp only [ne_eq, decide_not]
    rw [same, Nat.mul_sub, Nat.mul_one]; omega
  show [(hopper P C T N).total 0, (hopper P C T N).total 1, (hopper P C T N).total 2, (hopper P C T N).total 3,
    (hopper P C T N).total 4, (hopper P C T N).total 5] = _
  rw [first, turns, show (hopper P C T N).total 1 = T * N from count_all _, show (hopper P C T N).total 2 = T * N from count_all _,
    show (hopper P C T N).total 4 = T * N from count_all _, show (hopper P C T N).total 5 = T from final]

theorem queries_valid {G C T : Nat} {change : Nat → Bool} (hG : 0 < G) (hC : 0 < C) : (queries G C T change).Valid where
  slots _ := (by decide : 0 < 3)
  ahead _ _ _ := (by decide : 2 ≤ 3)
  producer r h := by
    change r < G + 1 at h
    by_cases first : r = 0
    · exact ⟨.inl ⟨0, hG⟩, by simp [queries, first]⟩
    · exact ⟨.inl ⟨r - 1, by omega⟩, by simp only [queries, decide_eq_true_eq]; omega⟩
  consumer r h := by
    change r < G + 1 at h
    by_cases first : r = 0
    · exact ⟨.inr (⟨0, hG⟩, ⟨0, hC⟩), by simp [queries, first]⟩
    · exact ⟨.inr (⟨r - 1, by omega⟩, ⟨0, hC⟩), by simp only [queries, decide_eq_true_eq]; omega⟩
  member b h := absurd h (Nat.not_lt_zero b)

theorem nested_valid {C N : Nat} {K : Nat → Nat} (hC : 0 < C) : (nested C N K).Valid where
  slots _ := (by decide : 0 < 3)
  ahead _ _ _ := (by decide : 2 ≤ 3)
  producer _ _ := ⟨none, rfl⟩
  consumer _ _ := ⟨some ⟨0, hC⟩, rfl⟩
  member b h := absurd h (Nat.not_lt_zero b)

theorem nested_items (C N : Nat) (K : Nat → Nat) : (nested C N K).total 0 = N ∧ (nested C N K).total 1 = inner K N := by
  have first := count_queries N K N le_rfl
  have both := count_not (fun s => decide (∃ i < N, s = i + inner K i)) (N + inner K N)
  rw [first] at both
  refine ⟨first, ?_⟩
  have same : (nested C N K).total 1 = Nat.count (fun s => (!decide (∃ i < N, s = i + inner K i)) = true) (N + inner K N) := by
    show Nat.count (fun s => decide (¬∃ i < N, s = i + inner K i) = true) _ = _
    simp only [decide_not]
    rfl
  rw [same]; omega

theorem kernels_expected : KernelsExpected :=
  ⟨fun _ _ _ _ hP hC => ⟨hopper_valid hP hC, hopper_items⟩,
    fun _ _ _ _ hG hC => ⟨queries_valid hG hC, rfl, fun _ => count_all _⟩,
    fun _ _ _ hC => ⟨nested_valid hC, nested_items _ _ _⟩⟩

theorem nest_expected : NestExpected := by
  intro C N K i
  generalize (nested C N K).body i = body
  show (List.range (N + inner K N)).flatMap body = _
  induction N with
  | zero => simp [inner]
  | succ N ih =>
    rw [inner_succ, show N + 1 + (inner K N + K N) = N + inner K N + (1 + K N) by omega, List.range_add, List.flatMap_append, ih,
      List.range_succ, List.flatMap_append, List.flatMap_singleton, List.range_add, List.map_append, List.flatMap_append]
    simp [List.flatMap_map, Nat.add_assoc]

theorem narrow_expected : NarrowExpected := by
  have need : narrow.program.model = ⟨fun i => (narrow.program.jobs i).map narrow.program.act, fun _ _ => 1⟩ := by
    unfold Rings.model
    congr 1
    funext o _
    classical
    refine Nat.max_eq_left (Finset.card_le_one.mpr fun a ha b hb => ?_)
    have ha := (Finset.mem_filter.mp ha).2
    have hb := (Finset.mem_filter.mp hb).2
    unfold Rings.side at ha hb
    split_ifs at ha hb
    · simp only [Streams.program, narrow, decide_eq_true_eq] at ha hb; rw [ha, hb]
    · simp only [Streams.program, narrow, decide_eq_true_eq] at ha hb; rw [ha, hb]
    · simp [Streams.program, narrow] at ha
  have stuck : ∃ s, narrow.program.model.Reachable s ∧ ¬narrow.program.model.Finished s ∧ ∀ i, ¬narrow.program.model.Enabled i s := by
    rw [need]
    exact ⟨_, .step 1 (.step 0 .start ⟨by decide, rfl⟩) ⟨by decide, rfl⟩, by decide, by decide⟩
  refine ⟨stuck, fun P sched => ?_⟩
  obtain ⟨s, reach, unfinished, no⟩ := stuck
  obtain ⟨i, enabled⟩ := (finishes_expected _ _ P sched).1 s reach unfinished
  exact no i enabled

end AMDGPU.Pipeline
