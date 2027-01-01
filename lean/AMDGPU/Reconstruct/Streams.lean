import AMDGPU.Reconstruct.Rings
import AMDGPU.Reconstruct.StreamsSpec

/-! Proofs of the statements in `StreamsSpec`. -/

namespace AMDGPU.Pipeline

/-! ### Lists in order of time -/

/-- The jobs are in order of time, from `lo` on and before `hi`. -/
def Within (t : Job → Nat) (lo hi : Nat) (l : List Job) : Prop :=
  l.Pairwise (fun a b => t a < t b) ∧ ∀ a ∈ l, lo ≤ t a ∧ t a < hi

namespace Within

variable {t : Job → Nat} {lo mid hi : Nat} {l l' : List Job}

theorem nil : Within t lo hi [] := ⟨.nil, fun _ h => nomatch h⟩

theorem single {a : Job} (low : lo ≤ t a) (high : t a < hi) : Within t lo hi [a] :=
  ⟨List.pairwise_singleton _ _, fun b h => by rw [List.mem_singleton.mp h]; exact ⟨low, high⟩⟩

theorem append (first : Within t lo mid l) (second : Within t mid hi l') (low : lo ≤ mid) (high : mid ≤ hi) :
    Within t lo hi (l ++ l') := by
  refine ⟨List.pairwise_append.mpr ⟨first.1, second.1, fun a h b h' => ?_⟩, fun a h => ?_⟩
  · exact (first.2 a h).2.trans_le (second.2 b h').1
  · rcases List.mem_append.mp h with h | h
    · exact ⟨(first.2 a h).1, (first.2 a h).2.trans_le high⟩
    · exact ⟨low.trans (second.2 a h).1, (second.2 a h).2⟩

theorem mono {lo' hi' : Nat} (h : Within t lo hi l) (low : lo' ≤ lo) (high : hi ≤ hi') : Within t lo' hi' l :=
  ⟨h.1, fun a mem => ⟨low.trans (h.2 a mem).1, (h.2 a mem).2.trans_le high⟩⟩

theorem ite {c : Prop} [Decidable c] (h : c → Within t lo hi l) : Within t lo hi (if c then l else []) := by
  split
  · exact h ‹_›
  · exact nil

theorem flatMap {f : Nat → List Job} (bound : Nat → Nat) : ∀ n, (∀ r < n, bound r ≤ bound (r + 1)) →
    (∀ r < n, Within t (bound r) (bound (r + 1)) (f r)) → Within t (bound 0) (bound n) ((List.range n).flatMap f)
  | 0, _, _ => nil
  | n + 1, mono, h => by
    have low : ∀ k ≤ n, bound 0 ≤ bound k := fun k => by
      induction k with
      | zero => exact fun _ => le_rfl
      | succ k ih => exact fun less => (ih (by omega)).trans (mono k (by omega))
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    exact (flatMap bound n (fun r less => mono r (by omega)) fun r less => h r (by omega)).append (h n (by omega))
      (low n le_rfl) (mono n (by omega))

end Within

/-- Each `pass` comes right after its `meet`. -/
def Paired (l : List Job) : Prop := ∀ k b n, l[k]? = some (.pass b n) → ∃ before, k = before + 1 ∧ l[before]? = some (.meet b n)

namespace Paired

theorem none {l : List Job} (h : ∀ b n, .pass b n ∉ l) : Paired l :=
  fun _ b n here => absurd (List.mem_of_getElem? here) (h b n)

theorem append {l l' : List Job} (first : Paired l) (second : Paired l') : Paired (l ++ l') := by
  intro k b n here
  by_cases less : k < l.length
  · rw [List.getElem?_append_left less] at here
    obtain ⟨before, rfl, meet⟩ := first k b n here
    exact ⟨before, rfl, by rwa [List.getElem?_append_left (by omega)]⟩
  · rw [List.getElem?_append_right (by omega)] at here
    obtain ⟨before, same, meet⟩ := second _ b n here
    exact ⟨l.length + before, by omega, by rwa [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]⟩

theorem flatMap {f : Nat → List Job} (h : ∀ r, Paired (f r)) : ∀ l : List Nat, Paired (l.flatMap f)
  | [] => fun _ _ _ here => nomatch here
  | r :: l => by rw [List.flatMap_cons]; exact (h r).append (flatMap h l)

theorem two (b n : Nat) : Paired [.meet b n, .pass b n] := by
  intro k b' n' here
  match k with
  | 0 => cases here
  | 1 => cases here; exact ⟨0, rfl, rfl⟩
  | k + 2 => cases here

end Paired

namespace Streams

variable {ι : Type} {S : Streams ι}

/-! ### The turn of each item -/

/-- The turn that uses item `n`. -/
noncomputable def turn (on : Nat → Bool) (n : Nat) : Nat := Nat.nth (on ·) n

theorem turn_spec {on : Nat → Bool} {n steps : Nat} (h : n < Nat.count (on ·) steps) :
    on (turn on n) = true ∧ turn on n < steps ∧ Nat.count (on ·) (turn on n) = n := by
  have card : ∀ hf : (Set.ofPred fun k => on k = true).Finite, n < hf.toFinset.card := fun hf => h.trans_le (Nat.count_le_card hf _)
  exact ⟨Nat.nth_mem _ card, Nat.nth_lt_of_lt_count h, Nat.count_nth card⟩

theorem turn_count {on : Nat → Bool} {s : Nat} (h : on s = true) : turn on (Nat.count (on ·) s) = s := Nat.nth_count h

theorem turn_lt {on : Nat → Bool} {n m steps : Nat} (less : n < m) (h : m < Nat.count (on ·) steps) : turn on n < turn on m :=
  Nat.nth_lt_nth' less fun hf => h.trans_le (Nat.count_le_card hf _)

theorem count_lt {on : Nat → Bool} {s steps : Nat} (h : on s = true) (less : s < steps) :
    Nat.count (on ·) s < Nat.count (on ·) steps := Nat.count_strict_mono h less

/-! ### The time of each job -/

variable (S)

/-- Longer than all that a wave does in a turn. -/
def width : Nat := 7 * S.rings + 2 * S.barriers + 1

/-- The time in turn `s`. The time before the loop is that of turn 0, and turn `s` comes after `s` others. -/
def at_ (s offset : Nat) : Nat := S.width * (s + 1) + offset

noncomputable def time : Job → Nat
  | .reserve r n => if S.ahead r then S.at_ (turn (S.on r) (n - 1)) (S.rings + 2 * r) else S.at_ (turn (S.on r) n) (3 * S.rings + 3 * r)
  | .fill r n => if S.ahead r then if n = 0 then r else S.at_ (turn (S.on r) (n - 1)) (S.rings + 2 * r + 1)
    else S.at_ (turn (S.on r) n) (3 * S.rings + 3 * r + 1)
  | .take r n => S.at_ (turn (S.on r) n) (3 * S.rings + 3 * r + 2)
  | .free r n => if S.hold r then if n + 1 < S.total r then S.at_ (turn (S.on r) (n + 1)) r else S.at_ S.steps r
    else S.at_ (turn (S.on r) n) (6 * S.rings + 2 * S.barriers + r)
  | .meet b n => S.at_ (turn (S.meets b) n) (6 * S.rings + 2 * b)
  | .pass b n => S.at_ (turn (S.meets b) n) (6 * S.rings + 2 * b + 1)

variable {S}

theorem at_lt {s s' a b : Nat} (less : s < s') (inside : a < S.width) : S.at_ s a < S.at_ s' b := by
  unfold at_
  have : S.width * (s + 1) + S.width ≤ S.width * (s' + 1) := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
  omega

theorem at_same {s a b : Nat} (less : a < b) : S.at_ s a < S.at_ s b := Nat.add_lt_add_left less _

theorem at_first {s a b : Nat} (inside : a < S.width) : a < S.at_ s b := by
  unfold at_
  have : S.width ≤ S.width * (s + 1) := Nat.le_mul_of_pos_right _ (by omega)
  omega

theorem at_next (s : Nat) : S.at_ s S.width = S.at_ (s + 1) 0 := by unfold at_; ring

theorem item_lt {r s : Nat} (on : S.on r s = true) (less : s < S.steps) : S.item r s < S.total r := count_lt on less

/-! ### The jobs of a wave -/

theorem room_mem {r n : Nat} {a : Job} : a ∈ S.room r n ↔ S.slots r ≤ n ∧ a = .reserve r n := by
  unfold room; split <;> simp [*]

theorem jobs_mem {i : ι} {a : Job} : a ∈ S.program.jobs i ↔
    (∃ r < S.rings, a ∈ S.before i r) ∨
    (∃ s < S.steps, (∃ r < S.rings, a ∈ S.release i s r ∨ a ∈ S.prefetch i s r ∨ a ∈ S.load i s r ∨ a ∈ S.use i s r ∨ a ∈ S.finish i s r) ∨
      ∃ b < S.barriers, a ∈ S.meet i s b) ∨ ∃ r < S.rings, a ∈ S.after i r := by
  simp only [program, body, List.mem_append, List.mem_flatMap, List.mem_range, or_assoc]
  constructor
  · rintro (h | ⟨s, less, h⟩ | h)
    · exact .inl h
    · refine .inr (.inl ⟨s, less, ?_⟩)
      rcases h with ⟨r, k, h⟩ | ⟨r, k, h⟩ | ⟨r, k, h | h⟩ | ⟨b, k, h⟩ | ⟨r, k, h⟩
      · exact .inl ⟨r, k, .inl h⟩
      · exact .inl ⟨r, k, .inr (.inl h)⟩
      · exact .inl ⟨r, k, .inr (.inr (.inl h))⟩
      · exact .inl ⟨r, k, .inr (.inr (.inr (.inl h)))⟩
      · exact .inr ⟨b, k, h⟩
      · exact .inl ⟨r, k, .inr (.inr (.inr (.inr h)))⟩
    · exact .inr (.inr h)
  · rintro (h | ⟨s, less, h⟩ | h)
    · exact .inl h
    · refine .inr (.inl ⟨s, less, ?_⟩)
      rcases h with ⟨r, k, h | h | h | h | h⟩ | ⟨b, k, h⟩
      · exact .inl ⟨r, k, h⟩
      · exact .inr (.inl ⟨r, k, h⟩)
      · exact .inr (.inr (.inl ⟨r, k, .inl h⟩))
      · exact .inr (.inr (.inl ⟨r, k, .inr h⟩))
      · exact .inr (.inr (.inr (.inr ⟨r, k, h⟩)))
      · exact .inr (.inr (.inr (.inl ⟨b, k, h⟩)))
    · exact .inr (.inr h)

/-- Membership in the parts, for each kind of job. -/
theorem before_mem {i : ι} {r : Nat} {a : Job} :
    a ∈ S.before i r ↔ (S.producer i r ∧ S.ahead r ∧ 0 < S.total r) ∧ a = .fill r 0 := by
  unfold before; split <;> simp [*]

theorem after_mem {i : ι} {r : Nat} {a : Job} :
    a ∈ S.after i r ↔ (S.consumer i r ∧ S.hold r ∧ 0 < S.total r) ∧ a = .free r (S.total r - 1) := by
  unfold after; split <;> simp [*]

theorem part_mem {i : ι} {s r : Nat} {a : Job} :
    (a ∈ S.release i s r ↔ (S.consumer i r ∧ S.hold r ∧ S.on r s ∧ 0 < S.item r s) ∧ a = .free r (S.item r s - 1)) ∧
    (a ∈ S.prefetch i s r ↔ (S.producer i r ∧ S.ahead r ∧ S.on r s ∧ S.item r s + 1 < S.total r) ∧
      (S.slots r ≤ S.item r s + 1 ∧ a = .reserve r (S.item r s + 1) ∨ a = .fill r (S.item r s + 1))) ∧
    (a ∈ S.load i s r ↔ (S.producer i r ∧ S.ahead r = false ∧ S.on r s) ∧
      (S.slots r ≤ S.item r s ∧ a = .reserve r (S.item r s) ∨ a = .fill r (S.item r s))) ∧
    (a ∈ S.use i s r ↔ (S.consumer i r ∧ S.on r s) ∧ a = .take r (S.item r s)) ∧
    (a ∈ S.finish i s r ↔ (S.consumer i r ∧ S.hold r = false ∧ S.on r s) ∧ a = .free r (S.item r s)) ∧
    (a ∈ S.meet i s r ↔ (S.member i r ∧ S.meets r s) ∧ (a = .meet r (S.round r s) ∨ a = .pass r (S.round r s))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold release; split <;> simp [*]
  · unfold prefetch; split <;> simp [*, room_mem]
  · unfold load; split <;> simp [*, room_mem]
  · unfold use; split <;> simp [*]
  · unfold finish; split <;> simp [*]
  · unfold meet; split <;> simp [*]

theorem items_iff {r n : Nat} : n < S.program.items r ↔ r < S.rings ∧ n < S.total r := by
  simp only [program]; split <;> simp [*]

theorem rounds_iff {b n : Nat} : n < S.program.rounds b ↔ b < S.barriers ∧ n < S.round b S.steps := by
  simp only [program]; split <;> simp [*]

/-- The turn of an item. -/
theorem use_turn {r n : Nat} (h : n < S.total r) : ∃ s < S.steps, S.on r s = true ∧ S.item r s = n ∧ turn (S.on r) n = s := by
  obtain ⟨on, less, count⟩ := turn_spec h
  exact ⟨_, less, on, count, rfl⟩

theorem fill_mem {i : ι} {r n : Nat} : .fill r n ∈ S.program.jobs i ↔ S.program.producer i r ∧ n < S.program.items r := by
  rw [jobs_mem, items_iff]
  simp only [before_mem, after_mem, part_mem, program, reduceCtorEq, and_false, false_or, or_false, Job.fill.injEq]
  constructor
  · rintro (⟨r', k, ⟨p, -, some_⟩, rfl, rfl⟩ | ⟨s, less, (⟨r', k, h⟩ | ⟨_, _, _, h⟩)⟩ | ⟨_, _, h⟩)
    · exact ⟨p, k, some_⟩
    · rcases h with ⟨⟨p, -, on, more⟩, rfl, rfl⟩ | ⟨⟨p, -, on⟩, rfl, rfl⟩
      · exact ⟨p, k, more⟩
      · exact ⟨p, k, item_lt on less⟩
  · rintro ⟨p, k, inside⟩
    cases ahead : S.ahead r with
    | true =>
      cases n with
      | zero => exact .inl ⟨r, k, ⟨p, ahead, inside⟩, rfl, rfl⟩
      | succ n =>
        obtain ⟨s, less, on, rfl, -⟩ := use_turn (S := S) (r := r) (n := n) (by omega)
        exact .inr (.inl ⟨s, less, .inl ⟨r, k, .inl ⟨⟨p, ahead, on, inside⟩, rfl, rfl⟩⟩⟩)
    | false =>
      obtain ⟨s, less, on, rfl, -⟩ := use_turn inside
      exact .inr (.inl ⟨s, less, .inl ⟨r, k, .inr ⟨⟨p, ahead, on⟩, rfl, rfl⟩⟩⟩)

theorem reserve_mem (V : S.Valid) {i : ι} {r n : Nat} :
    .reserve r n ∈ S.program.jobs i ↔ S.program.producer i r ∧ S.program.slots r ≤ n ∧ n < S.program.items r := by
  rw [jobs_mem, items_iff]
  simp only [before_mem, after_mem, part_mem, program, reduceCtorEq, and_false, false_or, or_false, Job.reserve.injEq, exists_false]
  constructor
  · rintro ⟨s, less, r', k, h⟩
    rcases h with ⟨⟨p, -, on, more⟩, low, rfl, rfl⟩ | ⟨⟨p, -, on⟩, low, rfl, rfl⟩
    · exact ⟨p, low, k, more⟩
    · exact ⟨p, low, k, item_lt on less⟩
  · rintro ⟨p, low, k, inside⟩
    have positive := V.slots r
    cases ahead : S.ahead r with
    | true =>
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      obtain ⟨s, less, on, rfl, -⟩ := use_turn (S := S) (r := r) (n := n) (by omega)
      exact ⟨s, less, r, k, .inl ⟨⟨p, ahead, on, inside⟩, low, rfl, rfl⟩⟩
    | false =>
      obtain ⟨s, less, on, rfl, -⟩ := use_turn inside
      exact ⟨s, less, r, k, .inr ⟨⟨p, ahead, on⟩, low, rfl, rfl⟩⟩

theorem take_mem {i : ι} {r n : Nat} : .take r n ∈ S.program.jobs i ↔ S.program.consumer i r ∧ n < S.program.items r := by
  rw [jobs_mem, items_iff]
  simp only [before_mem, after_mem, part_mem, program, reduceCtorEq, and_false, false_or, or_false, Job.take.injEq, exists_false]
  constructor
  · rintro ⟨s, less, r', k, ⟨c, on⟩, rfl, rfl⟩
    exact ⟨c, k, item_lt on less⟩
  · rintro ⟨c, k, inside⟩
    obtain ⟨s, less, on, rfl, -⟩ := use_turn inside
    exact ⟨s, less, r, k, ⟨c, on⟩, rfl, rfl⟩

theorem free_mem {i : ι} {r n : Nat} : .free r n ∈ S.program.jobs i ↔ S.program.consumer i r ∧ n < S.program.items r := by
  rw [jobs_mem, items_iff]
  simp only [before_mem, after_mem, part_mem, program, reduceCtorEq, and_false, false_or, or_false, Job.free.injEq, exists_false]
  constructor
  · rintro (⟨s, less, r', k, ⟨⟨c, -, on, some_⟩, rfl, rfl⟩ | ⟨⟨c, -, on⟩, rfl, rfl⟩⟩ | ⟨r', k, ⟨c, -, some_⟩, rfl, rfl⟩)
    · have := item_lt on less
      exact ⟨c, k, by omega⟩
    · exact ⟨c, k, item_lt on less⟩
    · exact ⟨c, k, by omega⟩
  · rintro ⟨c, k, inside⟩
    cases hold : S.hold r with
    | true =>
      by_cases last : n + 1 < S.total r
      · obtain ⟨s, less, on, count, -⟩ := use_turn last
        exact .inl ⟨s, less, r, k, .inl ⟨⟨c, hold, on, by omega⟩, rfl, by omega⟩⟩
      · exact .inr ⟨r, k, ⟨c, hold, by omega⟩, rfl, by omega⟩
    | false =>
      obtain ⟨s, less, on, rfl, -⟩ := use_turn inside
      exact .inl ⟨s, less, r, k, .inr ⟨⟨c, hold, on⟩, rfl, rfl⟩⟩

theorem meet_mem {i : ι} {b n : Nat} :
    (.meet b n ∈ S.program.jobs i ↔ S.program.member i b ∧ n < S.program.rounds b) ∧
      (.pass b n ∈ S.program.jobs i ↔ S.program.member i b ∧ n < S.program.rounds b) := by
  rw [jobs_mem, jobs_mem, rounds_iff]
  simp only [before_mem, after_mem, part_mem, program, reduceCtorEq, and_false, false_or, or_false, Job.meet.injEq, Job.pass.injEq, exists_false]
  constructor <;> constructor
  all_goals
    first
    | rintro ⟨s, less, b', k, ⟨m, on⟩, rfl, rfl⟩
      exact ⟨m, k, count_lt on less⟩
    | rintro ⟨m, k, inside⟩
      obtain ⟨on, less, count⟩ := turn_spec inside
      exact ⟨_, less, b, k, ⟨m, on⟩, rfl, count.symm⟩

/-! ### The order of the jobs -/

theorem width_eq : S.width = 7 * S.rings + 2 * S.barriers + 1 := rfl

theorem time_free {r n : Nat} (ring : r < S.rings) (inside : n < S.total r) :
    S.time (.take r n) < S.time (.free r n) := by
  have := S.width_eq
  simp only [time]
  split_ifs with hold more
  · exact at_lt (turn_lt (Nat.lt_succ_self n) more) (by omega)
  · exact at_lt (turn_spec inside).2.1 (by omega)
  · exact at_same (by omega)

theorem time_fill {r n : Nat} (ring : r < S.rings) (inside : n < S.total r) : S.time (.fill r n) < S.time (.take r n) := by
  have := S.width_eq
  simp only [time]
  split_ifs with ahead zero
  · exact at_first (by omega)
  · exact at_lt (turn_lt (by omega) inside) (by omega)
  · exact at_same (by omega)

theorem time_again {r n : Nat} (V : S.Valid) (ring : r < S.rings) (inside : n + S.slots r < S.total r) :
    S.time (.free r n) < S.time (.reserve r (n + S.slots r)) := by
  have := S.width_eq
  have positive := V.slots r
  simp only [time]
  split_ifs with hold more ahead ahead ahead
  · have := V.ahead r ring ahead
    rcases Nat.lt_or_ge (n + 1) (n + S.slots r - 1) with less | same
    · exact at_lt (turn_lt less (show n + S.slots r - 1 < S.total r by omega)) (by omega)
    · rw [show n + S.slots r - 1 = n + 1 by omega]; exact at_same (by omega)
  · rcases Nat.lt_or_ge (n + 1) (n + S.slots r) with less | same
    · exact at_lt (turn_lt less inside) (by omega)
    · rw [show n + S.slots r = n + 1 by omega]; exact at_same (by omega)
  · omega
  · omega
  · have := V.ahead r ring ahead
    exact at_lt (turn_lt (by omega) (show n + S.slots r - 1 < S.total r by omega)) (by omega)
  · exact at_lt (turn_lt (by omega) inside) (by omega)

theorem time_reserve {r n : Nat} (V : S.Valid) (low : S.slots r ≤ n) : S.time (.reserve r n) < S.time (.fill r n) := by
  have := V.slots r
  simp only [time]
  split_ifs with ahead zero
  · omega
  · exact at_same (by omega)
  · exact at_same (by omega)

theorem item_turn {r s : Nat} (on : S.on r s = true) : turn (S.on r) (S.item r s) = s := turn_count on

theorem body_within (i : ι) {s : Nat} (less : s < S.steps) :
    Within S.time (S.at_ s 0) (S.at_ (s + 1) 0) (S.body i s) := by
  rw [← at_next]
  have wide := S.width_eq
  have le {a b : Nat} (h : a ≤ b) : S.at_ s a ≤ S.at_ s b := Nat.add_le_add_left h _
  have release : Within S.time (S.at_ s 0) (S.at_ s S.rings) ((List.range S.rings).flatMap (S.release i s)) := by
    refine .flatMap (fun r => S.at_ s r) _ (fun r _ => le (by omega)) fun r ring => .ite fun h => ?_
    obtain ⟨-, hold, on, some_⟩ := h
    have inside := item_lt on less
    have : S.time (.free r (S.item r s - 1)) = S.at_ s r := by
      simp only [time, hold, ite_true, show S.item r s - 1 + 1 = S.item r s by omega, inside, item_turn on]
    exact .single this.ge (this.trans_lt (at_same (by omega)))
  have prefetch : Within S.time (S.at_ s S.rings) (S.at_ s (3 * S.rings)) ((List.range S.rings).flatMap (S.prefetch i s)) := by
    refine (Within.flatMap (fun r => S.at_ s (S.rings + 2 * r)) _ (fun r _ => le (by omega)) fun r ring => .ite fun h => ?_).mono
      le_rfl (le (by omega))
    obtain ⟨-, ahead, on, more⟩ := h
    have first : S.time (.reserve r (S.item r s + 1)) = S.at_ s (S.rings + 2 * r) := by
      simp only [time, ahead, ite_true, Nat.add_sub_cancel, item_turn on]
    have second : S.time (.fill r (S.item r s + 1)) = S.at_ s (S.rings + 2 * r + 1) := by
      simp only [time, ahead, ite_true, Nat.add_sub_cancel, item_turn on, Nat.succ_ne_zero, ite_false]
    exact (Within.ite fun _ => .single first.ge (first.trans_lt (at_same (by omega)))).append
      (.single second.ge (second.trans_lt (at_same (by omega)))) (le (by omega)) (le (by omega))
  have loads : Within S.time (S.at_ s (3 * S.rings)) (S.at_ s (6 * S.rings))
      ((List.range S.rings).flatMap fun r => S.load i s r ++ S.use i s r) := by
    refine (Within.flatMap (fun r => S.at_ s (3 * S.rings + 3 * r)) _ (fun r _ => le (by omega)) fun r ring => ?_).mono
      le_rfl (le (by omega))
    refine Within.append (mid := S.at_ s (3 * S.rings + 3 * r + 2)) (.ite fun h => ?_) (.ite fun h => ?_) (le (by omega)) (le (by omega))
    · obtain ⟨-, ahead, on⟩ := h
      have first : S.time (.reserve r (S.item r s)) = S.at_ s (3 * S.rings + 3 * r) := by
        simp only [time, ahead, Bool.false_eq_true, ite_false, item_turn on]
      have second : S.time (.fill r (S.item r s)) = S.at_ s (3 * S.rings + 3 * r + 1) := by
        simp only [time, ahead, Bool.false_eq_true, ite_false, item_turn on]
      exact (Within.ite fun _ => .single first.ge (first.trans_lt (at_same (by omega)))).append
        (.single second.ge (second.trans_lt (at_same (by omega)))) (le (by omega)) (le (by omega))
    · have : S.time (.take r (S.item r s)) = S.at_ s (3 * S.rings + 3 * r + 2) := by simp only [time, item_turn h.2]
      exact .single this.ge (this.trans_lt (at_same (by omega)))
  have meets : Within S.time (S.at_ s (6 * S.rings)) (S.at_ s (6 * S.rings + 2 * S.barriers))
      ((List.range S.barriers).flatMap (S.meet i s)) := by
    refine .flatMap (fun b => S.at_ s (6 * S.rings + 2 * b)) _ (fun r _ => le (by omega)) fun b barrier => .ite fun h => ?_
    have same : turn (S.meets b) (S.round b s) = s := turn_count h.2
    have first : S.time (.meet b (S.round b s)) = S.at_ s (6 * S.rings + 2 * b) := by simp only [time, same]
    have second : S.time (.pass b (S.round b s)) = S.at_ s (6 * S.rings + 2 * b + 1) := by simp only [time, same]
    exact (Within.single first.ge (first.trans_lt (at_same (by omega)))).append
      (.single second.ge (second.trans_lt (at_same (by omega)))) (le (by omega)) (le (by omega))
  have finish : Within S.time (S.at_ s (6 * S.rings + 2 * S.barriers)) (S.at_ s S.width)
      ((List.range S.rings).flatMap (S.finish i s)) := by
    refine (Within.flatMap (fun r => S.at_ s (6 * S.rings + 2 * S.barriers + r)) _ (fun r _ => le (by omega))
      fun r ring => .ite fun h => ?_).mono le_rfl (le (by omega))
    obtain ⟨-, hold, on⟩ := h
    have : S.time (.free r (S.item r s)) = S.at_ s (6 * S.rings + 2 * S.barriers + r) := by
      simp only [time, hold, Bool.false_eq_true, ite_false, item_turn on]
    exact .single this.ge (this.trans_lt (at_same (by omega)))
  exact (((release.append prefetch (le (by omega)) (le (by omega))).append loads (le (by omega)) (le (by omega))).append meets
    (le (by omega)) (le (by omega))).append finish (le (by omega)) (le (by omega))

theorem jobs_within (i : ι) : (S.program.jobs i).Pairwise fun a b => S.time a < S.time b := by
  have wide := S.width_eq
  have start : S.at_ 0 0 = S.width := by unfold at_; omega
  have mono (s : Nat) : S.at_ s 0 ≤ S.at_ (s + 1) 0 := (at_lt (Nat.lt_succ_self s) (by omega)).le
  have low : ∀ s, S.at_ 0 0 ≤ S.at_ s 0 := fun s => by
    induction s with
    | zero => exact le_rfl
    | succ s ih => exact ih.trans (mono s)
  have before : Within S.time 0 (S.at_ 0 0) ((List.range S.rings).flatMap (S.before i)) := by
    refine (Within.flatMap (fun r => r) _ (fun r _ => by omega) fun r ring => .ite fun h => ?_).mono le_rfl (by omega)
    have : S.time (.fill r 0) = r := by simp only [time, h.2.1, ite_true]
    exact .single this.ge (by omega)
  have after : Within S.time (S.at_ S.steps 0) (S.at_ S.steps S.rings) ((List.range S.rings).flatMap (S.after i)) := by
    refine .flatMap (fun r => S.at_ S.steps r) _ (fun r _ => Nat.add_le_add_left (by omega) _) fun r ring => .ite fun h => ?_
    have : S.time (.free r (S.total r - 1)) = S.at_ S.steps r := by
      simp only [time, h.2.1, ite_true, show ¬(S.total r - 1 + 1 < S.total r) by omega, ite_false]
    exact .single this.ge (this.trans_lt (at_same (by omega)))
  exact ((before.append (Within.flatMap (fun s => S.at_ s 0) S.steps (fun s _ => mono s) fun s less => body_within i less)
    (Nat.zero_le _) (low _)).append after (Nat.zero_le _) (Nat.add_le_add_left (by omega) _)).1

theorem jobs_paired (i : ι) : Paired (S.program.jobs i) := by
  have body (s : Nat) : Paired (S.body i s) := by
    refine (((Paired.append (.flatMap (fun r => .none fun b n h => ?_) _) (.flatMap (fun r => .none fun b n h => ?_) _)).append
      (.flatMap (fun r => .none fun b n h => ?_) _)).append (.flatMap (fun b => ?_) _)).append (.flatMap (fun r => .none fun b n h => ?_) _)
    · simp [part_mem] at h
    · simp [part_mem] at h
    · simp [part_mem] at h
    · unfold meet; split
      · exact .two _ _
      · exact .none fun _ _ h => nomatch h
    · simp [part_mem] at h
  refine ((Paired.flatMap (fun r => .none fun b n h => ?_) _).append (.flatMap body _)).append
    (.flatMap (fun r => .none fun b n h => ?_) _) <;> simp [before_mem, after_mem] at h

theorem ordered (V : S.Valid) : S.program.Ordered fun _ => S.time where
  slots := V.slots
  increasing i := jobs_within i
  reserve _ _ _ := reserve_mem V
  fill _ _ _ := fill_mem
  take _ _ _ := take_mem
  free _ _ _ := free_mem
  served r h := by
    have := (items_iff.mp h).1
    exact ⟨V.producer r this, V.consumer r this⟩
  filling _ _ _ _ low _ := time_reserve V low
  usage _ _ _ _ h := time_free (items_iff.mp h).1 (items_iff.mp h).2
  passed _ _ _ _ _ _ h := time_fill (items_iff.mp h).1 (items_iff.mp h).2
  again _ _ _ _ _ _ h := time_again V (items_iff.mp h).1 (items_iff.mp h).2
  meet _ _ _ := meet_mem.1
  pass _ _ _ := meet_mem.2
  staffed b h := V.member b (rounds_iff.mp h).1
  pair i k b n h := jobs_paired i k b n h
  together _ _ _ _ _ _ _ := at_same (Nat.lt_succ_self _)
  following _ b _ _ h := by
    have := S.width_eq
    have := (rounds_iff.mp h).1
    exact at_lt (turn_lt (Nat.lt_succ_self _) (rounds_iff.mp h).2) (by omega)

end Streams

theorem streams_expected : StreamsExpected := fun _ _ V => ⟨_, Streams.ordered V⟩

end AMDGPU.Pipeline
