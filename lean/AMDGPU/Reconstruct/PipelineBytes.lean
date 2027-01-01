import AMDGPU.Reconstruct.Pipeline
import AMDGPU.Reconstruct.PipelinePeriod
import AMDGPU.Reconstruct.PipelineBytesSpec
import Mathlib.Algebra.BigOperators.Fin

/-! Proofs of the statements in `PipelineBytesSpec`. -/

namespace AMDGPU.Pipeline

open Model

variable {ι : Type} [Fintype ι] [DecidableEq ι] {M : Model ι} {P : Model.Plan ι}

theorem one_arrive {a : Act} {o amount : Nat} : a.one = .arrive o amount ↔ amount = 1 ∧ ∃ n, a = .arrive o n := by
  cases a <;> simp [Act.one, eq_comm, and_comm]

theorem one_parity {a : Act} {o p : Nat} : a.one = .parity o p ↔ a = .parity o p := by cases a <;> simp [Act.one]

theorem one_round {a : Act} {o : Nat} : a.one = .round o ↔ a = .round o := by cases a <;> simp [Act.one]

/-! ### Counting copies -/

namespace Counted

theorem act (e : Event ι) : (M.counted P).act e = (M.act e).map Act.one := by simp [Model.act, counted]

theorem arrives {o : Nat} {e : Event ι} : (M.counted P).Arrives o e ↔ M.Arrives o e := by
  simp only [Arrives, act, Option.map_eq_some_iff, one_arrive]
  constructor
  · rintro ⟨_, _, h, _, n, rfl⟩; exact ⟨n, h⟩
  · rintro ⟨n, h⟩; exact ⟨1, _, h, rfl, n, rfl⟩

theorem waits {o : Nat} {e : Event ι} : (M.counted P).Waits o e ↔ M.Waits o e := by
  simp [Waits, act, Option.map_eq_some_iff, one_parity, one_round]

theorem events : (M.counted P).events = M.events := by ext e; rw [mem_events, mem_events]; simp [counted]

theorem edge {a b : Event ι} : (M.counted P).Edge P a b ↔ M.Edge P a b := by
  constructor <;> rintro (inside | ⟨first, second, num⟩)
  · exact .next (by simpa [counted] using inside)
  · exact .phase (arrives.1 first) (waits.1 second) num
  · exact .next (by simpa [counted] using inside)
  · exact .phase (arrives.2 first) (waits.2 second) num

theorem before {a b : Event ι} : (M.counted P).Before P a b ↔ M.Before P a b :=
  ⟨Relation.TransGen.mono (fun _ _ => edge.1) _ _, Relation.TransGen.mono (fun _ _ => edge.2) _ _⟩

theorem amount (S : M.Scheduled P) (o : Nat) (e : Event ι) : (M.counted P).amount o e = if M.amount o e = 0 then 0 else 1 := by
  by_cases h : M.Arrives o e
  · have some_ := (S.arrives o e h).1
    obtain ⟨n, known⟩ := h
    have : (M.counted P).act e = some (.arrive o 1) := by rw [act, known]; rfl
    rw [amount_arrive this, ite_eq_right (by omega)]
  · have none : M.amount o e = 0 := by by_contra some_; exact h (arrives_of_amount some_)
    rw [none, ite_eq_left rfl]
    by_contra some_
    exact h (arrives.1 (arrives_of_amount some_))

theorem scheduled (S : M.Scheduled P) : (M.counted P).Scheduled P := by
  have count (o phase : Nat) : ∑ e ∈ (M.counted P).events with P.num e = phase, (M.counted P).amount o e = M.copies P o phase := by
    rw [events]; exact Finset.sum_congr rfl fun e _ => amount S o e
  refine ⟨fun o phase => ?_, fun o e h => ?_, fun o phase low => ?_, fun o => ?_, fun o e h => S.enough o e (waits.1 h),
    fun o a b first second next => before.2 (S.early o a b (arrives.1 first) (arrives.1 second) next), fun o w h low => ?_, ?_, fun i k o p h => ?_, fun i k o h => ?_⟩
  · simp only [counted]
    split
    · rename_i low
      obtain ⟨e, h, same⟩ := S.batch low
      refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨e, Finset.mem_filter.2 ⟨h.mem, same⟩, ?_⟩
      rw [ite_eq_right (S.arrives o e h).1.ne']
      exact Nat.one_pos
    · exact Nat.succ_pos _
  · have h := arrives.1 h
    refine ⟨?_, (S.arrives o e h).2⟩
    rw [amount S, ite_eq_right (S.arrives o e h).1.ne']
    exact Nat.one_pos
  · rw [count]; simp [counted, low]
  · rw [count]; simp [counted]
  · obtain ⟨a, h, num, order⟩ := S.lapping o w (waits.1 h) low
    exact ⟨a, arrives.2 h, num, before.2 order⟩
  · obtain ⟨rank, up⟩ := S.acyclic
    exact ⟨rank, fun a b h => up a b (edge.1 h)⟩
  · rw [act, Option.map_eq_some_iff] at h
    obtain ⟨a, h, same⟩ := h
    obtain rfl := one_parity.1 same
    obtain ⟨parity, rest⟩ := S.parity i k o p h
    refine ⟨parity, rest.imp id ?_⟩
    rintro ⟨w, wait, near, earlier, low, path⟩
    exact ⟨w, waits.2 wait, near, earlier, low, path.imp id before.2⟩
  · rw [act, Option.map_eq_some_iff] at h
    obtain ⟨a, h, same⟩ := h
    obtain rfl := one_round.1 same
    obtain ⟨k', same, h, num⟩ := S.round i k o h
    exact ⟨k', same, arrives.2 h, num⟩

theorem ended (S : M.Scheduled P) {s : State ι} (closed : M.Closed P s) (o : Nat) : M.ended s o = (M.counted P).ended s o := by
  have S' := scheduled S
  have closed' : (M.counted P).Closed P s := fun a b h => closed a b (edge.1 h)
  obtain ⟨le, done, last⟩ := closed.ended S o
  obtain ⟨le', done', last'⟩ := closed'.ended S' o
  rcases Nat.lt_trichotomy (M.ended s o) ((M.counted P).ended s o) with less | same | less
  · rcases last with top | ⟨a, h, num, missing⟩
    · omega
    · exact absurd (done' a (arrives.2 h) (by omega)) missing
  · exact same
  · rcases last' with top | ⟨a, h, num, missing⟩
    · omega
    · exact absurd (done a (arrives.1 h) (by omega)) missing

theorem same_step (S : M.Scheduled P) {s : State ι} (closed : M.Closed P s) (i : ι) :
    (M.Enabled i s ↔ (M.counted P).Enabled i s) ∧ M.advance i s = (M.counted P).advance i s := by
  have same := ended S closed
  unfold Enabled advance
  rw [act]
  cases M.act (i, s.pos i) with
  | none => simp
  | some a => cases a <;> simp [Act.one, same]

end Counted

theorem bytes_expected : BytesExpected := by
  intro ι _ _ M P S
  have S' := Counted.scheduled S
  have into {s : State ι} (h : M.Reachable s) : (M.counted P).Reachable s := by
    induction h with
    | start => exact .start
    | step i h step ih =>
      obtain ⟨enabled, go⟩ := Counted.same_step S (h.inv S).closed i
      exact .step i ih ⟨enabled.1 step.1, step.2.trans go⟩
  have back {s : State ι} (h : (M.counted P).Reachable s) : M.Reachable s := by
    induction h with
    | start => exact .start
    | step i h step ih =>
      obtain ⟨enabled, go⟩ := Counted.same_step S (ih.inv S).closed i
      exact .step i ih ⟨enabled.2 step.1, step.2.trans go.symm⟩
  exact ⟨S', fun s => ⟨into, back⟩, fun s => by simp [Finished, counted], fun s h => ⟨Counted.ended S (h.inv S).closed, Counted.same_step S (h.inv S).closed⟩⟩

/-! ### Repeated arrivals -/

namespace Spread

variable {times : Event ι → Nat} {size : Nat → Nat}

/-- For each place the action that it repeats. -/
def origins (M : Model ι) (times : Event ι → Nat) (i : ι) : List Nat := (List.range' 0 (M.prog i).length).flatMap fun k => List.replicate (times (i, k)) k

def origin (M : Model ι) (times : Event ι → Nat) (e : Event ι) : Event ι := (e.1, (origins M times e.1).getD e.2 0)

theorem first_length (i : ι) (k : Nat) : ((List.range' 0 k).flatMap fun k => List.replicate (times (i, k)) k).length = Model.first times (i, k) := by
  rw [List.length_flatMap, first, Finset.sum_range, ← List.sum_ofFn]
  congr 1
  refine List.ext_getElem (by simp) fun n _ _ => by simp

theorem origins_get {i : ι} {m k : Nat} : (origins M times i)[m]? = some k ↔ k < (M.prog i).length ∧ ∃ c < times (i, k), m = Model.first times (i, k) + c := by
  rw [origins, pieces_get]
  simp only [Nat.zero_add, first_length, List.getElem?_replicate]
  constructor
  · rintro ⟨j, c, low, h, rfl⟩
    split at h
    · cases h; exact ⟨low, c, by assumption, rfl⟩
    · cases h
  · rintro ⟨low, c, small, rfl⟩
    exact ⟨k, c, low, by rw [ite_eq_left small], rfl⟩

theorem prog_eq (i : ι) : ((M.spread times size).prog i).map some = (origins M times i).map fun k => (M.act (i, k)).map Act.one := by
  have zip : ∀ (list : List Act), (list.zipIdx.flatMap fun a => List.replicate (times (i, a.2)) a.1.one).map some =
      ((List.range' 0 list.length).flatMap fun k => List.replicate (times (i, k)) k).map fun k => list[k]?.map Act.one := by
    intro list
    induction list using List.reverseRecOn with
    | nil => rfl
    | append_singleton list a ih =>
      rw [List.zipIdx_append, List.flatMap_append, List.map_append, ih, List.length_append, List.length_singleton, pieces_add, List.map_append]
      congr 1
      · rw [List.map_flatMap, List.map_flatMap]
        refine List.flatMap_congr fun k mem => ?_
        have : k < list.length := by simpa using mem
        simp [List.getElem?_append_left this]
      · simp
  exact zip (M.prog i)

theorem act (e : Event ι) (low : e.2 < (origins M times e.1).length) :
    (M.spread times size).act e = (M.act (origin M times e)).map Act.one := by
  have h := congrArg (·[e.2]?) (prog_eq (M := M) (times := times) (size := size) e.1)
  simp only [List.getElem?_map, List.getElem?_eq_getElem low, Option.map_some] at h
  have : ((M.spread times size).prog e.1)[e.2]? = (M.act (e.1, (origins M times e.1)[e.2])).map Act.one := by
    cases known : ((M.spread times size).prog e.1)[e.2]? with
    | none => rw [known] at h; cases h
    | some a => rw [known] at h; exact Option.some.inj h
  rw [Model.act, this, origin, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem low, Option.getD_some]

theorem length (i : ι) : ((M.spread times size).prog i).length = (origins M times i).length := by
  simpa using congrArg List.length (prog_eq (M := M) (times := times) (size := size) i)

theorem mem {e : Event ι} : e ∈ (M.spread times size).events ↔ e.2 < (origins M times e.1).length := by rw [mem_events, length]

/-- A place repeats one action. -/
theorem place {e : Event ι} (h : e ∈ (M.spread times size).events) :
    origin M times e ∈ M.events ∧ ∃ c < times (origin M times e), e.2 = Model.first times (origin M times e) + c := by
  have low := mem.1 h
  have get : (origins M times e.1)[e.2]? = some (origin M times e).2 := by
    rw [origin, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem low, Option.getD_some]
  obtain ⟨inside, c, small, same⟩ := origins_get.1 get
  exact ⟨mem_events.2 inside, c, small, same⟩

theorem copy {e : Event ι} (h : e ∈ M.events) {c : Nat} (small : c < times e) :
    (e.1, Model.first times e + c) ∈ (M.spread times size).events ∧ origin M times (e.1, Model.first times e + c) = e := by
  have get := (origins_get (M := M) (times := times) (i := e.1) (m := Model.first times e + c) (k := e.2)).2 ⟨mem_events.1 h, c, small, rfl⟩
  exact ⟨mem.2 (List.getElem?_eq_some_iff.1 get).1, Prod.ext rfl (by simp [origin, List.getD_eq_getElem?_getD, get])⟩

theorem first_succ (i : ι) (k : Nat) : Model.first times (i, k + 1) = Model.first times (i, k) + times (i, k) := Finset.sum_range_succ ..

theorem first_mono (i : ι) : Monotone fun k => Model.first times (i, k) := fun _ _ le => Finset.sum_le_sum_of_subset (Finset.range_mono le)

theorem later {i : ι} {m m' : Nat} (h : (i, m) ∈ (M.spread times size).events) (h' : (i, m') ∈ (M.spread times size).events)
    (less : (origin M times (i, m)).2 < (origin M times (i, m')).2) : m < m' := by
  obtain ⟨_, c, small, same⟩ := place h
  obtain ⟨_, c', _, same'⟩ := place h'
  have := first_mono (times := times) i less
  simp only [first_succ] at this
  simp only at same same'
  have one : Model.first times (origin M times (i, m)) = Model.first times (i, (origin M times (i, m)).2) := rfl
  have two : Model.first times (origin M times (i, m')) = Model.first times (i, (origin M times (i, m')).2) := rfl
  have three : times (origin M times (i, m)) = times (i, (origin M times (i, m)).2) := rfl
  omega

def plan (M : Model ι) (P : Model.Plan ι) (times : Event ι → Nat) : Model.Plan ι := ⟨fun e => P.num (origin M times e), P.phases⟩

theorem arrives {o : Nat} {e : Event ι} : (M.spread times size).Arrives o e ↔ e ∈ (M.spread times size).events ∧ M.Arrives o (origin M times e) := by
  constructor
  · intro h
    have inside := h.mem
    obtain ⟨n, h⟩ := h
    rw [act e (mem.1 inside), Option.map_eq_some_iff] at h
    obtain ⟨a, h, same⟩ := h
    obtain ⟨_, n, rfl⟩ := one_arrive.1 same
    exact ⟨inside, n, h⟩
  · rintro ⟨inside, n, h⟩
    exact ⟨1, by rw [act e (mem.1 inside), h]; rfl⟩

theorem waits {o : Nat} {e : Event ι} : (M.spread times size).Waits o e ↔ e ∈ (M.spread times size).events ∧ M.Waits o (origin M times e) := by
  constructor
  · intro h
    have inside : e ∈ (M.spread times size).events := mem_events.2 h.lt
    refine ⟨inside, ?_⟩
    simpa [Waits, act e (mem.1 inside), Option.map_eq_some_iff, one_parity, one_round] using h
  · rintro ⟨inside, h⟩
    simpa [Waits, act e (mem.1 inside), Option.map_eq_some_iff, one_parity, one_round] using h

theorem chain {i : ι} {m : Nat} : ∀ {m' : Nat}, m < m' → (i, m') ∈ (M.spread times size).events →
    (M.spread times size).Before (plan M P times) (i, m) (i, m')
  | m' + 1, less, inside => by
    have low := mem_events.1 inside
    have edge : (M.spread times size).Edge (plan M P times) (i, m') (i, m' + 1) := .next low
    rcases Nat.lt_succ_iff_lt_or_eq.1 less with less | rfl
    · exact (chain less (mem_events.2 (Nat.lt_of_succ_lt low))).tail edge
    · exact .single edge

/-- All repetitions of one action come before all those of a later one. -/
theorem lift (positive : ∀ e, 0 < times e) {a b : Event ι} (path : M.Before P a b) : ∀ {a' b' : Event ι}, a' ∈ (M.spread times size).events →
    b' ∈ (M.spread times size).events → origin M times a' = a → origin M times b' = b → (M.spread times size).Before (plan M P times) a' b' := by
  have step {a b : Event ι} (h : M.Edge P a b) {a' b' : Event ι} (ha : a' ∈ (M.spread times size).events) (hb : b' ∈ (M.spread times size).events)
      (one : origin M times a' = a) (two : origin M times b' = b) : (M.spread times size).Before (plan M P times) a' b' := by
    rcases h.elim with ⟨i, k, rfl, rfl⟩ | ⟨o, first, second, num⟩
    · obtain ⟨j, m⟩ := a'
      obtain ⟨j', m'⟩ := b'
      obtain rfl : j = i := congrArg Prod.fst one
      obtain rfl : j' = j := congrArg Prod.fst two
      exact chain (later ha hb (by rw [one, two]; exact Nat.lt_succ_self k)) hb
    · refine .single (.phase (arrives.2 ⟨ha, one ▸ first⟩) (waits.2 ⟨hb, two ▸ second⟩) ?_)
      simp only [plan, one, two, num]
  induction path with
  | single h => exact step h
  | tail _ h ih =>
    intro a' b' ha hb one two
    obtain ⟨inside, same⟩ := copy (M := M) (size := size) h.valid.1 (positive _)
    exact (ih ha inside one same).trans (step h inside hb same two)

theorem sum_eq (f : Event ι → Nat) : ∑ e ∈ (M.spread times size).events, f (origin M times e) = ∑ e ∈ M.events, times e * f e := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (s := (M.spread times size).events) (t := M.events) (g := origin M times) fun e h => (place h).1]
  refine Finset.sum_congr rfl fun e h => ?_
  rw [Finset.sum_congr rfl (g := fun _ => f e) fun e' mem => by rw [(Finset.mem_filter.1 mem).2], Finset.sum_const, smul_eq_mul]
  congr 1
  rw [← Finset.card_range (times e)]
  symm
  refine Finset.card_bij (fun c _ => (e.1, Model.first times e + c)) ?_ ?_ ?_
  · intro c small
    exact Finset.mem_filter.2 (copy h (Finset.mem_range.1 small))
  · intro c _ c' _ same
    have := congrArg Prod.snd same
    simp only at this
    omega
  · intro e' mem
    obtain ⟨inside, same⟩ := Finset.mem_filter.1 mem
    obtain ⟨_, c, small, here⟩ := place inside
    rw [same] at small here
    exact ⟨c, Finset.mem_range.2 small, Prod.ext (by rw [← same]; rfl) here.symm⟩

theorem amount (S : M.Scheduled P) (o : Nat) {e : Event ι} (h : e ∈ (M.spread times size).events) :
    (M.spread times size).amount o e = if M.amount o (origin M times e) = 0 then 0 else 1 := by
  by_cases used : M.Arrives o (origin M times e)
  · have some_ := (S.arrives o _ used).1
    obtain ⟨n, known⟩ := used
    have : (M.spread times size).act e = some (.arrive o 1) := by rw [act e (mem.1 h), known]; rfl
    rw [amount_arrive this, ite_eq_right (by omega)]
  · have none : M.amount o (origin M times e) = 0 := by by_contra some_; exact used (arrives_of_amount some_)
    rw [none, ite_eq_left rfl]
    by_contra some_
    exact used (arrives.1 (arrives_of_amount some_)).2

theorem sum_phase (S : M.Scheduled P) (o phase : Nat) :
    ∑ e ∈ (M.spread times size).events with (plan M P times).num e = phase, (M.spread times size).amount o e =
      ∑ e ∈ M.events with P.num e = phase, times e * if M.amount o e = 0 then 0 else 1 := by
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Eq.trans (Finset.sum_congr rfl fun e h => ?_) ((sum_eq (M := M) (times := times) (size := size)
    fun e => if P.num e = phase then if M.amount o e = 0 then 0 else 1 else 0).trans (Finset.sum_congr rfl fun e _ => ?_))
  · rw [amount S o h]; rfl
  · split <;> simp

/-- If the repetitions fill the phases, the plan is right. -/
theorem scheduled (S : M.Scheduled P) (positive : ∀ e, 0 < times e) (once : ∀ o e, M.Waits o e → times e = 1) (sizes : ∀ o, 0 < size o)
    (full : ∀ o, ∀ phase < P.phases o, ∑ e ∈ M.events with P.num e = phase, (times e * if M.amount o e = 0 then 0 else 1) = size o)
    (rest : ∀ o, ∑ e ∈ M.events with P.num e = P.phases o, (times e * if M.amount o e = 0 then 0 else 1) < size o) :
    (M.spread times size).Scheduled (plan M P times) := by
  have some_copy {e : Event ι} (h : e ∈ M.events) := copy (size := size) h (positive e)
  refine ⟨fun o _ => sizes o, fun o e h => ?_, fun o phase low => (sum_phase S o phase).trans (full o phase low), fun o => lt_of_eq_of_lt (sum_phase S o _) (rest o),
    fun o e h => S.enough o _ (waits.1 h).2, fun o a b first second next => ?_, fun o w h low => ?_, ?_, fun i m o p h => ?_, fun i m o h => ?_⟩
  · obtain ⟨inside, h⟩ := arrives.1 h
    refine ⟨?_, (S.arrives o _ h).2⟩
    rw [amount S o inside, ite_eq_right (S.arrives o _ h).1.ne']
    exact Nat.one_pos
  · obtain ⟨inside, first⟩ := arrives.1 first
    obtain ⟨inside', second⟩ := arrives.1 second
    exact lift positive (S.early o _ _ first second next) inside inside' rfl rfl
  · obtain ⟨inside, h⟩ := waits.1 h
    obtain ⟨a, known, num, order⟩ := S.lapping o _ h low
    obtain ⟨inside', same⟩ := some_copy known.mem
    exact ⟨_, arrives.2 ⟨inside', same.symm ▸ known⟩, by simp only [plan, same]; exact num, lift positive order inside inside' rfl same⟩
  · obtain ⟨rank, up⟩ := S.acyclic
    let most := Finset.univ.sup fun i => ((M.spread times size).prog i).length
    refine ⟨fun e => rank (origin M times e) * (most + 1) + e.2, fun a b h => ?_⟩
    have ha : a.2 < most + 1 := Nat.lt_succ_of_lt (lt_of_lt_of_le (mem_events.1 h.valid.1) (Finset.le_sup (f := fun i => ((M.spread times size).prog i).length) (Finset.mem_univ a.1)))
    have jump (less : rank (origin M times a) < rank (origin M times b)) : rank (origin M times a) * (most + 1) + a.2 < rank (origin M times b) * (most + 1) + b.2 := by
      have := Nat.mul_le_mul_right (most + 1) less
      rw [Nat.succ_mul] at this
      omega
    have valid := h.valid
    rcases h.elim with ⟨i, m, rfl, rfl⟩ | ⟨o, first, second, num⟩
    · obtain ⟨_, c, small, same⟩ := place valid.1
      obtain ⟨inside, c', small', same'⟩ := place valid.2
      rcases Nat.lt_trichotomy (origin M times (i, m)).2 (origin M times (i, m + 1)).2 with less | equal | more
      · have next : (origin M times (i, m + 1)).2 = (origin M times (i, m)).2 + 1 := by
          by_contra far
          have mono := first_mono (times := times) i (show (origin M times (i, m)).2 + 1 + 1 ≤ (origin M times (i, m + 1)).2 by omega)
          simp only [first_succ] at mono
          have := positive (i, (origin M times (i, m)).2 + 1)
          have one : Model.first times (origin M times (i, m)) = Model.first times (i, (origin M times (i, m)).2) := rfl
          have two : Model.first times (origin M times (i, m + 1)) = Model.first times (i, (origin M times (i, m + 1)).2) := rfl
          have three : times (origin M times (i, m)) = times (i, (origin M times (i, m)).2) := rfl
          simp only at same same'
          omega
        refine jump (up _ _ ?_)
        have : origin M times (i, m + 1) = (i, (origin M times (i, m)).2 + 1) := Prod.ext rfl next
        rw [this] at inside ⊢
        exact .next (mem_events.1 inside)
      · have : origin M times (i, m) = origin M times (i, m + 1) := Prod.ext rfl equal
        change rank (origin M times (i, m)) * (most + 1) + m < rank (origin M times (i, m + 1)) * (most + 1) + (m + 1)
        rw [this]
        exact Nat.add_lt_add_left (Nat.lt_succ_self m) _
      · exact absurd (later valid.2 valid.1 more) (by omega)
    · exact jump (up _ _ (.phase (arrives.1 first).2 (waits.1 second).2 num))
  · have inside : (i, m) ∈ (M.spread times size).events := mem_events.2 (act_lt h)
    rw [act _ (mem.1 inside), Option.map_eq_some_iff] at h
    obtain ⟨a, h, same⟩ := h
    obtain rfl := one_parity.1 same
    obtain ⟨parity, before⟩ := S.parity i _ o p h
    refine ⟨parity, before.imp id ?_⟩
    rintro ⟨w, wait, near, earlier, low, path⟩
    have known : (i, earlier) ∈ M.events := mem_events.2 (low.trans (act_lt h))
    obtain ⟨there, back⟩ := some_copy known
    obtain ⟨there', back'⟩ := some_copy (mem_events.2 wait.lt)
    refine ⟨_, waits.2 ⟨there', back'.symm ▸ wait⟩, by simp only [plan, back']; exact near, _, later there inside (by rw [back]; exact low), path.imp ?_ ?_⟩
    · rintro rfl; rfl
    · exact fun path => lift positive path there' there back' back
  · have inside : (i, m) ∈ (M.spread times size).events := mem_events.2 (act_lt h)
    rw [act _ (mem.1 inside), Option.map_eq_some_iff] at h
    obtain ⟨a, h, same⟩ := h
    obtain rfl := one_round.1 same
    obtain ⟨_, c, small, here⟩ := place inside
    obtain ⟨k, next, known, num⟩ := S.round i _ o h
    rw [once o _ (.inr h)] at small
    have whole : origin M times (i, m) = (i, k + 1) := Prod.ext rfl next
    rw [whole, first_succ] at here
    have := positive (i, k)
    obtain ⟨there, back⟩ := copy (size := size) known.mem (show times (i, k) - 1 < times (i, k) by omega)
    refine ⟨Model.first times (i, k) + (times (i, k) - 1), by simp only at here; omega, arrives.2 ⟨there, back.symm ▸ known⟩, ?_⟩
    simp only [plan, back]
    exact num

end Spread

theorem spread_expected : SpreadExpected := by
  classical
  intro ι _ _ M P S
  let unit (o : Nat) (e : Event ι) : Nat := if M.amount o e = 0 then 0 else 1
  let size (o : Nat) : Nat := ∑ e ∈ M.events, unit o e + 1
  -- In each phase that ends one arrival makes up for what is missing.
  let lead (o phase : Nat) : Option (Event ι) := if low : phase < P.phases o then some (S.batch low).choose else none
  let times (e : Event ι) : Nat := match M.act e with
    | some (.arrive o _) => if lead o (P.num e) = some e then size o - M.copies P o (P.num e) + 1 else 1
    | _ => 1
  have arrive {o : Nat} {e : Event ι} (h : M.Arrives o e) : times e = if lead o (P.num e) = some e then size o - M.copies P o (P.num e) + 1 else 1 := by
    obtain ⟨n, h⟩ := h
    simp only [times, h]
  have positive (e : Event ι) : 0 < times e := by
    simp only [times]
    split
    · split <;> omega
    · exact Nat.one_pos
  have once (o : Nat) (e : Event ι) (h : M.Waits o e) : times e = 1 := by
    rcases h with ⟨_, h⟩ | h <;> simp only [times, h]
  have few (o phase : Nat) : M.copies P o phase < size o :=
    Nat.lt_succ_of_le (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
  have used {o : Nat} {e : Event ι} (h : unit o e ≠ 0) : M.Arrives o e := by
    refine arrives_of_amount fun none => h ?_
    simp only [unit, none, ite_true]
  have full (o phase : Nat) (low : phase < P.phases o) : ∑ e ∈ M.events with P.num e = phase, (times e * unit o e) = size o := by
    obtain ⟨known, num⟩ := (S.batch low).choose_spec
    set leader := (S.batch low).choose with def_
    have lead_ : lead o phase = some leader := by simp only [lead, low, dite_true]; rfl
    have inside : leader ∈ M.events.filter fun e => P.num e = phase := Finset.mem_filter.2 ⟨known.mem, num⟩
    have one : unit o leader = 1 := ite_eq_right (S.arrives o _ known).1.ne'
    have other : ∑ e ∈ (M.events.filter fun e => P.num e = phase).erase leader, times e * unit o e =
        ∑ e ∈ (M.events.filter fun e => P.num e = phase).erase leader, unit o e := by
      refine Finset.sum_congr rfl fun e mem => ?_
      obtain ⟨different, mem⟩ := Finset.mem_erase.1 mem
      by_cases none : unit o e = 0
      · rw [none, Nat.mul_zero]
      · rw [arrive (used none), (Finset.mem_filter.1 mem).2, lead_, ite_eq_right (fun same => different (Option.some.inj same).symm), Nat.one_mul]
    have count : M.copies P o phase = unit o leader + ∑ e ∈ (M.events.filter fun e => P.num e = phase).erase leader, unit o e :=
      (Finset.add_sum_erase _ _ inside).symm
    rw [← Finset.add_sum_erase _ _ inside, other, arrive known, num, lead_, ite_eq_left rfl, one]
    have := few o phase
    omega
  have rest (o : Nat) : ∑ e ∈ M.events with P.num e = P.phases o, (times e * unit o e) < size o := by
    refine lt_of_eq_of_lt (Finset.sum_congr rfl fun e mem => ?_) (few o (P.phases o))
    by_cases none : unit o e = 0
    · rw [none, Nat.mul_zero]; exact none.symm
    · have off : lead o (P.phases o) = Option.none := by simp [lead]
      rw [arrive (used none), (Finset.mem_filter.1 mem).2, off, ite_eq_right (by simp), Nat.one_mul]
  refine ⟨times, size, Spread.plan M P times, Spread.scheduled S positive once (fun o => Nat.succ_pos _) full rest, rfl, fun o => rfl, positive, once, ?_⟩
  intro e h c small
  obtain ⟨inside, same⟩ := Spread.copy (size := size) h small
  exact ⟨by rw [Spread.act _ (Spread.mem.1 inside), same], by simp only [Spread.plan, same]⟩

/-- The number of ended phases, without a search from the number of arrivals down. -/
theorem ended_of_totals {ι : Type} [Fintype ι] [DecidableEq ι] {M : Model ι} {s : State ι} {o phases : Nat}
    (small : phases ≤ M.count s o) (low : M.total o phases ≤ M.count s o) (high : M.count s o < M.total o (phases + 1)) :
    M.ended s o = phases :=
  Nat.findGreatest_eq_iff.2 ⟨small, fun _ => low, fun _ more _ =>
    Nat.not_le.2 (high.trans_le (Model.total_mono o (Nat.succ_le_of_lt more)))⟩

theorem bytes_cases_expected : BytesCasesExpected := by
  refine ⟨fun o phase => by dsimp only; split <;> decide, by decide +kernel, by decide +kernel, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals exact ended_of_totals (by decide +kernel) (by decide +kernel) (by decide +kernel)

end AMDGPU.Pipeline
