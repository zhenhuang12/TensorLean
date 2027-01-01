import AMDGPU.Reconstruct.Pipeline
import AMDGPU.Reconstruct.RingsSpec
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Ring

/-! Proofs of the statements in `RingsSpec`. -/

set_option linter.unusedSectionVars false

namespace AMDGPU.Pipeline.Rings

open Model

variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : Rings ι} {rank : ι → Job → Nat}

/-- Job `a` is at place `k` of the list of wave `i`. -/
abbrev At (R : Rings ι) (i : ι) (k : Nat) (a : Job) : Prop := (R.jobs i)[k]? = some a

theorem act_at {i : ι} {k : Nat} {a : Job} (h : R.At i k a) : R.model.act (i, k) = some (R.act a) := by
  show ((R.jobs i).map R.act)[k]? = _
  rw [List.getElem?_map, h]; rfl

theorem num_at {i : ι} {k : Nat} {a : Job} (h : R.At i k a) : R.plan.num (i, k) = R.phase a := by
  show (((R.jobs i)[k]?).map R.phase).getD 0 = _
  rw [h]; rfl

theorem at_act {e : Event ι} {a : Act} (h : R.model.act e = some a) : ∃ job, R.At e.1 e.2 job ∧ R.act job = a := by
  change ((R.jobs e.1).map R.act)[e.2]? = _ at h
  rw [List.getElem?_map] at h
  exact Option.map_eq_some_iff.mp h

theorem find {i : ι} {a : Job} (h : a ∈ R.jobs i) : ∃ k, R.At i k a := List.mem_iff_getElem?.mp h

theorem At.mem {i : ι} {k : Nat} {a : Job} (h : R.At i k a) : a ∈ R.jobs i := List.mem_of_getElem? h

theorem At.inside {i : ι} {k : Nat} {a : Job} (h : R.At i k a) : k < (R.model.prog i).length := by
  show k < ((R.jobs i).map R.act).length
  rw [List.length_map]; exact (List.getElem?_eq_some_iff.mp h).1

theorem before_lt {M : Model ι} {P : Plan ι} {i : ι} {k l : Nat} (less : k < l) (inside : l < (M.prog i).length) :
    M.Before P (i, k) (i, l) := by
  induction l, less using Nat.le_induction with
  | base => exact .single (.next inside)
  | succ l less ih => exact .tail (ih (by omega)) (.next inside)

theorem Ordered.place (O : R.Ordered rank) {i : ι} {k l : Nat} {a b : Job} (first : R.At i k a) (second : R.At i l b)
    (less : rank i a < rank i b) : k < l := by
  obtain ⟨insideA, rfl⟩ := List.getElem?_eq_some_iff.mp first
  obtain ⟨insideB, rfl⟩ := List.getElem?_eq_some_iff.mp second
  rcases Nat.lt_trichotomy k l with here | rfl | back
  · exact here
  · exact absurd less (lt_irrefl _)
  · have := List.pairwise_iff_getElem.mp (O.increasing i) l k insideB insideA back
    omega

/-- A job is in a list once. -/
theorem Ordered.once (O : R.Ordered rank) {i : ι} {k l : Nat} {a : Job} (first : R.At i k a) (second : R.At i l a) : k = l := by
  obtain ⟨insideA, rfl⟩ := List.getElem?_eq_some_iff.mp first
  obtain ⟨insideB, same⟩ := List.getElem?_eq_some_iff.mp second
  rcases Nat.lt_trichotomy k l with here | rfl | back
  · have := List.pairwise_iff_getElem.mp (O.increasing i) k l insideA insideB here
    rw [same] at this; exact absurd this (lt_irrefl _)
  · rfl
  · have := List.pairwise_iff_getElem.mp (O.increasing i) l k insideB insideA back
    rw [same] at this; exact absurd this (lt_irrefl _)

theorem Ordered.within (O : R.Ordered rank) {i : ι} {k l : Nat} {a b : Job} (first : R.At i k a) (second : R.At i l b)
    (less : rank i a < rank i b) : R.model.Before R.plan (i, k) (i, l) := before_lt (O.place first second less) second.inside

theorem fill_take {i j : ι} {k l r n : Nat} (first : R.At i k (.fill r n)) (second : R.At j l (.take r n)) :
    R.model.Edge R.plan (i, k) (j, l) :=
  .phase (o := full r (n % R.slots r)) ⟨1, act_at first⟩ (.inl ⟨_, act_at second⟩) (by rw [num_at first, num_at second]; rfl)

theorem Ordered.free_reserve (O : R.Ordered rank) {i j : ι} {k l r n : Nat} (first : R.At i k (.free r n))
    (second : R.At j l (.reserve r (n + R.slots r))) : R.model.Edge R.plan (i, k) (j, l) := by
  refine .phase (o := empty r (n % R.slots r)) ⟨1, act_at first⟩ (.inl ⟨((n + R.slots r) / R.slots r - 1) % 2, ?_⟩) ?_
  · rw [act_at second, act, Nat.add_mod_right]
  · rw [num_at first, num_at second, phase, phase, Nat.add_div_right _ (O.slots r)]; rfl

/-- The slot is used between two fillings. -/
theorem Ordered.fill_fill (O : R.Ordered rank) {i j : ι} {k l r n : Nat} (first : R.At i k (.fill r n))
    (second : R.At j l (.fill r (n + R.slots r))) : R.model.Before R.plan (i, k) (j, l) := by
  obtain ⟨producer, inside⟩ := (O.fill j r _).mp second.mem
  obtain ⟨-, c, consumer⟩ := O.served r (by omega)
  obtain ⟨t, take⟩ := find ((O.take c r n).mpr ⟨consumer, by omega⟩)
  obtain ⟨f, free⟩ := find ((O.free c r n).mpr ⟨consumer, by omega⟩)
  obtain ⟨v, reserve⟩ := find ((O.reserve j r _).mpr ⟨producer, by omega, inside⟩)
  exact .head (fill_take first take) ((O.within take free (O.usage c r n consumer (by omega))).trans
    (.head (O.free_reserve free reserve) (O.within reserve second (O.filling j r _ producer (by omega) inside))))

theorem Ordered.fill_later (O : R.Ordered rank) {c : ι} {l r : Nat} : ∀ (turns : Nat) {p : ι} {k n : Nat},
    R.At p k (.fill r n) → R.At c l (.take r (n + turns * R.slots r)) → R.model.Before R.plan (p, k) (c, l)
  | 0, _, _, _, first, second => .single (fill_take first (by rwa [Nat.zero_mul, Nat.add_zero] at second))
  | turns + 1, p, k, n, first, second => by
    obtain ⟨-, inside⟩ := (O.take c r _).mp second.mem
    have := O.slots r
    have split : n + (turns + 1) * R.slots r = n + R.slots r + turns * R.slots r := by ring
    rw [split] at second inside
    obtain ⟨producer, -⟩ := (O.fill p r n).mp first.mem
    obtain ⟨k', next⟩ := find ((O.fill p r (n + R.slots r)).mpr ⟨producer, by omega⟩)
    exact (O.fill_fill first next).trans (O.fill_later turns next second)

theorem Ordered.free_later (O : R.Ordered rank) {p c : ι} {k l r m : Nat} (turns : Nat) (first : R.At c l (.free r m))
    (second : R.At p k (.reserve r (m + (turns + 1) * R.slots r))) : R.model.Before R.plan (c, l) (p, k) := by
  have := O.slots r
  obtain ⟨producer, -, inside⟩ := (O.reserve p r _).mp second.mem
  obtain ⟨consumer, -⟩ := (O.free c r m).mp first.mem
  cases turns with
  | zero =>
    rw [Nat.zero_add, Nat.one_mul] at second
    exact .single (O.free_reserve first second)
  | succ turns =>
    have split : m + (turns + 1 + 1) * R.slots r = m + R.slots r + turns * R.slots r + R.slots r := by ring
    rw [split] at second inside
    obtain ⟨v, reserve⟩ := find ((O.reserve p r (m + R.slots r)).mpr ⟨producer, by omega, by omega⟩)
    obtain ⟨f, fill⟩ := find ((O.fill p r (m + R.slots r)).mpr ⟨producer, by omega⟩)
    obtain ⟨t, take⟩ := find ((O.take c r (m + R.slots r + turns * R.slots r)).mpr ⟨consumer, by omega⟩)
    obtain ⟨g, free⟩ := find ((O.free c r (m + R.slots r + turns * R.slots r)).mpr ⟨consumer, by omega⟩)
    exact .head (O.free_reserve first reserve) ((O.within reserve fill (O.filling p r _ producer (by omega) (by omega))).trans
      ((O.fill_later turns fill take).trans ((O.within take free (O.usage c r _ consumer (by omega))).tail
        (O.free_reserve free second))))

/-! ### Counters -/

theorem full_ring (r slot : Nat) : Nat.unpair (full r slot / 3) = (r, slot) ∧ full r slot % 3 = 0 := by
  unfold full
  rw [Nat.mul_div_cancel_left _ (by decide), Nat.unpair_pair]
  exact ⟨rfl, Nat.mul_mod_right _ _⟩

theorem empty_ring (r slot : Nat) : Nat.unpair (empty r slot / 3) = (r, slot) ∧ empty r slot % 3 = 1 := by
  unfold empty
  rw [show (3 * Nat.pair r slot + 1) / 3 = Nat.pair r slot by omega, Nat.unpair_pair]
  exact ⟨rfl, by omega⟩

theorem meeting_mod (b : Nat) : meeting b / 3 = b ∧ meeting b % 3 = 2 := by unfold meeting; omega

theorem Ordered.lt_uses (O : R.Ordered rank) {r slot phase : Nat} (inside : slot < R.slots r) :
    phase < R.uses r slot ↔ phase * R.slots r + slot < R.items r := by
  rw [uses, Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le (O.slots r), Nat.add_mul]
  omega

theorem Ordered.phase_lt (O : R.Ordered rank) {r n : Nat} (inside : n < R.items r) :
    n / R.slots r < R.uses r (n % R.slots r) := by
  rw [O.lt_uses (Nat.mod_lt _ (O.slots r)), Nat.mul_comm]
  rwa [Nat.div_add_mod]

theorem Ordered.phases (O : R.Ordered rank) (r n : Nat) :
    R.plan.phases (full r (n % R.slots r)) = R.uses r (n % R.slots r) ∧
      R.plan.phases (empty r (n % R.slots r)) = R.uses r (n % R.slots r) := by
  have inside := Nat.mod_lt n (O.slots r)
  constructor
  · simp [plan, full_ring, inside]
  · simp [plan, empty_ring, inside]

theorem rounds_eq (b : Nat) : R.plan.phases (meeting b) = R.rounds b := by simp [plan, meeting_mod]

/-- An arrival fills or frees a slot or enters a barrier. -/
theorem arrives_iff {o : Nat} {e : Event ι} : R.model.Arrives o e ↔
    ∃ r n, (R.At e.1 e.2 (.fill r n) ∧ o = full r (n % R.slots r)) ∨ (R.At e.1 e.2 (.free r n) ∧ o = empty r (n % R.slots r)) ∨
      R.At e.1 e.2 (.meet r n) ∧ o = meeting r := by
  constructor
  · rintro ⟨amount, h⟩
    obtain ⟨job, here, same⟩ := at_act h
    cases job <;> cases same
    · exact ⟨_, _, .inl ⟨here, rfl⟩⟩
    · exact ⟨_, _, .inr (.inl ⟨here, rfl⟩)⟩
    · exact ⟨_, _, .inr (.inr ⟨here, rfl⟩)⟩
  · rintro ⟨r, n, ⟨here, rfl⟩ | ⟨here, rfl⟩ | ⟨here, rfl⟩⟩ <;> exact ⟨1, act_at here⟩

theorem waits_iff {o : Nat} {e : Event ι} : R.model.Waits o e ↔
    ∃ r n, (R.At e.1 e.2 (.take r n) ∧ o = full r (n % R.slots r)) ∨ (R.At e.1 e.2 (.reserve r n) ∧ o = empty r (n % R.slots r)) ∨
      R.At e.1 e.2 (.pass r n) ∧ o = meeting r := by
  constructor
  · rintro (⟨p, h⟩ | h) <;> obtain ⟨job, here, same⟩ := at_act h <;> cases job <;> cases same
    · exact ⟨_, _, .inr (.inl ⟨here, rfl⟩)⟩
    · exact ⟨_, _, .inl ⟨here, rfl⟩⟩
    · exact ⟨_, _, .inr (.inr ⟨here, rfl⟩)⟩
  · rintro ⟨r, n, ⟨here, rfl⟩ | ⟨here, rfl⟩ | ⟨here, rfl⟩⟩
    · exact .inl ⟨_, act_at here⟩
    · exact .inl ⟨_, act_at here⟩
    · exact .inr (act_at here)

open Classical in
theorem amount_le {o : Nat} {e : Event ι} : R.model.amount o e = if R.model.Arrives o e then 1 else 0 := by
  split_ifs with h
  · obtain ⟨r, n, ⟨here, rfl⟩ | ⟨here, rfl⟩ | ⟨here, rfl⟩⟩ := arrives_iff.mp h <;> exact amount_arrive (act_at here)
  · by_contra some_
    exact h (arrives_of_amount some_)

theorem Ordered.arrives_phase (O : R.Ordered rank) {o : Nat} {e : Event ι} (h : R.model.Arrives o e) :
    R.plan.num e < R.plan.phases o := by
  obtain ⟨r, n, ⟨here, rfl⟩ | ⟨here, rfl⟩ | ⟨here, rfl⟩⟩ := arrives_iff.mp h
  · rw [(O.phases r n).1, num_at (i := e.1) (k := e.2) here]
    exact O.phase_lt ((O.fill _ _ _).mp here.mem).2
  · rw [(O.phases r n).2, num_at (i := e.1) (k := e.2) here]
    exact O.phase_lt ((O.free _ _ _).mp here.mem).2
  · rw [rounds_eq, num_at (i := e.1) (k := e.2) here]
    exact ((O.meet _ _ _).mp here.mem).2

/-- Every wave of one side arrives once in a phase. -/
theorem Ordered.sum (O : R.Ordered rank) {o phase : Nat} (inside : phase < R.plan.phases o) :
    ∑ e ∈ R.model.events with R.plan.num e = phase, R.model.amount o e = R.model.need o phase := by
  classical
  -- One side, with the job of each wave.
  have count (side : ι → Prop) (job : Job) (some_ : ∃ i, side i) (same : ∀ i, R.side o i ↔ side i)
      (has : ∀ i, job ∈ R.jobs i ↔ side i)
      (arrives : ∀ e : Event ι, R.plan.num e = phase ∧ R.model.Arrives o e ↔ R.At e.1 e.2 job) :
      ∑ e ∈ R.model.events with R.plan.num e = phase, R.model.amount o e = R.model.need o phase := by
    have need : R.model.need o phase = max 1 (Finset.univ.filter side).card := by
      simp only [model, same]
    obtain ⟨i, mem⟩ := some_
    rw [need, Nat.max_eq_right (Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, mem⟩⟩)]
    simp only [amount_le]
    rw [← Finset.sum_filter, Finset.sum_const, show ∀ n : Nat, n • 1 = n from Nat.mul_one, Finset.filter_filter]
    refine Finset.card_bij (fun e _ => e.1) (fun e member => ?_) (fun a first b second same => ?_) fun i member => ?_
    · have := (arrives e).mp (Finset.mem_filter.mp member).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (has _).mp this.mem⟩
    · have one := (arrives a).mp (Finset.mem_filter.mp first).2
      have two := (arrives b).mp (Finset.mem_filter.mp second).2
      rw [← same] at two
      exact Prod.ext same (O.once one two)
    · obtain ⟨k, here⟩ := find ((has i).mpr (Finset.mem_filter.mp member).2)
      exact ⟨(i, k), Finset.mem_filter.mpr ⟨mem_events.mpr here.inside, (arrives (i, k)).mpr here⟩, rfl⟩
  by_cases barrier : o % 3 = 2
  · obtain ⟨b, rfl⟩ : ∃ b, o = meeting b := ⟨o / 3, by unfold meeting; omega⟩
    rw [rounds_eq] at inside
    refine count (R.member · b) (.meet b phase) (O.staffed b (by omega)) (fun i => by simp [side, meeting_mod])
      (fun i => (O.meet i b phase).trans (and_iff_left inside)) fun e => ?_
    constructor
    · rintro ⟨num, arrives⟩
      obtain ⟨r', m, ⟨here, at_⟩ | ⟨here, at_⟩ | ⟨here, at_⟩⟩ := arrives_iff.mp arrives
      · have := (full_ring r' (m % R.slots r')).2
        rw [← at_] at this; omega
      · have := (empty_ring r' (m % R.slots r')).2
        rw [← at_] at this; omega
      · obtain rfl : b = r' := by unfold meeting at at_; omega
        rw [num_at (i := e.1) (k := e.2) here] at num
        change m = phase at num
        rwa [← num]
    · intro here
      exact ⟨num_at (i := e.1) (k := e.2) here, arrives_iff.mpr ⟨b, phase, .inr (.inr ⟨here, rfl⟩)⟩⟩
  obtain ⟨r, slot, ring⟩ : ∃ r slot, Nat.unpair (o / 3) = (r, slot) := ⟨_, _, rfl⟩
  have less : slot < R.slots r := by
    by_contra more
    simp only [plan, ring, more, barrier, ite_false] at inside
    exact Nat.not_lt_zero _ inside
  simp only [plan, ring, less, barrier, ite_true, ite_false] at inside
  -- The item of this slot and phase.
  let n := phase * R.slots r + slot
  have item : n < R.items r := (O.lt_uses less).mp inside
  have rest : n % R.slots r = slot := by
    show (phase * R.slots r + slot) % R.slots r = slot
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt less]
  have turn : n / R.slots r = phase := by
    show (phase * R.slots r + slot) / R.slots r = phase
    rw [Nat.mul_comm, Nat.mul_add_div (O.slots r), Nat.div_eq_of_lt less, Nat.add_zero]
  have only {m : Nat} (a : m % R.slots r = slot) (b : m / R.slots r = phase) : m = n := by
    rw [← Nat.div_add_mod m (R.slots r), a, b, Nat.mul_comm]
  have half : o = 3 * Nat.pair r slot + o % 3 := by
    have := Nat.pair_unpair (o / 3)
    rw [ring] at this
    dsimp only at this
    omega
  obtain ⟨producers, consumers⟩ := O.served r (by omega)
  rcases (by omega : o % 3 = 0 ∨ o % 3 = 1) with even | odd
  · have same : o = full r slot := by rw [half, even]; rfl
    refine count (R.producer · r) (.fill r n) producers (fun i => by simp [side, even, ring])
      (fun i => (O.fill i r n).trans (and_iff_left item)) fun e => ?_
    constructor
    · rintro ⟨num, arrives⟩
      obtain ⟨r', m, ⟨here, at_⟩ | ⟨here, at_⟩ | ⟨here, at_⟩⟩ := arrives_iff.mp arrives
      · have equal := (full_ring r' (m % R.slots r')).1
        rw [← at_, ring] at equal
        obtain ⟨rfl, slot'⟩ := Prod.mk.inj equal
        rw [num_at (i := e.1) (k := e.2) here] at num
        rwa [← only slot'.symm num]
      · have := (empty_ring r' (m % R.slots r')).2
        rw [← at_] at this; omega
      · have := (meeting_mod r').2
        rw [← at_] at this; omega
    · intro here
      exact ⟨(num_at (i := e.1) (k := e.2) here).trans turn, arrives_iff.mpr ⟨r, n, .inl ⟨here, by rw [rest]; exact same⟩⟩⟩
  · have same : o = empty r slot := by rw [half, odd]; rfl
    refine count (R.consumer · r) (.free r n) consumers (fun i => by simp [side, odd, ring])
      (fun i => (O.free i r n).trans (and_iff_left item)) fun e => ?_
    constructor
    · rintro ⟨num, arrives⟩
      obtain ⟨r', m, ⟨here, at_⟩ | ⟨here, at_⟩ | ⟨here, at_⟩⟩ := arrives_iff.mp arrives
      · have := (full_ring r' (m % R.slots r')).2
        rw [← at_] at this; omega
      · have equal := (empty_ring r' (m % R.slots r')).1
        rw [← at_, ring] at equal
        obtain ⟨rfl, slot'⟩ := Prod.mk.inj equal
        rw [num_at (i := e.1) (k := e.2) here] at num
        rwa [← only slot'.symm num]
      · have := (meeting_mod r').2
        rw [← at_] at this; omega
    · intro here
      exact ⟨(num_at (i := e.1) (k := e.2) here).trans turn,
        arrives_iff.mpr ⟨r, n, .inr (.inl ⟨here, by rw [rest]; exact same⟩)⟩⟩

/-- Items with one slot and phases that follow each other. -/
theorem Ordered.next_item (_ : R.Ordered rank) {r r' n m : Nat}
    (slot : (r, n % R.slots r) = (r', m % R.slots r')) (phase : m / R.slots r' = n / R.slots r + 1) :
    r' = r ∧ m = n + R.slots r := by
  obtain ⟨rfl, same⟩ := Prod.mk.inj slot
  refine ⟨rfl, ?_⟩
  rw [← Nat.div_add_mod m (R.slots r), ← Nat.div_add_mod n (R.slots r), phase, same]
  ring

theorem Ordered.scheduled (O : R.Ordered rank) : R.model.Scheduled R.plan where
  need _ _ := Nat.lt_of_lt_of_le Nat.one_pos (Nat.le_max_left _ _)
  arrives o e h := ⟨by rw [amount_le, ite_eq_left h]; exact Nat.one_pos, (O.arrives_phase h).le⟩
  exact o phase inside := O.sum inside
  rest o := by
    rw [Finset.sum_eq_zero fun e member => ?_]
    · exact Nat.lt_of_lt_of_le Nat.one_pos (Nat.le_max_left _ _)
    · rw [amount_le, ite_eq_right fun h => ?_]
      have := O.arrives_phase h
      have := (Finset.mem_filter.mp member).2
      omega
  enough o w h := by
    obtain ⟨r, n, ⟨here, rfl⟩ | ⟨here, rfl⟩ | ⟨here, rfl⟩⟩ := waits_iff.mp h
    · rw [(O.phases r n).1, num_at (i := w.1) (k := w.2) here]
      exact O.phase_lt ((O.take _ _ _).mp here.mem).2
    · rw [(O.phases r n).2, num_at (i := w.1) (k := w.2) here]
      exact (Nat.sub_le _ _).trans_lt (O.phase_lt ((O.reserve _ _ _).mp here.mem).2.2)
    · rw [rounds_eq, num_at (i := w.1) (k := w.2) here]
      exact ((O.pass _ _ _).mp here.mem).2
  early o a b first second next := by
    obtain ⟨r, n, ⟨here, rfl⟩ | ⟨here, rfl⟩ | ⟨here, rfl⟩⟩ := arrives_iff.mp first <;>
      obtain ⟨r', m, ⟨there, same⟩ | ⟨there, same⟩ | ⟨there, same⟩⟩ := arrives_iff.mp second <;>
      rw [num_at (i := a.1) (k := a.2) here, num_at (i := b.1) (k := b.2) there] at next <;>
      have kind := congrArg (· % 3) same <;>
      simp only [(full_ring _ _).2, (empty_ring _ _).2, (meeting_mod _).2] at kind <;> try omega
    · have slot := (full_ring r (n % R.slots r)).1.symm.trans (same ▸ (full_ring r' (m % R.slots r')).1)
      obtain ⟨rfl, rfl⟩ := O.next_item slot next
      exact O.fill_fill here there
    · have slot := (empty_ring r (n % R.slots r)).1.symm.trans (same ▸ (empty_ring r' (m % R.slots r')).1)
      obtain ⟨rfl, rfl⟩ := O.next_item slot next
      -- The slot is filled again in between.
      obtain ⟨consumer, inside⟩ := (O.free _ r' _).mp there.mem
      obtain ⟨⟨p, producer⟩, -⟩ := O.served r' (by omega)
      obtain ⟨v, reserve⟩ := find ((O.reserve p r' _).mpr ⟨producer, by omega, inside⟩)
      obtain ⟨f, fill⟩ := find ((O.fill p r' _).mpr ⟨producer, inside⟩)
      obtain ⟨t, take⟩ := find ((O.take b.1 r' _).mpr ⟨consumer, inside⟩)
      exact .head (O.free_reserve here reserve) ((O.within reserve fill (O.filling p r' _ producer (by omega) inside)).trans
        (.head (fill_take fill take) (O.within take there (O.usage b.1 r' _ consumer inside))))
    · obtain rfl : r = r' := by unfold meeting at same; omega
      obtain rfl : m = n + 1 := next
      obtain ⟨member, inside⟩ := (O.meet _ r _).mp there.mem
      obtain ⟨v, pass⟩ := find ((O.pass b.1 r n).mpr ⟨member, by omega⟩)
      exact .head (.phase ⟨1, act_at here⟩ (.inr (act_at pass)) (by rw [num_at (i := a.1) (k := a.2) here, num_at pass]; rfl))
        (O.within pass there (O.following b.1 r n member inside))
  lapping o w h more := by
    obtain ⟨r, n, ⟨here, rfl⟩ | ⟨here, rfl⟩ | ⟨here, rfl⟩⟩ := waits_iff.mp h <;> rw [num_at (i := w.1) (k := w.2) here] at more ⊢
    · obtain ⟨consumer, inside⟩ := (O.take _ r n).mp here.mem
      have positive := O.slots r
      have later : n + R.slots r < R.items r := by
        rw [(O.phases r n).1] at more
        have := (O.lt_uses (Nat.mod_lt n positive)).mp more
        have split := Nat.div_add_mod n (R.slots r)
        change (n / R.slots r + 1) * R.slots r + n % R.slots r < R.items r at this
        rw [Nat.add_mul, Nat.mul_comm (n / R.slots r)] at this
        omega
      obtain ⟨⟨p, producer⟩, -⟩ := O.served r (by omega)
      obtain ⟨f, fill⟩ := find ((O.fill p r _).mpr ⟨producer, later⟩)
      obtain ⟨v, reserve⟩ := find ((O.reserve p r _).mpr ⟨producer, by omega, later⟩)
      obtain ⟨g, free⟩ := find ((O.free w.1 r n).mpr ⟨consumer, inside⟩)
      refine ⟨(p, f), arrives_iff.mpr ⟨r, _, .inl ⟨fill, by rw [Nat.add_mod_right]⟩⟩, ?_, ?_⟩
      · rw [num_at fill, phase, phase, Nat.add_div_right _ positive]
      · exact (O.within here free (O.usage _ r n consumer inside)).trans (.head (O.free_reserve free reserve)
          (O.within reserve fill (O.filling p r _ producer (by omega) later)))
    · obtain ⟨producer, low, inside⟩ := (O.reserve _ r n).mp here.mem
      have positive := O.slots r
      have some_ : 0 < n / R.slots r := Nat.div_pos low positive
      obtain ⟨-, c, consumer⟩ := O.served r (by omega)
      obtain ⟨f, fill⟩ := find ((O.fill w.1 r n).mpr ⟨producer, inside⟩)
      obtain ⟨t, take⟩ := find ((O.take c r n).mpr ⟨consumer, inside⟩)
      obtain ⟨g, free⟩ := find ((O.free c r n).mpr ⟨consumer, inside⟩)
      refine ⟨(c, g), arrives_iff.mpr ⟨r, n, .inr (.inl ⟨free, rfl⟩)⟩, ?_, ?_⟩
      · rw [num_at free, phase, phase]; omega
      · exact (O.within here fill (O.filling _ r n producer low inside)).trans (.head (fill_take fill take)
          (O.within take free (O.usage c r n consumer inside)))
    · rw [rounds_eq] at more
      obtain ⟨member, -⟩ := (O.pass _ r n).mp here.mem
      obtain ⟨f, next⟩ := find ((O.meet w.1 r (n + 1)).mpr ⟨member, more⟩)
      exact ⟨(w.1, f), arrives_iff.mpr ⟨r, n + 1, .inr (.inr ⟨next, rfl⟩)⟩, by rw [num_at next]; rfl,
        O.within here next (O.following _ r n member more)⟩
  acyclic := by
    refine ⟨fun e => ((R.jobs e.1)[e.2]?.map (rank e.1)).getD 0, fun a b edge => ?_⟩
    have at_ {e : Event ι} {job : Job} (here : R.At e.1 e.2 job) :
        ((R.jobs e.1)[e.2]?.map (rank e.1)).getD 0 = rank e.1 job := by rw [here]; rfl
    show ((R.jobs a.1)[a.2]?.map (rank a.1)).getD 0 < ((R.jobs b.1)[b.2]?.map (rank b.1)).getD 0
    cases edge with
    | @next i k inside =>
      have inside' : k + 1 < (R.jobs i).length := by
        have : (R.model.prog i).length = (R.jobs i).length := List.length_map ..
        omega
      rw [at_ (e := (i, k)) (List.getElem?_eq_getElem (Nat.lt_of_succ_lt inside')), at_ (e := (i, k + 1)) (List.getElem?_eq_getElem inside')]
      exact List.pairwise_iff_getElem.mp (O.increasing i) k (k + 1) _ _ (Nat.lt_succ_self k)
    | @phase _ _ o arrives waits num =>
      obtain ⟨r, n, ⟨here, rfl⟩ | ⟨here, rfl⟩ | ⟨here, rfl⟩⟩ := arrives_iff.mp arrives <;>
        obtain ⟨r', m, ⟨there, same⟩ | ⟨there, same⟩ | ⟨there, same⟩⟩ := waits_iff.mp waits <;>
        rw [num_at (i := a.1) (k := a.2) here, num_at (i := b.1) (k := b.2) there] at num <;> rw [at_ here, at_ there] <;>
        have kind := congrArg (· % 3) same <;>
        simp only [(full_ring _ _).2, (empty_ring _ _).2, (meeting_mod _).2] at kind <;> try omega
      · have slot := (full_ring r (n % R.slots r)).1.symm.trans (same ▸ (full_ring r' (m % R.slots r')).1)
        obtain ⟨rfl, slot⟩ := Prod.mk.inj slot
        obtain rfl : n = m := by
          change n / R.slots r = m / R.slots r at num
          rw [← Nat.div_add_mod n (R.slots r), ← Nat.div_add_mod m (R.slots r), num, slot]
        exact O.passed _ _ r n ((O.fill _ _ _).mp here.mem).1 ((O.take _ _ _).mp there.mem).1 ((O.fill _ _ _).mp here.mem).2
      · obtain ⟨producer, low, inside⟩ := (O.reserve _ r' m).mp there.mem
        have some_ : 0 < m / R.slots r' := Nat.div_pos low (O.slots r')
        change n / R.slots r = m / R.slots r' - 1 at num
        have slot := (empty_ring r (n % R.slots r)).1.symm.trans (same ▸ (empty_ring r' (m % R.slots r')).1)
        obtain ⟨rfl, rfl⟩ := O.next_item slot (by omega)
        exact O.again _ _ r' n ((O.free _ _ _).mp here.mem).1 producer inside
      · obtain rfl : r = r' := by unfold meeting at same; omega
        obtain rfl : n = m := num
        obtain ⟨member, inside⟩ := (O.meet _ r n).mp here.mem
        exact O.together _ _ r n member ((O.pass _ r n).mp there.mem).1 inside
  parity i k o p h := by
    obtain ⟨job, here, same⟩ := at_act h
    rw [num_at here]
    cases job with
    | fill | free | meet | pass => cases same
    | take r n =>
      cases same
      obtain ⟨consumer, inside⟩ := (O.take i r n).mp here.mem
      have positive := O.slots r
      refine ⟨Nat.mod_mod _ _, ?_⟩
      by_cases first : n / R.slots r = 0
      · exact .inl first
      right
      obtain ⟨m, rfl⟩ : ∃ m, n = m + R.slots r := ⟨n - R.slots r, by
        have := (Nat.div_pos_iff.mp (Nat.pos_of_ne_zero first)).2; omega⟩
      obtain ⟨t, take⟩ := find ((O.take i r m).mpr ⟨consumer, by omega⟩)
      obtain ⟨⟨q, producer⟩, -⟩ := O.served r (by omega)
      refine ⟨(i, t), waits_iff.mpr ⟨r, m, .inl ⟨take, by rw [Nat.add_mod_right]⟩⟩, ?_, t, O.place take here ?_, .inl rfl⟩
      · rw [num_at take, phase, phase, Nat.add_div_right _ positive]
      · exact (O.usage i r m consumer (by omega)).trans ((O.again i q r m consumer producer inside).trans
          ((O.filling q r _ producer (by omega) inside).trans (O.passed q i r _ producer consumer inside)))
    | reserve r n =>
      cases same
      obtain ⟨producer, low, inside⟩ := (O.reserve i r n).mp here.mem
      have positive := O.slots r
      refine ⟨Nat.mod_mod _ _, ?_⟩
      by_cases first : n / R.slots r - 1 = 0
      · exact .inl first
      right
      have twice : 2 * R.slots r ≤ n := (Nat.le_div_iff_mul_le positive).mp (by omega)
      obtain ⟨m, rfl⟩ : ∃ m, n = m + R.slots r := ⟨n - R.slots r, by omega⟩
      obtain ⟨v, reserve⟩ := find ((O.reserve i r m).mpr ⟨producer, by omega, by omega⟩)
      obtain ⟨-, c, consumer⟩ := O.served r (by omega)
      refine ⟨(i, v), waits_iff.mpr ⟨r, m, .inr (.inl ⟨reserve, by rw [Nat.add_mod_right]⟩)⟩, ?_, v, O.place reserve here ?_, .inl rfl⟩
      · rw [num_at reserve, phase, phase, Nat.add_div_right _ positive]; omega
      · exact (O.filling i r m producer (by omega) (by omega)).trans ((O.passed i c r m producer consumer (by omega)).trans
          ((O.usage c r m consumer (by omega)).trans (O.again c i r m consumer producer inside)))
  round i k o h := by
    obtain ⟨job, here, same⟩ := at_act h
    cases job with
    | reserve | fill | take | free | meet => cases same
    | pass b n =>
      cases same
      obtain ⟨before, rfl, arrive⟩ := O.pair i k b n here
      exact ⟨before, rfl, ⟨1, act_at arrive⟩, by rw [num_at arrive, num_at here]; rfl⟩

theorem rings_numbered_expected : RingsNumberedExpected := by
  intro ι _ _ R rank O i k o p h
  refine ⟨(O.scheduled.parity i k o p h).1, ?_⟩
  obtain ⟨job, here, same⟩ := at_act h
  rw [num_at here]
  cases job with
  | fill | free | meet | pass => cases same
  | take r n =>
    cases same
    obtain ⟨consumer, inside⟩ := (O.take i r n).mp here.mem
    have positive := O.slots r
    by_cases first : n / R.slots r = 0
    · exact .inl first
    obtain ⟨m, rfl⟩ : ∃ m, n = m + R.slots r := ⟨n - R.slots r, by have := (Nat.div_pos_iff.mp (Nat.pos_of_ne_zero first)).2; omega⟩
    obtain ⟨t, take⟩ := find ((O.take i r m).mpr ⟨consumer, by omega⟩)
    obtain ⟨⟨q, producer⟩, -⟩ := O.served r (by omega)
    refine .inr ⟨t, O.place take here ?_, m / R.slots r % 2, by rw [act_at take]; simp only [act, Nat.add_mod_right], ?_⟩
    · exact (O.usage i r m consumer (by omega)).trans ((O.again i q r m consumer producer inside).trans
        ((O.filling q r _ producer (by omega) inside).trans (O.passed q i r _ producer consumer inside)))
    · rw [num_at take, phase, phase, Nat.add_div_right _ positive]
  | reserve r n =>
    cases same
    obtain ⟨producer, low, inside⟩ := (O.reserve i r n).mp here.mem
    have positive := O.slots r
    by_cases first : n / R.slots r - 1 = 0
    · exact .inl first
    have twice : 2 * R.slots r ≤ n := (Nat.le_div_iff_mul_le positive).mp (by omega)
    obtain ⟨m, rfl⟩ : ∃ m, n = m + R.slots r := ⟨n - R.slots r, by omega⟩
    obtain ⟨v, reserve⟩ := find ((O.reserve i r m).mpr ⟨producer, by omega, by omega⟩)
    obtain ⟨-, c, consumer⟩ := O.served r (by omega)
    refine .inr ⟨v, O.place reserve here ?_, (m / R.slots r - 1) % 2, by rw [act_at reserve]; simp only [act, Nat.add_mod_right], ?_⟩
    · exact (O.filling i r m producer (by omega) (by omega)).trans ((O.passed i c r m producer consumer (by omega)).trans
        ((O.usage c r m consumer (by omega)).trans (O.again c i r m consumer producer inside)))
    · rw [num_at reserve, phase, phase, Nat.add_div_right _ positive]; omega

end AMDGPU.Pipeline.Rings

namespace AMDGPU.Pipeline

theorem rings_expected : RingsExpected := fun _ _ _ _ _ O => O.scheduled

theorem slots_expected : SlotsExpected := by
  intro ι _ _ R rank O p c r n m a b slot
  have positive := O.slots r
  constructor
  · intro le fill take
    obtain ⟨turns, split⟩ := (Nat.modEq_iff_dvd' le).mp slot
    refine O.fill_later turns fill ?_
    rwa [show n + turns * R.slots r = m by rw [Nat.mul_comm, ← split]; omega]
  · intro less free reserve
    obtain ⟨turns, split⟩ := (Nat.modEq_iff_dvd' less.le).mp slot.symm
    cases turns with
    | zero => omega
    | succ turns =>
      refine O.free_later turns free ?_
      rwa [show m + (turns + 1) * R.slots r = n by rw [Nat.mul_comm, ← split]; omega]

end AMDGPU.Pipeline
