import AMDGPU.Reconstruct.PipelineCheck
import AMDGPU.Reconstruct.PipelinePeriodSpec

/-! Proofs of the statements in `PipelinePeriodSpec`. -/

namespace AMDGPU.Pipeline

open Listing

/-! ### Lists put together from pieces -/

theorem pieces_get {α : Type} (F : Nat → List α) (r : α) : ∀ (size first k : Nat),
    ((List.range' first size).flatMap F)[k]? = some r ↔
      ∃ j idx, j < size ∧ (F (first + j))[idx]? = some r ∧ k = ((List.range' first j).flatMap F).length + idx
  | 0, first, k => by simp
  | size + 1, first, k => by
    rw [List.range'_succ, List.flatMap_cons, List.getElem?_append]
    split
    · rename_i low
      constructor
      · exact fun h => ⟨0, k, Nat.succ_pos _, h, by simp⟩
      · rintro ⟨j, idx, -, h, rfl⟩
        cases j with
        | zero => simpa using h
        | succ j =>
          rw [List.range'_succ, List.flatMap_cons, List.length_append] at low
          omega
    · rename_i high
      rw [pieces_get F r size (first + 1)]
      constructor
      · rintro ⟨j, idx, low, h, same⟩
        refine ⟨j + 1, idx, Nat.succ_lt_succ low, by rwa [Nat.add_right_comm] at h, ?_⟩
        rw [List.range'_succ, List.flatMap_cons, List.length_append]
        omega
      · rintro ⟨j, idx, low, h, rfl⟩
        cases j with
        | zero => exact absurd (by simpa using (List.getElem?_eq_some_iff.1 h).1) high
        | succ j =>
          refine ⟨j, idx, Nat.lt_of_succ_lt_succ low, by rwa [Nat.add_right_comm], ?_⟩
          rw [List.range'_succ, List.flatMap_cons, List.length_append]
          omega

theorem pieces_add {α : Type} (F : Nat → List α) (first a b : Nat) : (List.range' first (a + b)).flatMap F =
    (List.range' first a).flatMap F ++ (List.range' (first + a) b).flatMap F := by
  rw [← List.flatMap_append]
  congr 1
  have := List.range'_append (s := first) (m := a) (n := b) (step := 1)
  rw [Nat.one_mul] at this
  exact this.symm

theorem pieces_mono {α : Type} (F : Nat → List α) (first : Nat) {a b : Nat} (le : a ≤ b) :
    ((List.range' first a).flatMap F).length ≤ ((List.range' first b).flatMap F).length := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [pieces_add, List.length_append]
  exact Nat.le_add_right _ _

/-! ### Actions by wave and place -/

namespace Listing

variable (L : Listing)

def row (e : Nat × Nat) : Option (Act × Nat) := L.waves[e.1]?.bind (·[e.2]?)

/-- `Model.Edge` without the type of waves. -/
def Hop (a b : Nat × Nat) : Prop :=
  (b = (a.1, a.2 + 1) ∧ (L.row b).isSome) ∨
    ∃ o amount n w, L.row a = some (.arrive o amount, n) ∧ L.row b = some (w, n) ∧ waitsFor w = some o

def Led : Nat × Nat → Nat × Nat → Prop := Relation.TransGen L.Hop

variable {L}

theorem row_of_act {i : Fin L.waves.length} {k : Nat} {a : Act} (h : L.model.act (i, k) = some a) :
    L.row (i.val, k) = some (a, L.plan.num (i, k)) := by
  obtain ⟨wave, here, there⟩ := mem_rows.1 (event_rows h)
  exact Option.bind_eq_some_iff.2 ⟨wave, here, there⟩

theorem act_of_row {e : Nat × Nat} {a : Act} {n : Nat} (h : L.row e = some (a, n)) :
    ∃ i : Fin L.waves.length, e.1 = i ∧ L.model.act (i, e.2) = some a ∧ L.plan.num (i, e.2) = n := by
  obtain ⟨wave, here, there⟩ := Option.bind_eq_some_iff.1 h
  exact rows_event (r := (e, a, n)) (mem_rows.2 ⟨wave, here, there⟩)

theorem hop_edge {a b : Event (Fin L.waves.length)} : L.Hop (a.1.val, a.2) (b.1.val, b.2) ↔ L.model.Edge L.plan a b := by
  obtain ⟨i, k⟩ := a
  obtain ⟨j, l⟩ := b
  constructor
  · rintro (⟨same, some_⟩ | ⟨o, amount, n, w, first, second, waits⟩)
    · obtain ⟨r, get⟩ := Option.isSome_iff_exists.1 some_
      obtain ⟨j', here, act, _⟩ := act_of_row (a := r.1) (n := r.2) get
      obtain rfl : j = j' := Fin.ext here
      simp only [Prod.mk.injEq] at same
      obtain rfl : j = i := Fin.ext same.1
      obtain rfl := same.2
      exact .next (Model.act_lt act)
    · obtain ⟨i', here, act, num⟩ := act_of_row first
      obtain rfl : i = i' := Fin.ext here
      obtain ⟨j', here, act', num'⟩ := act_of_row second
      obtain rfl : j = j' := Fin.ext here
      exact .phase ⟨_, act⟩ ((waitsFor_iff act' o).1 waits) (num.trans num'.symm)
  · intro h
    obtain ⟨_, known⟩ : ∃ a, L.model.act (j, l) = some a := ⟨_, List.getElem?_eq_getElem (Model.mem_events.1 h.valid.2)⟩
    rcases h.elim with step | ⟨o, ⟨amount, arrive⟩, wait, same⟩
    · obtain ⟨_, _, first, second⟩ := step
      cases first
      cases second
      exact .inl ⟨rfl, by simp [row_of_act known]⟩
    · refine .inr ⟨o, amount, _, _, row_of_act arrive, by rw [same]; exact row_of_act known, (waitsFor_iff known o).2 wait⟩

theorem Hop.known {a b : Nat × Nat} (h : L.Hop a b) : (∃ r, L.row a = some r) ∧ ∃ r, L.row b = some r := by
  rcases h with ⟨rfl, some_⟩ | ⟨o, amount, n, w, first, second, _⟩
  · obtain ⟨r, get⟩ := Option.isSome_iff_exists.1 some_
    refine ⟨?_, r, get⟩
    obtain ⟨wave, here, there⟩ := Option.bind_eq_some_iff.1 get
    have low := (List.getElem?_eq_some_iff.1 there).1
    exact ⟨_, Option.bind_eq_some_iff.2 ⟨wave, here, List.getElem?_eq_getElem (show a.2 < wave.length by omega)⟩⟩
  · exact ⟨⟨_, first⟩, _, second⟩

theorem led_before {a b : Event (Fin L.waves.length)} : L.Led (a.1.val, a.2) (b.1.val, b.2) ↔ L.model.Before L.plan a b := by
  constructor
  · intro path
    have back : ∀ c, L.Led (a.1.val, a.2) c → ∀ b : Event (Fin L.waves.length), c = (b.1.val, b.2) → L.model.Before L.plan a b := by
      intro c path
      induction path with
      | single h => rintro b rfl; exact .single (hop_edge.1 h)
      | tail _ h ih =>
        rintro b rfl
        obtain ⟨⟨r, get⟩, _⟩ := h.known
        obtain ⟨i, here, _⟩ := act_of_row (a := r.1) (n := r.2) get
        exact (ih (i, _) (Prod.ext here rfl)).tail ((hop_edge (a := (i, _)) (b := b)).1 (by rw [← here]; exact h))
    exact back _ path b rfl
  · intro path
    induction path with
    | single h => exact .single (hop_edge.2 h)
    | tail _ h ih => exact ih.tail (hop_edge.2 h)

theorem before_led {a b : Nat × Nat} {r s : Act × Nat} (ha : L.row a = some r) (hb : L.row b = some s) :
    L.before L.sets a b = true ↔ L.Led a b := by
  obtain ⟨i, here, act, _⟩ := act_of_row (a := r.1) (n := r.2) ha
  obtain ⟨j, here', act', _⟩ := act_of_row (a := s.1) (n := s.2) hb
  have := (before_act act act').trans led_before.symm
  rwa [← here, ← here'] at this

/-- The conditions of a plan, by wave and place. -/
structure Ready (L : Listing) : Prop where
  need : L.need.all (0 < ·) = true
  exact : ∀ o, ∀ phase < L.phases.getD o 0, L.arrivals o phase = L.need.getD o 1
  rest : ∀ o, L.arrivals o (L.phases.getD o 0) < L.need.getD o 1
  arrives : ∀ e o amount n, L.row e = some (.arrive o amount, n) → 0 < amount ∧ n ≤ L.phases.getD o 0
  enough : ∀ e o w n, L.row e = some (w, n) → waitsFor w = some o → n < L.phases.getD o 0
  early : ∀ e e' o a b n, L.row e = some (a, n) → arrivesAt a = some o → L.row e' = some (b, n + 1) → arrivesAt b = some o → L.Led e e'
  lapping : ∀ e o w n, L.row e = some (w, n) → waitsFor w = some o → n + 1 < L.phases.getD o 0 →
    ∃ e' a, L.row e' = some (a, n + 1) ∧ arrivesAt a = some o ∧ L.Led e e'
  loose : ∀ e, ¬L.Led e e
  parity : ∀ e o p n, L.row e = some (.parity o p, n) → p % 2 = n % 2 ∧
    (n = 0 ∨ ∃ e' w n', L.row e' = some (w, n') ∧ waitsFor w = some o ∧ n ≤ n' + 1 ∧
      ∃ earlier < e.2, e' = (e.1, earlier) ∨ L.Led e' (e.1, earlier))
  round : ∀ e o n, L.row e = some (.round o, n) → ∃ k a, e.2 = k + 1 ∧ L.row (e.1, k) = some (a, n) ∧ arrivesAt a = some o

theorem Ready.scheduled (h : L.Ready) : L.model.Scheduled L.plan := by
  have row_ {e : Event (Fin L.waves.length)} {a} (act : L.model.act e = some a) : L.row (e.1.val, e.2) = some (a, L.plan.num e) := row_of_act act
  have waits_ {o} {e : Event (Fin L.waves.length)} (w : L.model.Waits o e) : ∃ a, L.row (e.1.val, e.2) = some (a, L.plan.num e) ∧ waitsFor a = some o :=
    w.elim (fun ⟨_, act⟩ => ⟨_, row_ act, rfl⟩) fun act => ⟨_, row_ act, rfl⟩
  refine ⟨need_pos_iff.1 h.need, ?_, ?_, ?_, ?_, ?_, ?_, acyclic_iff.2 fun e _ loop => h.loose _ (led_before.2 loop), ?_, ?_⟩
  · rintro o e ⟨amount, act⟩
    rw [Model.amount_arrive act]
    exact h.arrives _ _ _ _ (row_ act)
  · exact fun o phase low => (arrivals_eq o phase).symm.trans (h.exact o phase low)
  · exact fun o => lt_of_eq_of_lt (arrivals_eq o _).symm (h.rest o)
  · intro o e w
    obtain ⟨a, get, for_⟩ := waits_ w
    exact h.enough _ _ _ _ get for_
  · rintro o a b ⟨_, act⟩ ⟨_, act'⟩ next
    exact led_before.1 (h.early _ _ o _ _ _ (row_ act) rfl (by rw [← next]; exact row_ act') rfl)
  · intro o e w low
    obtain ⟨a, get, for_⟩ := waits_ w
    obtain ⟨e', b, get', for', path⟩ := h.lapping _ _ _ _ get for_ low
    obtain ⟨j, here, act, num⟩ := act_of_row get'
    exact ⟨(j, e'.2), (arrivesAt_iff act o).1 for', num, led_before.1 (by rw [← here]; exact path)⟩
  · intro i k o p act
    obtain ⟨same, rest⟩ := h.parity _ _ _ _ (row_of_act act)
    refine ⟨same, rest.imp id ?_⟩
    rintro ⟨e', w, n', get, for_, le, earlier, low, path⟩
    obtain ⟨j, here, act', num⟩ := act_of_row get
    refine ⟨(j, e'.2), (waitsFor_iff act' o).1 for_, by rw [num]; exact le, earlier, low, path.imp ?_ ?_⟩
    · intro same
      rw [same] at here ⊢
      exact Prod.ext (Fin.ext here.symm) rfl
    · intro path
      exact (led_before (a := (j, e'.2)) (b := (i, earlier))).1 (by rw [← here]; exact path)
  · intro i k o act
    obtain ⟨k', a, same, get, for_⟩ := h.round _ _ _ (row_of_act act)
    obtain ⟨j, here, act', num⟩ := act_of_row get
    obtain rfl : i = j := Fin.ext here
    exact ⟨k', same, (arrivesAt_iff act' o).1 for_, num⟩

/-- What the plan of a listing says about one action. -/
theorem arrive_bounds (h : L.model.Scheduled L.plan) {e : Nat × Nat} {o amount n : Nat} (get : L.row e = some (.arrive o amount, n)) :
    0 < amount ∧ n ≤ L.phases.getD o 0 := by
  obtain ⟨i, _, act, num⟩ := act_of_row get
  have := h.arrives o _ ⟨_, act⟩
  rw [Model.amount_arrive act, num] at this
  exact this

theorem wait_bound (h : L.model.Scheduled L.plan) {e : Nat × Nat} {o n : Nat} {w : Act} (get : L.row e = some (w, n)) (for_ : waitsFor w = some o) :
    n < L.phases.getD o 0 := by
  obtain ⟨i, _, act, num⟩ := act_of_row get
  have := h.enough o _ ((waitsFor_iff act o).1 for_)
  rwa [num] at this

end Listing

theorem counter_arrives {a : Act} {o : Nat} (h : arrivesAt a = some o) : a.counter = o ∧ ∃ amount, a = .arrive o amount := by
  cases a <;> simp_all [arrivesAt, Act.counter]

theorem counter_waits {a : Act} {o : Nat} (h : waitsFor a = some o) : a.counter = o := by
  cases a <;> simp_all [waitsFor, Act.counter]

namespace Period

variable {P : Period}

/-! ### The pieces of a run -/

/-- The action is in piece `s` of the part. -/
def Tagged (P : Period) (turns first size s : Nat) (e : Nat × Nat) (r : Act × Nat) : Prop :=
  ∃ v j idx, P.waves[e.1]? = some v ∧ j < size ∧ s = first + j ∧ (P.chunk v turns s)[idx]? = some r ∧
    e.2 = ((List.range' first j).flatMap (P.chunk v turns)).length + idx

theorem row_tagged {turns first size : Nat} {e : Nat × Nat} {r : Act × Nat} :
    (P.part turns first size).row e = some r ↔ ∃ s, P.Tagged turns first size s e r := by
  simp only [Listing.row, part, List.getElem?_map, Option.bind_eq_some_iff, Option.map_eq_some_iff, Tagged]
  constructor
  · rintro ⟨_, ⟨v, known, rfl⟩, get⟩
    obtain ⟨j, idx, low, h, same⟩ := (pieces_get ..).1 get
    exact ⟨_, v, j, idx, known, low, rfl, h, same⟩
  · rintro ⟨_, v, j, idx, known, low, rfl, h, same⟩
    exact ⟨_, ⟨v, known, rfl⟩, (pieces_get ..).2 ⟨j, idx, low, h, same⟩⟩

theorem mem_spots {turns first size : Nat} {r : Spot} : r ∈ P.spots turns first size ↔ P.Tagged turns first size r.piece r.at_ (r.act, r.num) := by
  obtain ⟨s, ⟨i, k⟩, a, n⟩ := r
  simp only [spots, List.mem_flatMap, List.mem_map, List.mem_range, Prod.exists, List.mem_zipIdx_iff_getElem?, Spot.mk.injEq, Prod.mk.injEq, Tagged]
  constructor
  · rintro ⟨v, _, known, j, low, _, _, idx, get, rfl, ⟨rfl, rfl⟩, rfl, rfl⟩
    exact ⟨v, j, idx, known, low, rfl, get, rfl⟩
  · rintro ⟨v, j, idx, known, low, rfl, get, rfl⟩
    exact ⟨v, i, known, j, low, a, n, idx, get, rfl, ⟨rfl, rfl⟩, rfl, rfl⟩

theorem Tagged.range {turns first size s : Nat} {e : Nat × Nat} {r : Act × Nat} (h : P.Tagged turns first size s e r) : first ≤ s ∧ s < first + size := by
  obtain ⟨_, j, _, _, low, rfl, _⟩ := h; omega

/-- Later places are in later pieces. -/
theorem Tagged.mono {turns first size s s' i k k' : Nat} {r r' : Act × Nat} (h : P.Tagged turns first size s (i, k) r)
    (h' : P.Tagged turns first size s' (i, k') r') (le : k ≤ k') : s ≤ s' := by
  obtain ⟨v, j, idx, known, _, rfl, _, same⟩ := h
  obtain ⟨v', j', idx', known', _, rfl, get, same'⟩ := h'
  obtain rfl : v = v' := Option.some.inj (known.symm.trans known')
  by_contra later
  have low := (List.getElem?_eq_some_iff.1 get).1
  have := pieces_mono (P.chunk v turns) first (show j' + 1 ≤ j by omega)
  rw [pieces_add, List.length_append] at this
  simp only [List.range'_one, List.flatMap_singleton] at this
  simp only at same same'
  omega

/-- The part of a shorter run is in the longer run, `t` turns later. -/
structure Inside (P : Period) (turns first size t long : Nat) : Prop where
  room : first + t + size ≤ long + 2
  same : ∀ v, ∀ j < size, P.chunk v long (first + t + j) = P.shift t (P.chunk v turns (first + j))

/-- How many actions wave `i` has done before the part. -/
def offset (P : Period) (first t long i : Nat) : Nat :=
  match P.waves[i]? with
  | some v => ((List.range' 0 (first + t)).flatMap (P.chunk v long)).length
  | none => 0

def up (P : Period) (first t long : Nat) (e : Nat × Nat) : Nat × Nat := (e.1, P.offset first t long e.1 + e.2)

theorem shift_get {t idx : Nat} {rows : Rows} {a : Act} {n : Nat} :
    (P.shift t rows)[idx]? = some (a, n) ↔ ∃ m, rows[idx]? = some (a, m) ∧ n = m + P.pace a.counter * t := by
  simp only [shift, List.getElem?_map, Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨_, m, get, rfl, rfl⟩; exact ⟨m, get, rfl⟩
  · rintro ⟨m, get, rfl⟩; exact ⟨a, m, get, rfl, rfl⟩

variable {turns first size t long : Nat}

theorem Inside.pieces (h : P.Inside turns first size t long) (v : Track) : ∀ j ≤ size,
    ((List.range' (first + t) j).flatMap (P.chunk v long)).length = ((List.range' first j).flatMap (P.chunk v turns)).length := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    intro le
    rw [pieces_add, pieces_add, List.length_append, List.length_append, ih (by omega)]
    simp only [List.range'_one, List.flatMap_singleton, h.same v j (by omega), shift, List.length_map]

theorem Inside.into (h : P.Inside turns first size t long) {s : Nat} {e : Nat × Nat} {a : Act} {n : Nat}
    (tag : P.Tagged turns first size s e (a, n)) : P.Tagged long 0 (long + 2) (s + t) (P.up first t long e) (a, n + P.pace a.counter * t) := by
  obtain ⟨v, j, idx, known, low, rfl, get, same⟩ := tag
  have := h.room
  refine ⟨v, first + t + j, idx, known, by omega, by omega, ?_, ?_⟩
  · rw [show first + j + t = first + t + j by omega, h.same v j low]
    exact shift_get.2 ⟨n, get, rfl⟩
  · simp only [up, offset, known, same]
    rw [pieces_add _ 0 (first + t) j, List.length_append, Nat.zero_add, h.pieces v j (by omega), Nat.add_assoc]

theorem Inside.back (h : P.Inside turns first size t long) {s : Nat} {e : Nat × Nat} {a : Act} {n : Nat}
    (tag : P.Tagged long 0 (long + 2) s e (a, n)) (low : first + t ≤ s) (high : s < first + t + size) :
    ∃ e' m, e = P.up first t long e' ∧ n = m + P.pace a.counter * t ∧ P.Tagged turns first size (s - t) e' (a, m) := by
  obtain ⟨v, j, idx, known, _, rfl, get, same⟩ := tag
  rw [Nat.zero_add] at get low high ⊢
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le low
  have small : j < size := by omega
  rw [h.same v j small] at get
  obtain ⟨m, piece, rfl⟩ := shift_get.1 get
  refine ⟨(e.1, ((List.range' first j).flatMap (P.chunk v turns)).length + idx), m, ?_, rfl, v, j, idx, known, small, by omega, ?_, rfl⟩
  · refine Prod.ext rfl ?_
    simp only [up, offset, known, same]
    rw [pieces_add _ 0 (first + t) j, List.length_append, Nat.zero_add, h.pieces v j (by omega), Nat.add_assoc]
  · rw [show first + t + j - t = first + j by omega]; exact piece

theorem Inside.row (h : P.Inside turns first size t long) {e : Nat × Nat} {a : Act} {n : Nat} (get : (P.part turns first size).row e = some (a, n)) :
    (P.listing long).row (P.up first t long e) = some (a, n + P.pace a.counter * t) := by
  obtain ⟨s, tag⟩ := row_tagged.1 get
  exact row_tagged.2 ⟨_, h.into tag⟩

theorem Inside.hop (h : P.Inside turns first size t long) {a b : Nat × Nat} (hop : (P.part turns first size).Hop a b) :
    (P.listing long).Hop (P.up first t long a) (P.up first t long b) := by
  rcases hop with ⟨rfl, some_⟩ | ⟨o, amount, n, w, get, get', waits⟩
  · obtain ⟨r, get⟩ := Option.isSome_iff_exists.1 some_
    exact .inl ⟨rfl, by rw [h.row (a := r.1) (n := r.2) get]; rfl⟩
  · refine .inr ⟨o, amount, _, w, h.row get, ?_, waits⟩
    have := h.row get'
    rwa [counter_waits waits] at this

theorem Inside.led (h : P.Inside turns first size t long) {a b : Nat × Nat} (path : (P.part turns first size).Led a b) :
    (P.listing long).Led (P.up first t long a) (P.up first t long b) := by
  induction path with
  | single hop => exact .single (h.hop hop)
  | tail _ hop ih => exact ih.tail (h.hop hop)

theorem up_inj {e e' : Nat × Nat} (h : P.up first t long e = P.up first t long e') : e = e' := by
  simp only [up, Prod.mk.injEq] at h
  obtain ⟨same, place⟩ := h
  rw [same] at place
  exact Prod.ext same (by omega)

theorem Inside.hop_back (h : P.Inside turns first size t long) {a b : Nat × Nat} {r r' : Act × Nat} (ha : (P.part turns first size).row a = some r)
    (hb : (P.part turns first size).row b = some r') (hop : (P.listing long).Hop (P.up first t long a) (P.up first t long b)) :
    (P.part turns first size).Hop a b := by
  have ha' := h.row (a := r.1) (n := r.2) ha
  have hb' := h.row (a := r'.1) (n := r'.2) hb
  rcases hop with ⟨same, _⟩ | ⟨o, amount, n, w, get, get', waits⟩
  · refine .inl ⟨up_inj (same.trans rfl), by rw [hb]; rfl⟩
  · rw [ha', Option.some.injEq, Prod.mk.injEq] at get
    rw [hb', Option.some.injEq, Prod.mk.injEq] at get'
    obtain ⟨act, num⟩ := get
    obtain ⟨act', num'⟩ := get'
    rw [act] at num
    rw [act', counter_waits waits] at num'
    have : r.2 = r'.2 := by simp only [Act.counter] at num; omega
    refine .inr ⟨o, amount, r.2, w, by rw [ha, ← act], by rw [hb, this, ← act'], waits⟩

/-- The three places of a window. -/
theorem inside_start {w long : Nat} (le : w ≤ long) : P.Inside w 0 (w + 1) 0 long where
  room := by omega
  same v j low := by
    have same : P.shift 0 = id := by funext rows; simp [shift]
    simp only [same, id, Nat.zero_add, chunk]
    by_cases zero : j = 0
    · simp [zero]
    · rw [ite_eq_right zero, ite_eq_right zero, ite_eq_left (show j ≤ long by omega), ite_eq_left (show j ≤ w by omega)]

theorem shift_shift (a b : Nat) (rows : Rows) : P.shift a (P.shift b rows) = P.shift (b + a) rows := by
  simp [shift, Function.comp_def, Nat.mul_add, Nat.add_assoc]

theorem chunk_later {w long t j : Nat} (v : Track) (le : w + t ≤ long) (low : j < w) :
    P.chunk v long (1 + t + j) = P.shift t (P.chunk v w (1 + j)) := by
  simp only [chunk]
  rw [ite_eq_right (show 1 + t + j ≠ 0 by omega), ite_eq_right (show 1 + j ≠ 0 by omega), ite_eq_left (show 1 + t + j ≤ long by omega),
    ite_eq_left (show 1 + j ≤ w by omega), shift_shift]
  congr 1
  omega

theorem inside_middle {w long t : Nat} (le : w + t ≤ long) : P.Inside w 1 w t long where
  room := by omega
  same v _ low := chunk_later v le low

theorem inside_end {w long : Nat} (le : w ≤ long) : P.Inside w 1 (w + 1) (long - w) long where
  room := by omega
  same v j low := by
    rcases Nat.lt_succ_iff_lt_or_eq.1 low with low | rfl
    · exact chunk_later v (by omega) low
    · simp only [chunk]
      rw [ite_eq_right (show 1 + (long - j) + j ≠ 0 by omega), ite_eq_right (show 1 + j ≠ 0 by omega),
        ite_eq_right (show ¬1 + (long - j) + j ≤ long by omega), ite_eq_right (show ¬1 + j ≤ j by omega), shift_shift]
      congr 1
      omega

/-! ### The phases of the actions -/

/-- `still`, for the actions of the stages. -/
structure Still (P : Period) (width : Nat) : Prop where
  near : ∀ v ∈ P.waves, ∀ r ∈ v.pre ++ v.body ++ v.post, 0 < P.pace r.1.counter → r.2 < P.pace r.1.counter * width
  even : ∀ v ∈ P.waves, ∀ r ∈ v.pre ++ v.body ++ v.post, ∀ o p, r.1 = .parity o p → P.pace o % 2 = 0
  body : ∀ v ∈ P.waves, ∀ r ∈ v.body, ∀ o amount, r.1 = .arrive o amount → P.pace o ≠ 0
  post : ∀ v ∈ P.waves, ∀ r ∈ v.post, ∀ o amount, r.1 = .arrive o amount → P.pace o = 0 → ∀ v' ∈ P.waves, ∀ b ∈ v'.pre ++ v'.body,
    arrivesAt b.1 ≠ some o ∧ (waitsFor b.1 = some o → b.2 ≠ r.2)

theorem still_iff {width : Nat} : P.still width = true ↔ P.Still width := by
  simp only [still, Bool.and_eq_true, List.all_eq_true, List.mem_flatMap, forall_exists_index, and_imp, Bool.or_eq_true, beq_iff_eq,
    decide_eq_true_eq, and_assoc]
  constructor
  · rintro ⟨near, even, body, post⟩
    refine ⟨fun v hv r hr pos => (near r v hv hr).resolve_left (by omega), ?_, ?_, ?_⟩
    · intro v hv r hr o p act
      have := even r v hv hr
      rw [act] at this
      simpa using this
    · intro v hv r hr o amount act
      have := body r v hv hr
      rw [act] at this
      simpa using this
    · intro v hv r hr o amount act still v' hv' b hb
      have := post r v hv hr
      rw [act] at this
      simp only [still, bne_self_eq_false, Bool.false_eq_true, Bool.or_eq_true, false_or, List.all_eq_true, List.mem_flatMap, forall_exists_index,
        and_imp, Bool.and_eq_true, bne_iff_ne] at this
      obtain ⟨one, two⟩ := this b v' hv' hb
      exact ⟨one, fun waits => two.resolve_left (not_not.2 waits)⟩
  · rintro ⟨near, even, body, post⟩
    refine ⟨fun r v hv hr => (Nat.eq_zero_or_pos _).imp id (near v hv r hr), ?_, ?_, ?_⟩
    · intro r v hv hr
      split
      · rename_i act; simpa using even v hv r hr _ _ act
      · rfl
    · intro r v hv hr
      split
      · rename_i act; simpa using body v hv r hr _ _ act
      · rfl
    · intro r v hv hr
      split
      · rename_i o _ act
        by_cases still : P.pace o = 0
        · simp only [still, bne_self_eq_false, Bool.false_eq_true, Bool.or_eq_true, false_or, List.all_eq_true, List.mem_flatMap, forall_exists_index,
            and_imp, Bool.and_eq_true, bne_iff_ne]
          intro b v' hv' hb
          obtain ⟨one, two⟩ := post v hv r hr _ _ act still v' hv' b hb
          exact ⟨one, (em _).symm.imp id two⟩
        · simp [still]
      · rfl

/-- Where an action of a run comes from. -/
theorem Tagged.source {turns s : Nat} {e : Nat × Nat} {a : Act} {n : Nat} (h : P.Tagged turns 0 (turns + 2) s e (a, n)) :
    ∃ v ∈ P.waves, (s = 0 ∧ (a, n) ∈ v.pre) ∨ (∃ m, 1 ≤ s ∧ s ≤ turns ∧ (a, m) ∈ v.body ∧ n = m + P.pace a.counter * (s - 1)) ∨
      ∃ m, s = turns + 1 ∧ (a, m) ∈ v.post ∧ n = m + P.pace a.counter * turns := by
  obtain ⟨v, j, idx, known, low, rfl, get, _⟩ := h
  rw [Nat.zero_add] at get ⊢
  refine ⟨v, List.mem_of_getElem? known, ?_⟩
  unfold chunk at get
  split at get
  · rename_i zero; exact .inl ⟨zero, List.mem_of_getElem? get⟩
  · split at get
    · obtain ⟨m, get, same⟩ := shift_get.1 get
      exact .inr (.inl ⟨m, by omega, by assumption, List.mem_of_getElem? get, same⟩)
    · obtain ⟨m, get, same⟩ := shift_get.1 get
      exact .inr (.inr ⟨m, by omega, List.mem_of_getElem? get, same⟩)

theorem Still.bounds {width turns s : Nat} (still : P.Still width) {e : Nat × Nat} {a : Act} {n : Nat}
    (h : P.Tagged turns 0 (turns + 2) s e (a, n)) (pos : 0 < P.pace a.counter) :
    P.pace a.counter * (s - 1) ≤ n ∧ n < P.pace a.counter * (s - 1 + width) := by
  obtain ⟨v, hv, ⟨rfl, mem⟩ | ⟨m, _, _, mem, rfl⟩ | ⟨m, rfl, mem, rfl⟩⟩ := h.source
  · have := still.near v hv _ (List.mem_append_left _ (List.mem_append_left _ mem)) pos
    simpa using this
  · have := still.near v hv _ (List.mem_append_left _ (List.mem_append_right _ mem)) pos
    simp only [Nat.mul_add] at this ⊢
    omega
  · have := still.near v hv _ (List.mem_append_right _ mem) pos
    simp only [Nat.mul_add, Nat.add_sub_cancel] at this ⊢
    omega

/-- Actions with close phases are in close pieces. -/
theorem Still.close {width turns s s' : Nat} (still : P.Still width) {e e' : Nat × Nat} {a b : Act} {n n' : Nat}
    (h : P.Tagged turns 0 (turns + 2) s e (a, n)) (h' : P.Tagged turns 0 (turns + 2) s' e' (b, n')) (same : a.counter = b.counter)
    (pos : 0 < P.pace a.counter) (le : n ≤ n') (near : n' ≤ n + 1) : s - 1 < s' - 1 + width ∧ s' - 1 ≤ s - 1 + width := by
  have first := still.bounds h pos
  have second := still.bounds h' (same ▸ pos)
  rw [← same] at second
  constructor
  · exact Nat.lt_of_mul_lt_mul_left (by omega : P.pace a.counter * (s - 1) < P.pace a.counter * (s' - 1 + width))
  · exact Nat.le_of_mul_le_mul_left (by omega : P.pace a.counter * (s' - 1) ≤ P.pace a.counter * (s - 1 + width)) pos

/-- Arrivals at a counter that does not go on are before the loop, or all after it. -/
theorem Still.arrival {width turns s : Nat} (still : P.Still width) {e : Nat × Nat} {o amount n : Nat}
    (h : P.Tagged turns 0 (turns + 2) s e (.arrive o amount, n)) (zero : P.pace o = 0) : s = 0 ∨ s = turns + 1 ∧
      ∀ s' e' b n', P.Tagged turns 0 (turns + 2) s' e' (b, n') → arrivesAt b = some o ∨ waitsFor b = some o ∧ n' = n → s' = turns + 1 := by
  obtain ⟨v, hv, ⟨rfl, mem⟩ | ⟨m, _, _, mem, rfl⟩ | ⟨m, rfl, mem, rfl⟩⟩ := h.source
  · exact .inl rfl
  · exact absurd zero (still.body v hv _ mem _ _ rfl)
  · refine .inr ⟨rfl, fun s' e' b n' h' use => ?_⟩
    have off := still.post v hv _ mem _ _ rfl zero
    have bad : ∀ m', n' = m' + P.pace b.counter * (s' - 1) ∨ n' = m' → ∀ v' ∈ P.waves, (b, m') ∈ v'.pre ++ v'.body → False := by
      intro m' same v' hv' mem'
      obtain ⟨one, two⟩ := off v' hv' _ mem'
      rcases use with arrives | ⟨waits, num⟩
      · exact one arrives
      · refine two waits ?_
        have counter := counter_waits waits
        simp only [Act.counter] at num ⊢
        rw [counter, zero] at same
        rw [zero] at num
        omega
    obtain ⟨v', hv', ⟨rfl, mem'⟩ | ⟨m', _, _, mem', same⟩ | ⟨m', rfl, _, _⟩⟩ := h'.source
    · exact (bad n' (.inr rfl) v' hv' (List.mem_append_left _ mem')).elim
    · exact (bad m' (.inl same) v' hv' (List.mem_append_right _ mem')).elim
    · rfl

/-! ### The windows -/

/-- What `spotHolds` decides. -/
structure Holds (P : Period) (turns first size : Nat) (last : Bool) (s : Nat) (e : Nat × Nat) (a : Act) (n : Nat) : Prop where
  loose : ¬(P.part turns first size).Led e e
  arrive : ∀ o, arrivesAt a = some o → ∀ s' e' b n', P.Tagged turns first size s' e' (b, n') →
    (arrivesAt b = some o → n' = n + 1 → (P.part turns first size).Led e e') ∧ (waitsFor b = some o → n' = n → s ≤ s')
  next : ∀ o, waitsFor a = some o → (last = false ∧ 0 < P.pace o) ∨ n + 1 < P.phases.getD o 0 + P.pace o * turns →
    ∃ s' e' b, P.Tagged turns first size s' e' (b, n + 1) ∧ arrivesAt b = some o ∧ (P.part turns first size).Led e e'
  parity : ∀ o p, a = .parity o p → p % 2 = n % 2 ∧ (n = 0 ∧ (first = 0 ∨ P.pace o = 0) ∨
    ∃ s' e' w n', P.Tagged turns first size s' e' (w, n') ∧ waitsFor w = some o ∧ n ≤ n' + 1 ∧
      ∃ earlier < e.2, e' = (e.1, earlier) ∨ (P.part turns first size).Led e' (e.1, earlier))
  round : ∀ o, a = .round o → ∃ k b, e.2 = k + 1 ∧ (P.part turns first size).row (e.1, k) = some (b, n) ∧ arrivesAt b = some o

theorem before_row {L : Listing} {i k earlier : Nat} {r : Act × Nat} (h : L.row (i, k) = some r) (low : earlier < k) : ∃ r, L.row (i, earlier) = some r := by
  obtain ⟨wave, here, there⟩ := Option.bind_eq_some_iff.1 h
  have := (List.getElem?_eq_some_iff.1 there).1
  exact ⟨_, Option.bind_eq_some_iff.2 ⟨wave, here, List.getElem?_eq_getElem (show earlier < wave.length by simp only at this; omega)⟩⟩

theorem holds_of_check {turns first size : Nat} {last : Bool} {some_ : Nat → Bool} (ok : P.window turns first size last some_ = true)
    {s : Nat} {e : Nat × Nat} {a : Act} {n : Nat} (tag : P.Tagged turns first size s e (a, n)) (in_ : some_ s = true) :
    P.Holds turns first size last s e a n := by
  have all := List.all_eq_true.1 ok ⟨s, e, a, n⟩ (mem_spots.2 tag)
  simp only [in_, Bool.not_true, Bool.false_or, spotHolds, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true] at all
  obtain ⟨loose, all⟩ := all
  have row := row_tagged.2 ⟨s, tag⟩
  have led {e' : Nat × Nat} {s' : Nat} {r : Act × Nat} (tag' : P.Tagged turns first size s' e' r) := before_led row (row_tagged.2 ⟨s', tag'⟩)
  have next (o : Nat) (found : (!(!last && decide (0 < P.pace o) || decide (n + 1 < P.phases.getD o 0 + P.pace o * turns)) ||
        (P.spots turns first size).any fun a => arrivesAt a.act == some o && a.num == n + 1 &&
          (P.part turns first size).before (P.part turns first size).sets e a.at_) = true)
      (gate : (last = false ∧ 0 < P.pace o) ∨ n + 1 < P.phases.getD o 0 + P.pace o * turns) :
      ∃ s' e' b, P.Tagged turns first size s' e' (b, n + 1) ∧ arrivesAt b = some o ∧ (P.part turns first size).Led e e' := by
    have open_ : (!last && decide (0 < P.pace o) || decide (n + 1 < P.phases.getD o 0 + P.pace o * turns)) = true := by
      simpa only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] using gate
    rw [open_, Bool.not_true, Bool.false_or, List.any_eq_true] at found
    obtain ⟨⟨s', e', b, n'⟩, mem, found⟩ := found
    simp only [Bool.and_eq_true, beq_iff_eq] at found
    obtain ⟨⟨arrives, rfl⟩, path⟩ := found
    have tag' := mem_spots.1 mem
    exact ⟨s', e', b, tag', arrives, (led tag').1 path⟩
  refine ⟨fun loop => loose ((before_led row row).2 loop), ?_, ?_, ?_, ?_⟩
  · intro o arrives s' e' b n' tag'
    obtain ⟨-, amount, rfl⟩ := counter_arrives arrives
    have := List.all_eq_true.1 all ⟨s', e', b, n'⟩ (mem_spots.2 tag')
    simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq] at this
    refine ⟨fun here num => (led tag').1 ?_, fun waits num => ?_⟩
    · exact this.1.resolve_left fun h => h.elim (absurd here) (absurd num)
    · exact this.2.resolve_left fun h => h.elim (absurd waits) (absurd num)
  · intro o waits gate
    cases a with
    | arrive => cases waits
    | parity o' p => cases waits; exact next o (Bool.and_eq_true_iff.1 all).1 gate
    | round o' => cases waits; exact next o (Bool.and_eq_true_iff.1 all).1 gate
  · rintro o p rfl
    have := (Bool.and_eq_true_iff.1 all).2
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.any_eq_true, decide_eq_true_eq, List.mem_range] at this
    refine ⟨this.1, this.2.imp id ?_⟩
    rintro ⟨⟨s', e', w, n'⟩, mem, ⟨waits, le⟩, earlier, low, path⟩
    have tag' := mem_spots.1 mem
    obtain ⟨_, known⟩ := before_row (L := P.part turns first size) (i := e.1) (k := e.2) row low
    exact ⟨s', e', w, n', tag', waits, le, earlier, low, path.imp id (before_led (row_tagged.2 ⟨s', tag'⟩) known).1⟩
  · rintro o rfl
    have := (Bool.and_eq_true_iff.1 all).2
    simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at this
    obtain ⟨⟨s', ⟨i, k⟩, b, n'⟩, mem, ⟨⟨arrives, same⟩, place⟩, rfl⟩ := this
    simp only at same place
    subst same
    exact ⟨k, b, place.symm, row_tagged.2 ⟨s', mem_spots.1 mem⟩, arrives⟩

/-- The conditions of `check` on the paths. -/
structure Windows (P : Period) (width : Nat) : Prop where
  positive : 0 < width
  still : P.Still width
  start : P.window (2 * width + 1) 0 (2 * width + 1 + 1) false (· ≤ width) = true
  middle : P.window (2 * width + 1) 1 (2 * width + 1) false (· == width + 1) = true
  final : P.window (2 * width + 1) 1 (2 * width + 1 + 1) true (width + 2 ≤ ·) = true

/-- A window that has an action of a long run with all that is close to it. -/
structure Cover (P : Period) (width long s : Nat) (e : Nat × Nat) (a : Act) (n first size t : Nat) (last : Bool) (e' : Nat × Nat) (m : Nat) : Prop where
  inside : P.Inside (2 * width + 1) first size t long
  place : e = P.up first t long e'
  num : n = m + P.pace a.counter * t
  tag : P.Tagged (2 * width + 1) first size (s - t) e' (a, m)
  holds : P.Holds (2 * width + 1) first size last (s - t) e' a m
  near : ∀ s' ≤ long + 1, s' = s ∨ s - 1 < s' - 1 + width ∧ s' - 1 ≤ s - 1 + width → first + t ≤ s' ∧ s' < first + t + size
  last : last = true → long = 2 * width + 1 + t
  first : first = 0 → t = 0

theorem Windows.cover {width long s : Nat} (W : P.Windows width) (le : 2 * width + 1 ≤ long) {e : Nat × Nat} {a : Act} {n : Nat}
    (h : P.Tagged long 0 (long + 2) s e (a, n)) : ∃ first size t last e' m, P.Cover width long s e a n first size t last e' m := by
  have := W.positive
  have bound := h.range
  have build {first size t : Nat} {last : Bool} {some_ : Nat → Bool} (inside : P.Inside (2 * width + 1) first size t long)
      (ok : P.window (2 * width + 1) first size last some_ = true) (in_ : some_ (s - t) = true)
      (near : ∀ s' ≤ long + 1, s' = s ∨ s - 1 < s' - 1 + width ∧ s' - 1 ≤ s - 1 + width → first + t ≤ s' ∧ s' < first + t + size)
      (last_ : last = true → long = 2 * width + 1 + t) (first_ : first = 0 → t = 0) :
      ∃ first size t last e' m, P.Cover width long s e a n first size t last e' m := by
    obtain ⟨low, high⟩ := near s (by omega) (.inl rfl)
    obtain ⟨e', m, place, num, tag⟩ := inside.back h low high
    exact ⟨_, _, _, _, e', m, inside, place, num, tag, holds_of_check ok tag in_, near, last_, first_⟩
  by_cases early : s ≤ width
  · exact build (inside_start le) W.start (by simpa using early) (fun s' _ _ => by omega) nofun fun _ => rfl
  by_cases late : width + 2 + (long - (2 * width + 1)) ≤ s
  · exact build (inside_end le) W.final (by simp only [decide_eq_true_eq]; omega) (fun s' _ _ => by omega) (fun _ => by omega) nofun
  · obtain ⟨t, rfl⟩ : ∃ t, s = width + 1 + t := ⟨s - (width + 1), by omega⟩
    exact build (inside_middle (t := t) (by omega)) W.middle (by simp) (fun s' _ _ => by omega) nofun nofun

variable {width long : Nat}

/-- Arrivals are in the piece of their wait or before. -/
theorem Windows.forward (W : P.Windows width) (le : 2 * width + 1 ≤ long) {c b : Nat × Nat} {s s' : Nat} {r r' : Act × Nat}
    (hc : P.Tagged long 0 (long + 2) s c r) (hb : P.Tagged long 0 (long + 2) s' b r') (hop : (P.listing long).Hop c b) : s ≤ s' := by
  rcases hop with ⟨rfl, _⟩ | ⟨o, amount, n, w, get, get', waits⟩
  · exact hc.mono (i := c.1) hb (Nat.le_succ _)
  · have same : r = (.arrive o amount, n) := Option.some.inj ((row_tagged.2 ⟨s, hc⟩).symm.trans get)
    have same' : r' = (w, n) := Option.some.inj ((row_tagged.2 ⟨s', hb⟩).symm.trans get')
    subst same same'
    have counter := counter_waits waits
    rcases Nat.eq_zero_or_pos (P.pace o) with zero | pos
    · rcases W.still.arrival hc zero with rfl | ⟨rfl, all⟩
      · exact Nat.zero_le _
      · exact (all _ _ _ _ hb (.inr ⟨waits, rfl⟩)).ge
    · obtain ⟨first, size, t, last, c', m, K⟩ := W.cover le hc
      have close := W.still.close hc hb counter.symm pos le_rfl (Nat.le_succ _)
      obtain ⟨low, high⟩ := K.near s' (by have := hb.range; omega) (.inr close)
      obtain ⟨b', m', -, num, tag⟩ := K.inside.back hb low high
      have num' := K.num
      rw [counter] at num
      simp only [Act.counter] at num'
      have := (K.holds.arrive o rfl _ _ _ _ tag).2 waits (by omega)
      have := (K.near s (by have := hc.range; omega) (.inl rfl)).1
      omega

theorem Windows.forwards (W : P.Windows width) (le : 2 * width + 1 ≤ long) {c b : Nat × Nat} {s s' : Nat} {r r' : Act × Nat}
    (hc : P.Tagged long 0 (long + 2) s c r) (path : (P.listing long).Led c b) (hb : P.Tagged long 0 (long + 2) s' b r') : s ≤ s' := by
  induction path generalizing s' r' with
  | single hop => exact W.forward le hc hb hop
  | tail _ hop ih =>
    obtain ⟨⟨_, get⟩, _⟩ := hop.known
    obtain ⟨_, tag⟩ := row_tagged.1 get
    exact (ih tag).trans (W.forward le tag hb hop)

/-- A path that begins and ends in a window is in it. -/
theorem Windows.led_back (W : P.Windows width) (le : 2 * width + 1 ≤ long) {turns first size t : Nat} (inside : P.Inside turns first size t long)
    {c b c' b' : Nat × Nat} {s s' : Nat} {r r' : Act × Nat} (hc : P.Tagged long 0 (long + 2) s c r) (path : (P.listing long).Led c b)
    (hb : P.Tagged long 0 (long + 2) s' b r') (low : first + t ≤ s) (high : s' < first + t + size) (begin_ : c = P.up first t long c')
    (end_ : b = P.up first t long b') : (P.part turns first size).Led c' b' := by
  have back {s : Nat} {e : Nat × Nat} {r : Act × Nat} (h : P.Tagged long 0 (long + 2) s e r) (low : first + t ≤ s) (high : s < first + t + size) :
      ∃ e' m, e = P.up first t long e' ∧ P.Tagged turns first size (s - t) e' (r.1, m) := by
    obtain ⟨e', m, same, _, tag⟩ := inside.back (a := r.1) (n := r.2) h low high
    exact ⟨e', m, same, tag⟩
  induction path generalizing s' r' b' with
  | single hop =>
    have := W.forward le hc hb hop
    obtain ⟨c'', _, same, tag⟩ := back hc low (by omega)
    obtain rfl := up_inj (begin_.symm.trans same)
    obtain ⟨b'', _, same, tag'⟩ := back hb (by omega) high
    obtain rfl := up_inj (end_.symm.trans same)
    subst begin_ end_
    exact .single (inside.hop_back (row_tagged.2 ⟨_, tag⟩) (row_tagged.2 ⟨_, tag'⟩) hop)
  | tail path hop ih =>
    obtain ⟨⟨_, get⟩, _⟩ := hop.known
    obtain ⟨_, middle⟩ := row_tagged.1 get
    have one := W.forwards le hc path middle
    have two := W.forward le middle hb hop
    obtain ⟨d, _, same, tag⟩ := back middle (by omega) (by omega)
    obtain ⟨b'', _, same', tag'⟩ := back hb (by omega) high
    obtain rfl := up_inj (end_.symm.trans same')
    refine (ih middle (by omega) same).tail (inside.hop_back (row_tagged.2 ⟨_, tag⟩) (row_tagged.2 ⟨_, tag'⟩) ?_)
    rw [← same, ← end_]
    exact hop

/-! ### The number of arrivals -/

theorem tally_append (o phase : Nat) (a b : Rows) : tally o phase (a ++ b) = tally o phase a + tally o phase b := by simp [tally]

theorem tally_flatMap {α : Type} (o phase : Nat) (F : α → Rows) (list : List α) : tally o phase (list.flatMap F) = (list.map fun x => tally o phase (F x)).sum := by
  induction list with
  | nil => rfl
  | cons x list ih => rw [List.flatMap_cons, tally_append, ih, List.map_cons, List.sum_cons]

theorem tally_shift (o phase t : Nat) (rows : Rows) :
    tally o phase (P.shift t rows) = if P.pace o * t ≤ phase then tally o (phase - P.pace o * t) rows else 0 := by
  unfold tally shift
  rw [List.map_map]
  split
  · congr 1
    refine List.map_congr_left fun r _ => ?_
    obtain ⟨a, n⟩ := r
    cases a with
    | arrive o' amount =>
      simp only [Function.comp, Act.counter]
      by_cases same : o' = o
      · subst same
        exact if_congr (and_congr_right fun _ => by omega) rfl rfl
      · simp [same]
    | _ => rfl
  · refine List.sum_eq_zero fun n mem => ?_
    obtain ⟨⟨a, n⟩, _, rfl⟩ := List.mem_map.1 mem
    cases a with
    | arrive o' amount =>
      simp only [Function.comp, Act.counter]
      refine ite_eq_right ?_
      rintro ⟨rfl, same⟩
      rename_i high
      exact high (same ▸ Nat.le_add_left _ _)
    | _ => rfl

theorem arrivals_part (L : Listing) (o phase : Nat) : L.arrivals o phase = (L.waves.map (tally o phase)).sum := by
  have inner (wave : Rows × Nat) : ((wave.1.zipIdx.map fun entry => ((wave.2, entry.2), entry.1)).map fun r : (Nat × Nat) × Act × Nat => match r.2.1 with
      | .arrive o' amount => if o' = o ∧ r.2.2 = phase then amount else 0
      | _ => 0).sum = tally o phase wave.1 := by
    rw [List.map_map]
    conv_rhs => rw [tally, ← List.zipIdx_map_fst 0 wave.1, List.map_map]
    rfl
  have outer : ∀ list : List (Rows × Nat), ((list.flatMap fun wave => wave.1.zipIdx.map fun entry => ((wave.2, entry.2), entry.1)).map
      fun r : (Nat × Nat) × Act × Nat => match r.2.1 with
      | .arrive o' amount => if o' = o ∧ r.2.2 = phase then amount else 0
      | _ => 0).sum = (list.map fun wave => tally o phase wave.1).sum := by
    intro list
    induction list with
    | nil => rfl
    | cons wave list ih => rw [List.flatMap_cons, List.map_append, List.sum_append, ih, inner, List.map_cons, List.sum_cons]
  refine (outer _).trans ?_
  conv_rhs => rw [← List.zipIdx_map_fst 0 L.waves, List.map_map]
  rfl

/-- The arrivals of a run, turn by turn. -/
def ran (P : Period) (o turns phase : Nat) : Nat :=
  P.tallies Track.pre o phase + ((List.range turns).map fun j => if P.pace o * j ≤ phase then P.tallies Track.body o (phase - P.pace o * j) else 0).sum +
    if P.pace o * turns ≤ phase then P.tallies Track.post o (phase - P.pace o * turns) else 0

theorem sum_when {α : Type} (list : List α) (c : Prop) [Decidable c] (f : α → Nat) :
    (list.map fun x => if c then f x else 0).sum = if c then (list.map f).sum else 0 := by
  split <;> simp

theorem arrivals_listing (o turns phase : Nat) : (P.listing turns).arrivals o phase = P.ran o turns phase := by
  have wave (v : Track) : tally o phase ((List.range' 0 (turns + 2)).flatMap (P.chunk v turns)) = tally o phase v.pre +
      ((List.range turns).map fun j => if P.pace o * j ≤ phase then tally o (phase - P.pace o * j) v.body else 0).sum +
      if P.pace o * turns ≤ phase then tally o (phase - P.pace o * turns) v.post else 0 := by
    have pieces : (List.range' 0 (turns + 2)).flatMap (P.chunk v turns) =
        v.pre ++ (List.range turns).flatMap (fun j => P.shift j v.body) ++ P.shift turns v.post := by
      rw [show turns + 2 = 1 + turns + 1 by omega, pieces_add, pieces_add]
      congr 1
      · congr 1
        · simp [chunk]
        · rw [List.range'_eq_map_range, List.flatMap_map]
          refine List.flatMap_congr fun j mem => ?_
          have := List.mem_range.1 mem
          simp only [chunk]
          rw [ite_eq_right (by omega), ite_eq_left (by omega)]
          congr 1
          omega
      · simp only [List.range'_one, List.flatMap_singleton, chunk]
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [pieces, tally_append, tally_append, tally_flatMap, tally_shift]
    simp only [tally_shift]
  rw [arrivals_part, listing, part, List.map_map]
  simp only [Function.comp_def, wave, ran, tallies]
  generalize P.waves = waves
  rw [List.sum_map_add, List.sum_map_add, sum_when]
  congr 2
  induction List.range turns with
  | nil => simp
  | cons j list ih => simp only [List.map_cons, List.sum_cons, List.sum_map_add, ih, sum_when]

theorem ran_succ {o turns phase : Nat} : P.ran o (turns + 1) phase + (if P.pace o ≤ phase then P.tallies Track.pre o (phase - P.pace o) else 0) =
    P.tallies Track.pre o phase + P.tallies Track.body o phase + if P.pace o ≤ phase then P.ran o turns (phase - P.pace o) else 0 := by
  unfold ran
  rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
  simp only [Function.comp_def, Nat.mul_zero, Nat.zero_le, ite_true, Nat.sub_zero, Nat.mul_succ]
  by_cases low : P.pace o ≤ phase
  · rw [ite_eq_left low, ite_eq_left low]
    have turn (j : Nat) (x : Nat → Nat) : (if P.pace o * j + P.pace o ≤ phase then x (phase - (P.pace o * j + P.pace o)) else 0) =
        if P.pace o * j ≤ phase - P.pace o then x (phase - P.pace o - P.pace o * j) else 0 := by
      have : P.pace o * j + P.pace o ≤ phase ↔ P.pace o * j ≤ phase - P.pace o := by omega
      rw [if_congr this (congrArg x (show _ = phase - P.pace o - P.pace o * j by omega)) rfl]
    simp only [turn]
    omega
  · rw [ite_eq_right low, ite_eq_right low]
    have turn (j : Nat) : ¬P.pace o * j + P.pace o ≤ phase := by omega
    simp [turn]

theorem tallies_none {list : Track → Rows} {o phase : Nat}
    (none : ∀ v ∈ P.waves, ∀ r ∈ list v, ∀ amount, r.1 = .arrive o amount → r.2 ≠ phase) : P.tallies list o phase = 0 := by
  refine List.sum_eq_zero fun n mem => ?_
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 mem
  refine List.sum_eq_zero fun n mem => ?_
  obtain ⟨⟨a, m⟩, hr, rfl⟩ := List.mem_map.1 mem
  cases a with
  | arrive o' amount =>
    refine ite_eq_right ?_
    rintro ⟨rfl, same⟩
    exact none v hv _ hr amount rfl same
  | _ => rfl

theorem level_all {width : Nat} (still : P.Still width) (ok : P.level width = true) {o : Nat} (pos : 0 < P.pace o) (phase : Nat) :
    P.tallies Track.pre o phase + P.tallies Track.body o phase =
      if phase < P.pace o then P.need.getD o 1 else P.tallies Track.pre o (phase - P.pace o) := by
  have known : o < P.step.length := by
    by_contra high
    have : P.pace o = 0 := by simp [pace, List.getElem?_eq_none (Nat.le_of_not_lt high)]
    omega
  have all := List.all_eq_true.1 ok o (List.mem_range.2 known)
  simp only [Bool.or_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at all
  have all := all.resolve_left (by omega)
  by_cases low : phase < P.pace o * (width + 1)
  · exact all phase low
  · have far {list : Track → Rows} (sub : ∀ v, ∀ r ∈ list v, r ∈ v.pre ++ v.body ++ v.post) {phase : Nat} (high : P.pace o * width ≤ phase) :
        P.tallies list o phase = 0 := by
      refine tallies_none fun v hv r hr amount act same => ?_
      have := still.near v hv r (sub v r hr) (by rw [act]; exact pos)
      rw [act] at this
      simp only [Act.counter] at this
      omega
    rw [Nat.mul_succ] at low
    have pre : ∀ v : Track, ∀ r ∈ v.pre, r ∈ v.pre ++ v.body ++ v.post := fun v r hr => List.mem_append_left _ (List.mem_append_left _ hr)
    have body : ∀ v : Track, ∀ r ∈ v.body, r ∈ v.pre ++ v.body ++ v.post := fun v r hr => List.mem_append_left _ (List.mem_append_right _ hr)
    rw [far pre (by omega), far body (by omega), ite_eq_right (by omega), far pre (by omega)]

theorem phases_part (turns first size o : Nat) : (P.part turns first size).phases.getD o 0 = P.phases.getD o 0 + P.pace o * turns := by
  simp only [part, List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases low : o < max P.phases.length P.step.length
  · simp [List.getElem?_range low]
  · have one : P.phases[o]? = none := List.getElem?_eq_none (by omega)
    have two : P.pace o = 0 := by simp [pace, List.getElem?_eq_none (show P.step.length ≤ o by omega)]
    have three : (List.range (max P.phases.length P.step.length))[o]? = none := List.getElem?_eq_none (by simpa using low)
    rw [one, two, three]
    simp

/-- Every phase gets the arrivals that it takes. -/
theorem ran_full {width : Nat} (still : P.Still width) (ok : P.level width = true) (base : (P.listing 0).model.Scheduled (P.listing 0).plan) (o : Nat) :
    ∀ turns, (∀ phase < P.phases.getD o 0 + P.pace o * turns, P.ran o turns phase = P.need.getD o 1) ∧
      P.ran o turns (P.phases.getD o 0 + P.pace o * turns) < P.need.getD o 1 := by
  have zero : (∀ phase < P.phases.getD o 0, P.ran o 0 phase = P.need.getD o 1) ∧ P.ran o 0 (P.phases.getD o 0) < P.need.getD o 1 := by
    have phases : (P.listing 0).plan.phases o = P.phases.getD o 0 := by
      have := P.phases_part 0 0 (0 + 2) o
      rwa [Nat.mul_zero, Nat.add_zero] at this
    have full := base.exact o
    have rest := base.rest o
    rw [phases] at full rest
    simp only [← arrivals_eq, arrivals_listing] at full rest
    exact ⟨full, rest⟩
  intro turns
  rcases Nat.eq_zero_or_pos (P.pace o) with still_ | pos
  · have same (phase : Nat) : P.ran o turns phase = P.ran o 0 phase := by
      have none : P.tallies Track.body o phase = 0 := tallies_none fun v hv r hr amount act => absurd still_ (still.body v hv r hr _ _ act)
      simp [ran, still_, none]
    simpa only [same, still_, Nat.zero_mul, Nat.add_zero] using zero
  · induction turns with
    | zero => simpa only [Nat.mul_zero, Nat.add_zero] using zero
    | succ turns ih =>
      have up (phase : Nat) : P.ran o (turns + 1) phase = if phase < P.pace o then P.need.getD o 1 else P.ran o turns (phase - P.pace o) := by
        have step := ran_succ (P := P) (o := o) (turns := turns) (phase := phase)
        rw [level_all still ok pos] at step
        by_cases low : phase < P.pace o
        · rw [ite_eq_left low, ite_eq_right (by omega), ite_eq_right (by omega)] at step
          rw [ite_eq_left low]
          omega
        · rw [ite_eq_right low, ite_eq_left (by omega), ite_eq_left (by omega)] at step
          rw [ite_eq_right low]
          omega
      rw [Nat.mul_succ]
      constructor
      · intro phase low
        rw [up]
        split
        · rfl
        · exact ih.1 _ (by omega)
      · rw [up, ite_eq_right (by omega), show P.phases.getD o 0 + (P.pace o * turns + P.pace o) - P.pace o = P.phases.getD o 0 + P.pace o * turns by omega]
        exact ih.2

/-- An action of a run is one of a run with at most one turn, some turns later. -/
theorem Tagged.short {turns s : Nat} {e : Nat × Nat} {a : Act} {n : Nat} (h : P.Tagged turns 0 (turns + 2) s e (a, n)) :
    ∃ few ≤ 1, ∃ e' m more, (P.listing few).row e' = some (a, m) ∧ n = m + P.pace a.counter * more ∧ more + few ≤ turns := by
  have same : P.shift 0 = id := by funext rows; simp [shift]
  have place {v : Track} (hv : v ∈ P.waves) {few j : Nat} (low : j < few + 2) {m : Nat} (mem : (a, m) ∈ P.chunk v few (0 + j)) :
      ∃ e', (P.listing few).row e' = some (a, m) := by
    obtain ⟨i, known⟩ := List.mem_iff_getElem?.1 hv
    obtain ⟨idx, get⟩ := List.mem_iff_getElem?.1 mem
    exact ⟨(i, _), row_tagged.2 ⟨_, v, j, idx, known, low, rfl, get, rfl⟩⟩
  obtain ⟨v, hv, ⟨_, mem⟩ | ⟨m, _, _, mem, rfl⟩ | ⟨m, _, mem, rfl⟩⟩ := h.source
  · obtain ⟨e', get⟩ := place hv (few := 0) (j := 0) (by omega) (m := n) (by simpa [chunk] using mem)
    exact ⟨0, by omega, e', n, 0, get, by simp, by omega⟩
  · obtain ⟨e', get⟩ := place hv (few := 1) (j := 1) (by omega) (m := m) (by simpa [chunk, same] using mem)
    exact ⟨1, le_rfl, e', m, s - 1, get, rfl, by omega⟩
  · obtain ⟨e', get⟩ := place hv (few := 0) (j := 1) (by omega) (m := m) (by simpa [chunk, same] using mem)
    exact ⟨0, by omega, e', m, turns, get, rfl, by omega⟩

theorem ready {width long : Nat} (W : P.Windows width) (level_ : P.level width = true)
    (few : ∀ n ≤ 1, (P.listing n).model.Scheduled (P.listing n).plan) (le : 2 * width + 1 ≤ long) : (P.listing long).Ready := by
  have phases (o : Nat) : (P.listing long).phases.getD o 0 = P.phases.getD o 0 + P.pace o * long := phases_part ..
  have full (o : Nat) := ran_full W.still level_ (few 0 (by omega)) o long
  have tagged {e : Nat × Nat} {r : Act × Nat} (get : (P.listing long).row e = some r) := row_tagged.1 get
  have up_row {first size t : Nat} (inside : P.Inside (2 * width + 1) first size t long) {s : Nat} {e : Nat × Nat} {a : Act} {n o : Nat}
      (tag : P.Tagged (2 * width + 1) first size s e (a, n)) (counter : a.counter = o) :
      (P.listing long).row (P.up first t long e) = some (a, n + P.pace o * t) := by
    subst counter
    exact row_tagged.2 ⟨_, inside.into tag⟩
  constructor
  · exact need_pos_iff.2 (few 0 (by omega)).need
  · intro o phase low
    rw [phases] at low
    rw [arrivals_listing]
    exact (full o).1 phase low
  · intro o
    rw [phases, arrivals_listing]
    exact (full o).2
  · intro e o amount n get
    obtain ⟨s, tag⟩ := tagged get
    obtain ⟨f, small, e', m, more, get', rfl, bound⟩ := tag.short
    have := arrive_bounds (few f small) get'
    have phases' := P.phases_part f 0 (f + 2) o
    change (P.listing f).phases.getD o 0 = _ at phases'
    rw [phases'] at this
    rw [phases]
    refine ⟨this.1, ?_⟩
    have := Nat.mul_le_mul_left (P.pace o) bound
    rw [Nat.mul_add] at this
    simp only [Act.counter]
    omega
  · intro e o w n get waits
    obtain ⟨s, tag⟩ := tagged get
    obtain ⟨f, small, e', m, more, get', rfl, bound⟩ := tag.short
    have := wait_bound (few f small) get' waits
    have phases' := P.phases_part f 0 (f + 2) o
    change (P.listing f).phases.getD o 0 = _ at phases'
    rw [phases'] at this
    rw [phases, counter_waits waits]
    have := Nat.mul_le_mul_left (P.pace o) bound
    rw [Nat.mul_add] at this
    omega
  · intro e e' o a b n get arrives get' arrives'
    obtain ⟨s, tag⟩ := tagged get
    obtain ⟨s', tag'⟩ := tagged get'
    obtain ⟨first, size, t, last, d, m, K⟩ := W.cover le tag
    obtain ⟨counter, amount, rfl⟩ := counter_arrives arrives
    have counter' := (counter_arrives arrives').1
    have near : s' = s ∨ s - 1 < s' - 1 + width ∧ s' - 1 ≤ s - 1 + width := by
      rcases Nat.eq_zero_or_pos (P.pace o) with zero | pos
      · left
        rcases W.still.arrival tag zero with rfl | ⟨rfl, all⟩
        · obtain ⟨_, amount', rfl⟩ := counter_arrives arrives'
          rcases W.still.arrival tag' zero with rfl | ⟨rfl, all⟩
          · rfl
          · exact (all _ _ _ _ tag (.inl rfl)).symm
        · exact all _ _ _ _ tag' (.inl arrives')
      · exact .inr (W.still.close tag tag' (by rw [counter']; rfl) pos (Nat.le_succ _) le_rfl)
    obtain ⟨low, high⟩ := K.near s' (by have := tag'.range; omega) near
    obtain ⟨d', m', place, num, inner⟩ := K.inside.back tag' low high
    have num' := K.num
    rw [counter'] at num
    simp only [Act.counter] at num'
    have := (K.holds.arrive o rfl _ _ _ _ inner).1 arrives' (by omega)
    rw [K.place, place]
    exact K.inside.led this
  · intro e o w n get waits open_
    obtain ⟨s, tag⟩ := tagged get
    obtain ⟨first, size, t, last, d, m, K⟩ := W.cover le tag
    have num := K.num
    rw [counter_waits waits] at num
    rw [phases] at open_
    have gate : (last = false ∧ 0 < P.pace o) ∨ m + 1 < P.phases.getD o 0 + P.pace o * (2 * width + 1) := by
      rcases Nat.eq_zero_or_pos (P.pace o) with zero | pos
      · rw [zero] at num open_ ⊢
        right; omega
      · cases last with
        | false => exact .inl ⟨rfl, pos⟩
        | true =>
          right
          rw [K.last rfl, Nat.mul_add] at open_
          omega
    obtain ⟨_, d', b, inner, arrives, path⟩ := K.holds.next o waits gate
    have get' := up_row K.inside inner (counter_arrives arrives).1
    refine ⟨_, b, ?_, arrives, by rw [K.place]; exact K.inside.led path⟩
    rw [get', num]
    congr 2
    omega
  · intro e loop
    obtain ⟨⟨_, get⟩, _⟩ := (Relation.TransGen.head'_iff.1 loop).choose_spec.1.known
    obtain ⟨s, tag⟩ := tagged get
    obtain ⟨first, size, t, last, d, m, K⟩ := W.cover le tag
    obtain ⟨low, high⟩ := K.near s (by have := tag.range; omega) (.inl rfl)
    exact K.holds.loose (W.led_back le K.inside tag loop tag low high K.place K.place)
  · intro e o p n get
    obtain ⟨s, tag⟩ := tagged get
    have even : P.pace o % 2 = 0 := by
      obtain ⟨v, hv, ⟨_, mem⟩ | ⟨_, _, _, mem, _⟩ | ⟨_, _, mem, _⟩⟩ := tag.source
      · exact W.still.even v hv _ (List.mem_append_left _ (List.mem_append_left _ mem)) _ _ rfl
      · exact W.still.even v hv _ (List.mem_append_left _ (List.mem_append_right _ mem)) _ _ rfl
      · exact W.still.even v hv _ (List.mem_append_right _ mem) _ _ rfl
    obtain ⟨first, size, t, last, d, m, K⟩ := W.cover le tag
    have num := K.num
    simp only [Act.counter] at num
    obtain ⟨same, before⟩ := K.holds.parity o p rfl
    refine ⟨?_, ?_⟩
    · rw [same, num, Nat.add_mod, Nat.mul_mod, even]
      simp
    · rcases before with ⟨rfl, now⟩ | ⟨_, d', w, n', inner, waits, near, earlier, low, path⟩
      · left
        rcases now with now | now
        · rw [num, K.first now, Nat.mul_zero]
        · rw [num, now, Nat.zero_mul]
      · refine .inr ⟨_, w, _, up_row K.inside inner (counter_waits waits), waits, by omega, P.offset first t long d.1 + earlier, ?_, ?_⟩
        · rw [K.place]; exact Nat.add_lt_add_left low _
        · rw [K.place]
          refine path.imp ?_ fun path => K.inside.led path
          rintro rfl
          rfl
  · intro e o n get
    obtain ⟨s, tag⟩ := tagged get
    obtain ⟨first, size, t, last, d, m, K⟩ := W.cover le tag
    have num := K.num
    simp only [Act.counter] at num
    obtain ⟨k, b, same, get', arrives⟩ := K.holds.round o rfl
    refine ⟨P.offset first t long d.1 + k, b, ?_, ?_, arrives⟩
    · rw [K.place]; simp only [up, same]; omega
    · have := K.inside.row get'
      rw [(counter_arrives arrives).1, ← num] at this
      rw [K.place]
      exact this

end Period

theorem period_expected : PeriodExpected := by
  intro P width ok turns
  simp only [Period.check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, check_iff] at ok
  obtain ⟨⟨⟨⟨⟨⟨positive, small⟩, still⟩, level⟩, start⟩, middle⟩, final⟩ := ok
  by_cases low : turns < 2 * width + 1
  · exact small turns low
  · exact (Period.ready ⟨positive, Period.still_iff.1 still, start, middle, final⟩ level (fun n few => small n (by omega)) (by omega)).scheduled

theorem period_finishes_expected : PeriodFinishesExpected := fun P width ok turns => finishes_expected _ _ _ (period_expected P width ok turns)

theorem period_cases_expected : PeriodCasesExpected := by
  unfold PeriodCasesExpected
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

end AMDGPU.Pipeline
