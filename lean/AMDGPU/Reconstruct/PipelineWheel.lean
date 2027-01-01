import AMDGPU.Reconstruct.PipelinePeriod
import AMDGPU.Reconstruct.PipelineProgram
import AMDGPU.Reconstruct.PipelineWheelSpec

/-! Proofs of the statements in `PipelineWheelSpec`. -/

namespace AMDGPU.Pipeline

open Unroll Listing

namespace Period

variable {P : Period}

/-! ### Places with their number in the piece -/

def Placed (P : Period) (turns first size s idx : Nat) (e : Nat × Nat) : Prop :=
  ∃ v j, P.waves[e.1]? = some v ∧ j < size ∧ s = first + j ∧ idx < (P.chunk v turns s).length ∧
    e.2 = ((List.range' first j).flatMap (P.chunk v turns)).length + idx

theorem Placed.tagged {turns first size s idx : Nat} {e : Nat × Nat} (h : P.Placed turns first size s idx e) :
    ∃ r, P.Tagged turns first size s e r := by
  obtain ⟨v, j, known, low, same, short, place⟩ := h
  exact ⟨_, v, j, idx, known, low, same, List.getElem?_eq_getElem short, place⟩

theorem Tagged.placed {turns first size s : Nat} {e : Nat × Nat} {r : Act × Nat} (h : P.Tagged turns first size s e r) :
    ∃ idx, P.Placed turns first size s idx e := by
  obtain ⟨v, j, idx, known, low, same, get, place⟩ := h
  exact ⟨idx, v, j, known, low, same, (List.getElem?_eq_some_iff.1 get).1, place⟩

theorem mem_stops {turns first size : Nat} {r : Stop} : r ∈ P.stops turns first size ↔
    P.Placed turns first size r.piece r.idx r.at_ ∧ r.kind = kind turns r.piece := by
  obtain ⟨s, ⟨i, k⟩, c, idx⟩ := r
  simp only [stops, List.mem_flatMap, List.mem_map, List.mem_range, Prod.exists, List.mem_zipIdx_iff_getElem?, Stop.mk.injEq, Prod.mk.injEq, Placed]
  constructor
  · rintro ⟨v, _, known, j, low, _, short, rfl, ⟨rfl, rfl⟩, rfl, rfl⟩
    exact ⟨⟨v, j, known, low, rfl, short, rfl⟩, rfl⟩
  · rintro ⟨⟨v, j, known, low, rfl, short, rfl⟩, rfl⟩
    exact ⟨v, i, known, j, low, idx, short, rfl, ⟨rfl, rfl⟩, rfl, rfl⟩

variable {turns first size t long : Nat}

theorem Inside.placed_back (h : P.Inside turns first size t long) {s idx : Nat} {e : Nat × Nat} (place : P.Placed long 0 (long + 2) s idx e)
    (low : first + t ≤ s) (high : s < first + t + size) : ∃ e', e = P.up first t long e' ∧ P.Placed turns first size (s - t) idx e' := by
  obtain ⟨v, j, known, _, rfl, short, same⟩ := place
  rw [Nat.zero_add] at short low high ⊢
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le low
  have small : j < size := by omega
  rw [h.same v j small] at short
  refine ⟨(e.1, ((List.range' first j).flatMap (P.chunk v turns)).length + idx), ?_, v, j, known, small, by omega, ?_, rfl⟩
  · refine Prod.ext rfl ?_
    simp only [up, offset, known, same]
    rw [pieces_add _ 0 (first + t) j, List.length_append, Nat.zero_add, h.pieces v j (by omega), Nat.add_assoc]
  · rw [show first + t + j - t = first + j by omega]
    simpa [shift] using short

theorem Inside.placed (h : P.Inside turns first size t long) {s idx : Nat} {e : Nat × Nat} (place : P.Placed turns first size s idx e) :
    P.Placed long 0 (long + 2) (s + t) idx (P.up first t long e) := by
  obtain ⟨v, j, known, low, rfl, short, same⟩ := place
  have := h.room
  refine ⟨v, first + t + j, known, by omega, by omega, ?_, ?_⟩
  · rw [show first + j + t = first + t + j by omega, h.same v j low]
    simpa [shift] using short
  · simp only [up, offset, known, same]
    rw [pieces_add _ 0 (first + t) j, List.length_append, Nat.zero_add, h.pieces v j (by omega), Nat.add_assoc]

/-- Later actions of a wave. -/
theorem led_later {L : Listing} {i k : Nat} : ∀ {l : Nat}, k < l → (∃ r, L.row (i, l) = some r) → L.Led (i, k) (i, l)
  | l + 1, less, known => by
    obtain ⟨r, get⟩ := known
    have hop : L.Hop (i, l) (i, l + 1) := .inl ⟨rfl, by rw [get]; rfl⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 less with less | rfl
    · exact (led_later less (before_row get (Nat.lt_succ_self _))).tail hop
    · exact .single hop

/-- One action comes before the action in front of the other. -/
def Ahead (L : Listing) (a b : Nat × Nat) : Prop := b.2 ≠ 0 ∧ L.Led a (b.1, b.2 - 1)

theorem precedes_iff {L : Listing} {a b : Nat × Nat} {r : Act × Nat} (ha : L.row a = some r) (hb : ∀ k < b.2, ∃ r, L.row (b.1, k) = some r) :
    precedes (L.before L.sets) a b = true ↔ Ahead L a b := by
  simp only [precedes, Ahead, Bool.and_eq_true, bne_iff_ne]
  refine and_congr_right fun some_ => ?_
  obtain ⟨_, known⟩ := hb (b.2 - 1) (by omega)
  exact before_led ha known

theorem Inside.ahead (h : P.Inside turns first size t long) {a b : Nat × Nat} (path : Ahead (P.part turns first size) a b) :
    Ahead (P.listing long) (P.up first t long a) (P.up first t long b) := by
  obtain ⟨some_, path⟩ := path
  refine ⟨by simp only [up]; omega, ?_⟩
  have := h.led path
  simp only [up] at this ⊢
  rwa [show P.offset first t long b.1 + b.2 - 1 = P.offset first t long b.1 + (b.2 - 1) by omega]

/-! ### The work in order -/

theorem clash_iff {same : Bool} {a b : List Setup.Range} : clash same a b = true ↔ ∃ x ∈ a, ∃ y ∈ b, x.meets same y = true := by
  simp [clash]

theorem meets_comm (same : Bool) (a b : Setup.Range) : a.meets same b = b.meets same a := by
  rw [Bool.eq_iff_iff]
  obtain ⟨s, f, n, u⟩ := a
  obtain ⟨s', f', n', u'⟩ := b
  simp only [Setup.Range.meets, Bool.and_eq_true, decide_eq_true_eq]
  cases s <;> cases s' <;> cases u <;> cases u' <;> cases same <;> simp <;> tauto

theorem clash_comm (same : Bool) (a b : List Setup.Range) : clash same a b = clash same b a := by
  rw [Bool.eq_iff_iff, clash_iff, clash_iff]
  constructor <;> rintro ⟨x, hx, y, hy, h⟩ <;> exact ⟨y, hy, x, hx, by rwa [meets_comm]⟩

variable {D : Duty}

def count (P : Period) (turns first size i : Nat) : Nat := ((P.part turns first size).waves.getD i []).length

theorem row_low {L : Listing} {i k : Nat} (low : k < (L.waves.getD i []).length) : ∃ r, L.row (i, k) = some r := by
  cases known : L.waves[i]? with
  | none => simp [List.getD_eq_getElem?_getD, known] at low
  | some wave =>
    simp only [List.getD_eq_getElem?_getD, known, Option.getD_some] at low
    exact ⟨_, Option.bind_eq_some_iff.2 ⟨wave, known, List.getElem?_eq_getElem low⟩⟩

theorem low_row {L : Listing} {e : Nat × Nat} {r : Act × Nat} (h : L.row e = some r) : e.2 < (L.waves.getD e.1 []).length := by
  obtain ⟨wave, known, get⟩ := Option.bind_eq_some_iff.1 h
  simp only [List.getD_eq_getElem?_getD, known, Option.getD_some]
  exact (List.getElem?_eq_some_iff.1 get).1

theorem orderly_pair {ends : Bool} {some_ : Nat → Bool} (ok : P.orderly D turns first size ends some_ = true) {s idx s' idx' : Nat} {e e' : Nat × Nat}
    (here : P.Placed turns first size s idx e) (there : P.Placed turns first size s' idx' e') (in_ : some_ s = true) (le : s ≤ s') (other : e.1 ≠ e'.1)
    (meet : clash (D.near e.1 e'.1) (D.work e.1 (kind turns s) idx) (D.work e'.1 (kind turns s') idx') = true) :
    Ahead (P.part turns first size) e e' ∨ Ahead (P.part turns first size) e' e := by
  have all := List.all_eq_true.1 ok ⟨s, e, kind turns s, idx⟩ (mem_stops.2 ⟨here, rfl⟩)
  simp only [in_, Bool.not_true, Bool.false_or, Bool.and_eq_true] at all
  have all := List.all_eq_true.1 all.1 ⟨s', e', kind turns s', idx'⟩ (mem_stops.2 ⟨there, rfl⟩)
  obtain ⟨r, tag⟩ := here.tagged
  obtain ⟨r', tag'⟩ := there.tagged
  have row := row_tagged.2 ⟨s, tag⟩
  have row' := row_tagged.2 ⟨s', tag'⟩
  simp only [meet, Bool.not_true, Bool.or_false, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at all
  rw [precedes_iff row fun k low => before_row (k := e'.2) row' low, precedes_iff row' fun k low => before_row (k := e.2) row low] at all
  rcases all with ((h | h) | h) | h
  · omega
  · exact absurd h.symm other
  · exact .inl h
  · exact .inr h

theorem orderly_rest {some_ : Nat → Bool} (ok : P.orderly D turns first size true some_ = true) {s idx i : Nat} {e : Nat × Nat}
    (here : P.Placed turns first size s idx e) (in_ : some_ s = true) (low : i < P.waves.length) (other : e.1 ≠ i)
    (meet : clash (D.near e.1 i) (D.work e.1 (kind turns s) idx) (D.rest i) = true) :
    Ahead (P.part turns first size) e (i, P.count turns first size i) := by
  have all := List.all_eq_true.1 ok ⟨s, e, kind turns s, idx⟩ (mem_stops.2 ⟨here, rfl⟩)
  simp only [in_, Bool.not_true, Bool.false_or, Bool.and_eq_true] at all
  have all := List.all_eq_true.1 all.2 i (List.mem_range.2 low)
  obtain ⟨r, tag⟩ := here.tagged
  simp only [meet, Bool.not_true, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at all
  rcases all with h | h
  · exact absurd h.symm other
  · exact (precedes_iff (row_tagged.2 ⟨s, tag⟩) fun k low => row_low low).1 h

/-- The conditions of `apartCheck`. -/
structure Order (P : Period) (D : Duty) (width : Nat) : Prop where
  positive : 0 < width
  few : ∀ n < 2 * width + 1, P.orderly D n 0 (n + 2) true (fun _ => true) = true
  start : P.orderly D (2 * width + 1) 0 (2 * width + 1 + 1) false (· ≤ width) = true
  middle : P.orderly D (2 * width + 1) 1 (2 * width + 1) false (· == width + 1) = true
  final : P.orderly D (2 * width + 1) 1 (2 * width + 1 + 1) true (width + 2 ≤ ·) = true
  linked : P.linked D width = true
  alone : ∀ i < P.waves.length, ∀ j < P.waves.length, i ≠ j → ¬clash (D.near i j) (D.rest i) (D.rest j) = true
  near : ∀ i j, D.near i j = D.near j i

theorem kind_later {w : Nat} (s : Nat) (first_ : first = 0 → t = 0) (low : first ≤ s) (end_ : s ≤ w ∨ long = w + t) (bound : w + t ≤ long) :
    kind w s = kind long (s + t) := by
  by_cases zero : s = 0
  · have := first_ (by omega)
    subst zero this
    rfl
  · unfold kind
    split_ifs <;> first | rfl | omega

variable {width : Nat}

/-- Actions in pieces at most `width` apart. -/
theorem Order.close (O : P.Order D width) (le : 2 * width + 1 ≤ long) {s idx s' idx' : Nat} {e e' : Nat × Nat}
    (here : P.Placed long 0 (long + 2) s idx e) (there : P.Placed long 0 (long + 2) s' idx' e') (up_ : s ≤ s') (near : s' - 1 ≤ s - 1 + width)
    (other : e.1 ≠ e'.1) (meet : clash (D.near e.1 e'.1) (D.work e.1 (kind long s) idx) (D.work e'.1 (kind long s') idx') = true) :
    Ahead (P.listing long) e e' ∨ Ahead (P.listing long) e' e := by
  have := O.positive
  have bound := here.tagged.choose_spec.range
  have bound' := there.tagged.choose_spec.range
  have build {first size t : Nat} {ends : Bool} {some_ : Nat → Bool} (inside : P.Inside (2 * width + 1) first size t long)
      (ok : P.orderly D (2 * width + 1) first size ends some_ = true) (in_ : some_ (s - t) = true) (low : first + t ≤ s) (high : s' < first + t + size)
      (first_ : first = 0 → t = 0) (end_ : s' ≤ 2 * width + 1 + t ∨ long = 2 * width + 1 + t) (fits : 2 * width + 1 + t ≤ long) :
      Ahead (P.listing long) e e' ∨ Ahead (P.listing long) e' e := by
    obtain ⟨d, rfl, place⟩ := inside.placed_back here low (by omega)
    obtain ⟨d', rfl, place'⟩ := inside.placed_back there (by omega) high
    have kinds := kind_later (s - t) first_ (by omega) (w := 2 * width + 1) (long := long) (by omega) fits
    have kinds' := kind_later (s' - t) first_ (by omega) (w := 2 * width + 1) (long := long) (by omega) fits
    rw [Nat.sub_add_cancel (by omega)] at kinds kinds'
    rw [← kinds, ← kinds'] at meet
    exact (orderly_pair ok place place' in_ (by omega) other meet).imp inside.ahead inside.ahead
  by_cases early : s ≤ width
  · exact build (inside_start le) O.start (by simpa using early) (by omega) (by omega) (fun _ => rfl) (by omega) (by omega)
  by_cases late : width + 2 + (long - (2 * width + 1)) ≤ s
  · exact build (inside_end le) O.final (by simp only [decide_eq_true_eq]; omega) (by omega) (by omega) nofun (by omega) (by omega)
  · obtain ⟨t, rfl⟩ : ∃ t, s = width + 1 + t := ⟨s - (width + 1), by omega⟩
    exact build (inside_middle (t := t) (by omega)) O.middle (by simp) (by omega) (by omega) nofun (by omega) (by omega)

/-- Wave `i` of a run with something to do. -/
def weight (P : Period) (i kind : Nat) : Nat := match P.waves[i]? with
  | some v => (if kind = 0 then v.pre else if kind = 1 then v.body else v.post).length
  | none => 0

theorem Placed.weight {s idx : Nat} {e : Nat × Nat} (h : P.Placed turns first size s idx e) : idx < P.weight e.1 (kind turns s) := by
  obtain ⟨v, j, known, _, _, short, _⟩ := h
  simp only [Period.weight, known, kind]
  unfold chunk at short
  split at short
  · rename_i zero; simpa [zero] using short
  · rename_i some_
    split at short
    · rename_i early; simpa [some_, early, shift] using short
    · rename_i late; simpa [some_, late, shift] using short

theorem Order.link (O : P.Order D width) {i j : Nat} (hi : i < P.waves.length) (hj : j < P.waves.length) (other : i ≠ j)
    (distant_ : P.distant D i j = true) {t : Nat} (room : t + width ≤ long) :
    ∃ k l idx idx', P.Placed long 0 (long + 2) (t + 1) idx (i, k) ∧ P.Placed long 0 (long + 2) (t + width) idx' (j, l) ∧
      (P.listing long).Led (i, k) (j, l) := by
  have inside : P.Inside (2 * width + 1) 1 width t long := ⟨by omega, fun v j low => by
    have := chunk_later (P := P) (w := width) (long := long) (t := t) v (by omega) low
    rw [this]
    simp only [chunk]
    rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]⟩
  have all := List.all_eq_true.1 (List.all_eq_true.1 O.linked i (List.mem_range.2 hi)) j (List.mem_range.2 hj)
  simp only [distant_, Bool.not_true, Bool.or_false, Bool.or_eq_true, beq_iff_eq, List.any_eq_true, Bool.and_eq_true] at all
  obtain ⟨⟨_, ⟨_, k⟩, _, idx⟩, mem, ⟨rfl, rfl⟩, ⟨_, ⟨_, l⟩, _, idx'⟩, mem', ⟨rfl, rfl⟩, path⟩ := all.resolve_left other
  have place := (mem_stops.1 mem).1
  have place' := (mem_stops.1 mem').1
  obtain ⟨_, tag⟩ := place.tagged
  obtain ⟨_, tag'⟩ := place'.tagged
  have path := inside.led ((before_led (row_tagged.2 ⟨_, tag⟩) (row_tagged.2 ⟨_, tag'⟩)).1 path)
  have place := inside.placed place
  have place' := inside.placed place'
  simp only [Nat.add_comm _ t] at place place'
  exact ⟨_, _, idx, idx', place, place', path⟩

/-- Places in later pieces are later places. -/
theorem Placed.less {s s' idx idx' i k k' : Nat} (h : P.Placed turns first size s idx (i, k)) (h' : P.Placed turns first size s' idx' (i, k')) (less : s < s') :
    k < k' := by
  by_contra le
  obtain ⟨_, tag⟩ := h.tagged
  obtain ⟨_, tag'⟩ := h'.tagged
  have := tag'.mono tag (Nat.le_of_not_lt le)
  omega

theorem Placed.low {s idx : Nat} {e : Nat × Nat} (h : P.Placed turns first size s idx e) : e.1 < P.waves.length := by
  obtain ⟨_, _, known, _⟩ := h
  exact (List.getElem?_eq_some_iff.1 known).1

/-- From an action to the first ones of another wave some turns later. -/
theorem Order.leap (O : P.Order D width) {s idx j : Nat} {e : Nat × Nat} (here : P.Placed long 0 (long + 2) s idx e) (hj : j < P.waves.length)
    (other : e.1 ≠ j) (distant_ : P.distant D e.1 j = true) (room : s + width ≤ long) :
    ∃ l idx', P.Placed long 0 (long + 2) (s + width) idx' (j, l) ∧ (P.listing long).Led e (j, l) := by
  obtain ⟨k, l, idx₁, idx₂, place, place', path⟩ := O.link here.low hj other distant_ room
  refine ⟨l, idx₂, place', ?_⟩
  obtain ⟨r, tag⟩ := place.tagged
  exact (led_later (here.less place (Nat.lt_succ_self _)) ⟨r, row_tagged.2 ⟨_, tag⟩⟩).trans path

theorem led_end {L : Listing} {a : Nat × Nat} {j l m : Nat} (path : L.Led a (j, l)) (le : l < m) (known : ∃ r, L.row (j, m - 1) = some r) : Ahead L a (j, m) := by
  refine ⟨by omega, ?_⟩
  rcases Nat.lt_or_ge l (m - 1) with less | ge
  · exact path.trans (led_later less known)
  · obtain rfl : l = m - 1 := by omega
    exact path

theorem Order.far (O : P.Order D width) {s idx s' idx' : Nat} {e e' : Nat × Nat}
    (here : P.Placed long 0 (long + 2) s idx e) (there : P.Placed long 0 (long + 2) s' idx' e') (far : s - 1 + width < s' - 1) (other : e.1 ≠ e'.1)
    (meet : clash (D.near e.1 e'.1) (D.work e.1 (kind long s) idx) (D.work e'.1 (kind long s') idx') = true) : Ahead (P.listing long) e e' := by
  have := O.positive
  have bound' := there.tagged.choose_spec.range
  have distant_ : P.distant D e.1 e'.1 = true := by
    refine List.any_eq_true.2 ⟨(kind long s, kind long s'), ?_, ?_⟩
    · have one : kind long s = 0 ∨ kind long s = 1 := by
        unfold kind; split
        · exact .inl rfl
        · rw [ite_eq_left (by omega)]; exact .inr rfl
      have two : kind long s' = 1 ∨ kind long s' = 2 := by
        unfold kind; rw [ite_eq_right (by omega)]; split
        · exact .inl rfl
        · exact .inr rfl
      rcases one with one | one <;> rcases two with two | two <;> simp [one, two]
    · exact List.any_eq_true.2 ⟨idx, List.mem_range.2 here.weight, Bool.or_eq_true_iff.2 (.inl (List.any_eq_true.2 ⟨idx', List.mem_range.2 there.weight, meet⟩))⟩
  obtain ⟨l, _, place, path⟩ := O.leap here there.low other distant_ (by omega)
  obtain ⟨_, tag⟩ := there.tagged
  have less : l < e'.2 := place.less (i := e'.1) (k' := e'.2) there (by omega)
  exact led_end path less (before_row (k := e'.2) (row_tagged.2 ⟨_, tag⟩) (by omega))

/-- The work of two waves that clashes is in order, for every number of turns. -/
theorem Order.pair (O : P.Order D width) {s idx s' idx' : Nat} {e e' : Nat × Nat} (here : P.Placed long 0 (long + 2) s idx e)
    (there : P.Placed long 0 (long + 2) s' idx' e') (other : e.1 ≠ e'.1)
    (meet : clash (D.near e.1 e'.1) (D.work e.1 (kind long s) idx) (D.work e'.1 (kind long s') idx') = true) :
    Ahead (P.listing long) e e' ∨ Ahead (P.listing long) e' e := by
  wlog up_ : s ≤ s' generalizing s s' e e' idx idx'
  · exact (this there here (Ne.symm other) (by rwa [O.near, clash_comm]) (by omega)).symm
  by_cases low : long < 2 * width + 1
  · exact orderly_pair (O.few long low) here there rfl up_ other meet
  by_cases near : s' - 1 ≤ s - 1 + width
  · exact O.close (by omega) here there up_ near other meet
  · exact .inl (O.far here there (by omega) other meet)

theorem count_listing (le : 2 * width + 1 ≤ long) {i : Nat} (low : i < P.waves.length) :
    P.count long 0 (long + 2) i = P.offset 1 (long - (2 * width + 1)) long i + P.count (2 * width + 1) 1 (2 * width + 1 + 1) i := by
  have known := List.getElem?_eq_getElem low
  simp only [count, part, List.getD_eq_getElem?_getD, List.getElem?_map, known, Option.map_some, Option.getD_some, offset]
  rw [show long + 2 = 1 + (long - (2 * width + 1)) + (2 * width + 1 + 1) by omega, pieces_add, List.length_append, Nat.zero_add,
    (inside_end le).pieces _ _ le_rfl]

/-- Work that clashes with what another wave does at the end is done before. -/
theorem Order.last (O : P.Order D width) {s idx i : Nat} {e : Nat × Nat} (here : P.Placed long 0 (long + 2) s idx e) (low : i < P.waves.length)
    (other : e.1 ≠ i) (meet : clash (D.near e.1 i) (D.work e.1 (kind long s) idx) (D.rest i) = true) :
    Ahead (P.listing long) e (i, P.count long 0 (long + 2) i) := by
  have := O.positive
  have bound := here.tagged.choose_spec.range
  by_cases few : long < 2 * width + 1
  · exact orderly_rest (O.few long few) here rfl low other meet
  by_cases late : width + 2 + (long - (2 * width + 1)) ≤ s
  · have inside := inside_end (P := P) (Nat.le_of_not_lt few)
    obtain ⟨d, rfl, place⟩ := inside.placed_back here (by omega) (by omega)
    have kinds := kind_later (first := 1) (s - (long - (2 * width + 1))) nofun (by omega) (w := 2 * width + 1) (long := long)
      (t := long - (2 * width + 1)) (by omega) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at kinds
    rw [← kinds] at meet
    rw [count_listing (Nat.le_of_not_lt few) low]
    exact inside.ahead (orderly_rest O.final place (by simp only [decide_eq_true_eq]; omega) low other meet)
  · have distant_ : P.distant D e.1 i = true := by
      refine List.any_eq_true.2 ⟨(kind long s, 2), ?_, ?_⟩
      · unfold kind; split
        · simp
        · rw [ite_eq_left (by omega)]; simp
      · exact List.any_eq_true.2 ⟨idx, List.mem_range.2 here.weight, by simp [meet]⟩
    obtain ⟨l, _, place, path⟩ := O.leap here low other distant_ (by omega)
    obtain ⟨_, tag⟩ := place.tagged
    have less : l < P.count long 0 (long + 2) i := low_row (row_tagged.2 ⟨_, tag⟩)
    exact led_end path less (row_low (L := P.listing long) (by change _ < P.count long 0 (long + 2) i; omega))

/-- The work of two waves at the same bytes is in order. `k` and `l` may be the ends of their lists. -/
theorem Order.apart (O : P.Order D width) {W : Nat → Nat → List Setup.Range}
    (known : ∀ i k, i < P.waves.length → k < P.count long 0 (long + 2) i → ∃ s idx, P.Placed long 0 (long + 2) s idx (i, k) ∧ W i k = D.work i (kind long s) idx)
    (ends : ∀ i < P.waves.length, W i (P.count long 0 (long + 2) i) = D.rest i) {i j k l : Nat} (hi : i < P.waves.length) (hj : j < P.waves.length)
    (other : i ≠ j) (hk : k ≤ P.count long 0 (long + 2) i) (hl : l ≤ P.count long 0 (long + 2) j)
    (meet : clash (D.near i j) (W i k) (W j l) = true) : Ahead (P.listing long) (i, k) (j, l) ∨ Ahead (P.listing long) (j, l) (i, k) := by
  rcases Nat.lt_or_eq_of_le hk with hk | rfl <;> rcases Nat.lt_or_eq_of_le hl with hl | rfl
  · obtain ⟨s, idx, place, same⟩ := known i k hi hk
    obtain ⟨s', idx', place', same'⟩ := known j l hj hl
    rw [same, same'] at meet
    exact O.pair place place' other meet
  · obtain ⟨s, idx, place, same⟩ := known i k hi hk
    rw [same, ends j hj] at meet
    exact .inl (O.last place hj other meet)
  · obtain ⟨s, idx, place, same⟩ := known j l hj hl
    rw [same, ends i hi, O.near, clash_comm] at meet
    exact .inr (O.last place hi (Ne.symm other) meet)
  · rw [ends i hi, ends j hj] at meet
    exact absurd meet (O.alone i hi j hj other)

theorem order_of_check {width : Nat} (positive : 0 < width) (near : ∀ i j, D.near i j = D.near j i) (ok : P.apartCheck D width = true) : P.Order D width := by
  simp only [apartCheck, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨few, start⟩, middle⟩, final⟩, linked⟩, alone⟩ := ok
  refine ⟨positive, fun n low => List.all_eq_true.1 few n (List.mem_range.2 low), start, middle, final, linked, fun i hi j hj other => ?_, near⟩
  have := List.all_eq_true.1 (List.all_eq_true.1 alone i (List.mem_range.2 hi)) j (List.mem_range.2 hj)
  simpa [other] using this

end Period

/-! ### The program for one number of turns -/

theorem join_act (a x : List (List Copy × Act)) (z : List Copy) : Copied.join (a, []) (x, z) = (a ++ x, z) := by
  cases x with
  | nil => simp [Copied.join]
  | cons head rest => simp [Copied.join]

/-- The copies and actions of a wave with its loop. -/
theorem wheel_parts {pre body post : Plain} {index source : Nat} (first : pre.parts.2 = []) (second : body.parts.2 = []) (turns : Nat) :
    (Plain.seq pre (.seq (.loop index source turns body) post)).parts =
      (pre.parts.1 ++ ((List.range turns).flatMap (fun _ => body.parts.1) ++ post.parts.1), post.parts.2) := by
  have loop : (Plain.loop index source turns body).parts = ((List.range turns).flatMap (fun _ => body.parts.1), []) := by
    have same : body.parts = (body.parts.1, []) := by rw [← second]
    rw [Plain.parts]
    induction turns with
    | zero => rfl
    | succ turns ih =>
      rw [List.replicate_succ, List.foldr_cons, ih, same, join_act, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
  have one : pre.parts = (pre.parts.1, []) := by rw [← first]
  rw [Plain.parts, Plain.parts, loop, one, join_act, join_act]

theorem Plain.Good.add {Group : Type} {C : Counters Group} {g : Group} {facts : List (Nat × Word)} {source : Nat} (value : Word) {p : Plain} :
    ∀ {taken}, p.Good C g facts taken → p.spares source = true → p.Good C g ((source, value) :: facts) taken := by
  induction p with
  | act a => exact fun good _ => good
  | copies list => exact fun good _ => good
  | seq first second ih ih' =>
    intro taken good free
    obtain ⟨one, two⟩ := Bool.and_eq_true_iff.1 free
    exact ⟨ih good.1 one, ih' good.2 two⟩
  | loop counter source' turns body ih =>
    rintro taken ⟨low, high, own, other, known, small, good⟩ free
    obtain ⟨one, two⟩ := Bool.and_eq_true_iff.1 free
    refine ⟨low, high, own, ?_, List.mem_cons_of_mem _ known, small, ih good two⟩
    rw [List.map_cons, List.mem_cons, not_or]
    exact ⟨by simpa using one, other⟩

namespace Wheel

variable {groups waves : Nat} {W : Wheel groups waves}

theorem rows_fst (p : Plain) (nums : List Nat) : (p.rows nums).map Prod.fst = p.acts := by
  rw [Plain.rows, List.map_map]
  exact List.zipIdx_map_fst ..

theorem rows_length (p : Plain) (nums : List Nat) : (p.rows nums).length = p.parts.1.length := by simp [Plain.rows, Plain.acts]

/-- A list of actions is put together from the actions and their phases. -/
theorem zip_back (rows : Rows) : ((rows.map Prod.fst).zipIdx.map fun entry => (entry.1, (rows.map Prod.snd).getD entry.2 0)) = rows := by
  refine List.ext_getElem? fun k => ?_
  simp only [List.getElem?_map, List.getElem?_zipIdx, List.getD_eq_getElem?_getD]
  cases known : rows[k]? <;> simp [known]

/-- The three lists of a wave. -/
def track (W : Wheel groups waves) (i : Fin groups × Fin waves) : Track :=
  ⟨(W.pre i).rows (W.preNum i), (W.body i).rows (W.bodyNum i), (W.post i).rows (W.postNum i)⟩

theorem period_wave (k : Fin (groups * waves)) : W.period.waves[k.val]? = some (W.track (finProdFinEquiv.symm k)) := by
  have get : (List.finRange (groups * waves))[k.val]? = some k := by
    rw [List.getElem?_eq_getElem (by simp), List.getElem_finRange]; rfl
  simp only [period, List.getElem?_map, get, Option.map_some]
  rfl

theorem period_length : W.period.waves.length = groups * waves := by simp [period]

/-- The parts of a wave without loops. -/
structure Neat (W : Wheel groups waves) : Prop where
  pre : ∀ i, (W.pre i).parts.2 = []
  body : ∀ i, (W.body i).parts.2 = []

/-- The copies and actions of a piece. -/
def entries (W : Wheel groups waves) (i : Fin groups × Fin waves) (turns s : Nat) : List (List Copy × Act) :=
  (if Period.kind turns s = 0 then W.pre i else if Period.kind turns s = 1 then W.body i else W.post i).parts.1

theorem wave_entries (neat : W.Neat) (i : Fin groups × Fin waves) (turns : Nat) :
    ((W.turning turns).wave i).parts = ((List.range' 0 (turns + 2)).flatMap (W.entries i turns), (W.post i).parts.2) := by
  refine (wheel_parts (neat.pre i) (neat.body i) turns).trans (Prod.ext ?_ rfl)
  rw [show turns + 2 = 1 + turns + 1 by omega, pieces_add, pieces_add, List.append_assoc]
  refine congrArg₂ _ ?_ (congrArg₂ _ ?_ ?_)
  · simp [entries, Period.kind]
  · rw [List.range'_eq_map_range, List.flatMap_map]
    refine List.flatMap_congr fun j mem => ?_
    have := List.mem_range.1 mem
    have kind : Period.kind turns (0 + 1 + j) = 1 := by
      unfold Period.kind
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    simp only [entries, kind]
    rfl
  · have kind : Period.kind turns (0 + (1 + turns)) = 2 := by
      unfold Period.kind
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    simp only [List.range'_one, List.flatMap_singleton, entries, kind]
    rfl

theorem chunk_entries (i : Fin groups × Fin waves) (turns s : Nat) :
    (W.period.chunk (W.track i) turns s).map Prod.fst = (W.entries i turns s).map Prod.snd := by
  have shift (t : Nat) (rows : Rows) : (W.period.shift t rows).map Prod.fst = rows.map Prod.fst := by simp [Period.shift, Function.comp_def]
  unfold Period.chunk entries Period.kind
  by_cases zero : s = 0
  · simp [zero, track, rows_fst, Plain.acts]
  · by_cases low : s ≤ turns <;> simp [zero, low, shift, track, rows_fst, Plain.acts]

theorem chunk_length (i : Fin groups × Fin waves) (turns s : Nat) : (W.period.chunk (W.track i) turns s).length = (W.entries i turns s).length := by
  simpa using congrArg List.length (W.chunk_entries i turns s)

theorem run_acts (neat : W.Neat) (i : Fin groups × Fin waves) (turns : Nat) :
    ((List.range' 0 (turns + 2)).flatMap (W.period.chunk (W.track i) turns)).map Prod.fst = ((W.turning turns).wave i).acts := by
  rw [Plain.acts, wave_entries neat, List.map_flatMap, List.map_flatMap]
  exact List.flatMap_congr fun s _ => chunk_entries i turns s

theorem listing_wave (k : Fin (groups * waves)) (turns : Nat) :
    (W.period.listing turns).waves[k.val]? = some ((List.range' 0 (turns + 2)).flatMap (W.period.chunk (W.track (finProdFinEquiv.symm k)) turns)) := by
  simp [Period.listing, Period.part, period_wave]

theorem turning_listing (neat : W.Neat) (turns : Nat) : (W.turning turns).listing = W.period.listing turns := by
  have waves_ : (W.turning turns).listing.waves = (W.period.listing turns).waves := by
    refine List.ext_getElem? fun n => ?_
    by_cases low : n < groups * waves
    · have get : (List.finRange (groups * waves))[n]? = some ⟨n, low⟩ := by
        rw [List.getElem?_eq_getElem (by simpa using low), List.getElem_finRange]; rfl
      have wave := listing_wave (W := W) ⟨n, low⟩ turns
      rw [wave]
      simp only [Setup.listing, List.getElem?_map, get, Option.map_some, Option.some.injEq, turning, Equiv.apply_symm_apply,
        List.getD_eq_getElem?_getD, wave, Option.getD_some]
      have acts := run_acts neat (finProdFinEquiv.symm ⟨n, low⟩) turns
      simp only [turning] at acts
      rw [← acts]
      simpa only [List.getD_eq_getElem?_getD, List.getElem?_map] using zip_back ((List.range' 0 (turns + 2)).flatMap (W.period.chunk (W.track (finProdFinEquiv.symm ⟨n, low⟩)) turns))
    · rw [List.getElem?_eq_none (by simpa [Setup.listing] using Nat.le_of_not_lt low),
        List.getElem?_eq_none (by simpa [Period.listing, Period.part, period_length] using Nat.le_of_not_lt low)]
  have rest : (W.turning turns).listing = ⟨(W.turning turns).listing.waves, (W.period.listing turns).need, (W.period.listing turns).phases⟩ := rfl
  rw [rest, waves_]

/-! ### The bytes -/

/-- The ranges of wave `i` after `k` actions, by numbers. -/
def busy (W : Wheel groups waves) (turns i k : Nat) : List Setup.Range :=
  if low : i < groups * waves then (W.turning turns).ranges (finProdFinEquiv.symm ⟨i, low⟩) k else []

theorem run_count (neat : W.Neat) (k : Fin (groups * waves)) (turns : Nat) :
    W.period.count turns 0 (turns + 2) k = ((W.turning turns).wave (finProdFinEquiv.symm k)).parts.1.length := by
  have := listing_wave (W := W) k turns
  unfold Period.listing at this
  rw [Period.count, List.getD_eq_getElem?_getD, this, Option.getD_some, ← List.length_map (f := Prod.fst), run_acts neat, Plain.acts, List.length_map]

theorem busy_work (neat : W.Neat) (turns i k : Nat) (hi : i < W.period.waves.length) (hk : k < W.period.count turns 0 (turns + 2) i) :
    ∃ s idx, W.period.Placed turns 0 (turns + 2) s idx (i, k) ∧ W.busy turns i k = W.duty.work i (Period.kind turns s) idx := by
  rw [period_length] at hi
  have count := run_count neat ⟨i, hi⟩ turns
  simp only at count
  rw [count, wave_entries neat] at hk
  obtain ⟨entry, get⟩ : ∃ entry, ((List.range' 0 (turns + 2)).flatMap (W.entries (finProdFinEquiv.symm ⟨i, hi⟩) turns))[k]? = some entry :=
    ⟨_, List.getElem?_eq_getElem hk⟩
  obtain ⟨j, idx, low, piece, same⟩ := (pieces_get ..).1 get
  have wave := period_wave (W := W) ⟨i, hi⟩
  refine ⟨0 + j, idx, ⟨_, j, wave, low, rfl, ?_, ?_⟩, ?_⟩
  · rw [chunk_length]; exact (List.getElem?_eq_some_iff.1 piece).1
  · rw [same]
    have lengths : (fun s => (W.period.chunk (W.track (finProdFinEquiv.symm ⟨i, hi⟩)) turns s).length) =
        fun s => (W.entries (finProdFinEquiv.symm ⟨i, hi⟩) turns s).length := funext fun s => chunk_length _ turns s
    rw [List.length_flatMap, List.length_flatMap, lengths]
  · have known : ((W.turning turns).wave (finProdFinEquiv.symm ⟨i, hi⟩)).parts.1[k]? = some entry := by rw [wave_entries neat]; exact get
    simp only [busy, hi, duty, dite_true, Setup.ranges, Plain.copiesAt, Plain.acts, List.getElem?_map, known, Option.map_some, Option.getD_some,
      Option.toList_some]
    change _ = match (W.entries (finProdFinEquiv.symm ⟨i, hi⟩) turns (0 + j))[idx]? with
      | some entry => _
      | none => _
    rw [piece]
    rfl

theorem busy_rest (neat : W.Neat) (turns i : Nat) (hi : i < W.period.waves.length) :
    W.busy turns i (W.period.count turns 0 (turns + 2) i) = W.duty.rest i := by
  rw [period_length] at hi
  have count := run_count neat ⟨i, hi⟩ turns
  simp only at count
  have none : ((W.turning turns).wave (finProdFinEquiv.symm ⟨i, hi⟩)).parts.1[W.period.count turns 0 (turns + 2) i]? = none :=
    List.getElem?_eq_none count.ge
  simp only [busy, hi, duty, dite_true, Setup.ranges, Plain.copiesAt, Plain.acts, List.getElem?_map, none, Option.map_none, Option.getD_none,
    Option.toList_none, List.append_nil]
  rw [wave_entries neat]
  rfl

/-- The bytes that the waves use are apart, for every number of turns. -/
theorem apart_of {width : Nat} (neat : W.Neat) (plan : W.period.check width = true) (apart : W.period.apartCheck W.duty width = true) (turns : Nat) :
    ∀ i j k l space byte a b, i ≠ j → k ≤ ((W.turning turns).wave ((W.turning turns).site i)).acts.length →
      l ≤ ((W.turning turns).wave ((W.turning turns).site j)).acts.length →
      (space = .lds → ((W.turning turns).site i).1 = ((W.turning turns).site j).1) → (W.turning turns).uses i k space byte a →
      (W.turning turns).uses j l space byte b → a.Clashes b →
      Apart (W.turning turns).listing.model (W.turning turns).listing.plan (i, k) (j, l) ∨
        Apart (W.turning turns).listing.model (W.turning turns).listing.plan (j, l) (i, k) := by
  have same := turning_listing neat turns
  have positive : 0 < width := by
    simp only [Period.check, Bool.and_eq_true, decide_eq_true_eq] at plan
    exact plan.1.1.1.1.1.1
  have order : W.period.Order W.duty width := Period.order_of_check positive (fun i j => by
    rw [Bool.eq_iff_iff]; simp only [duty, beq_iff_eq]; exact eq_comm) apart
  intro i j k l space byte a b other hk hl near first second clash
  have low (i : (W.turning turns).Index) : i.val < groups * waves := by have := i.isLt; simpa [Setup.listing] using this
  have site (i : (W.turning turns).Index) : (W.turning turns).site i = finProdFinEquiv.symm ⟨i.val, low i⟩ := rfl
  have busy_ (i : (W.turning turns).Index) (k : Nat) : W.busy turns i.val k = (W.turning turns).ranges ((W.turning turns).site i) k := by
    rw [site, busy, dite_eq_left (low i)]
  obtain ⟨x, mx, sx, lx, hx, ux⟩ := (ranges_iff ..).1 first
  obtain ⟨y, my, sy, ly, hy, uy⟩ := (ranges_iff ..).1 second
  have counts (i : (W.turning turns).Index) : ((W.turning turns).wave ((W.turning turns).site i)).acts.length = W.period.count turns 0 (turns + 2) i.val := by
    have := run_count neat ⟨i.val, low i⟩ turns
    rw [site, Plain.acts, List.length_map]
    exact this.symm
  have length : W.period.waves.length = groups * waves := period_length
  have group (i : (W.turning turns).Index) : (((W.turning turns).site i).1).val = i.val / waves := rfl
  have meet : Period.clash (W.duty.near i.val j.val) (W.busy turns i.val k) (W.busy turns j.val l) = true := by
    rw [busy_, busy_]
    refine Period.clash_iff.2 ⟨x, mx, y, my, (meets_iff (ranges_some mx) (ranges_some my)).2 ⟨sx.trans sy.symm, fun lds => ?_, ⟨byte, ⟨lx, hx⟩, ly, hy⟩, .inl ?_⟩⟩
    · have := congrArg Fin.val (near (sx.symm.trans lds))
      rw [group, group] at this
      simpa [duty] using this
    · rw [ux, uy]; exact clash
  have := order.apart (fun i k => busy_work neat turns i k) (busy_rest neat turns) (by rw [length]; exact low i) (by rw [length]; exact low j)
    (fun h => other (Fin.ext h)) (by rw [← counts]; exact hk) (by rw [← counts]; exact hl) meet
  rw [← same] at this
  have back {i j : (W.turning turns).Index} {k l : Nat} (h : Period.Ahead (W.turning turns).listing (i.val, k) (j.val, l)) :
      Apart (W.turning turns).listing.model (W.turning turns).listing.plan (i, k) (j, l) :=
    ⟨l - 1, by have := h.1; simp only at this ⊢; omega, (led_before (a := (i, k)) (b := (j, l - 1))).1 h.2⟩
  exact this.imp back back

theorem right_of_check {width : Nat} (ok : W.check width = true) {turns : Nat} (small : turns < 2 ^ 32) : (W.turning turns).Right := by
  simp only [check, Bool.and_eq_true, counters_iff, List.all_eq_true, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and, good_iff, lays_iff, agree_iff,
    decide_eq_true_eq, bne_iff_ne, Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem, List.isEmpty_iff] at ok
  obtain ⟨⟨⟨fits, all⟩, plan⟩, apart⟩ := ok
  have each (i : Fin groups × Fin waves) := all i ⟨i.1, i.2, rfl⟩
  have neat : W.Neat := ⟨fun i => (each i).1.2.1, fun i => (each i).1.2.2⟩
  have same := turning_listing neat turns
  refine ⟨fits, fun i fact mem => ?_, fun i => (each i).1.1.1.1.1.2.1.cons (by simpa using (each i).1.1.1.1.1.2.2), fun i => ?_, fun i => (each i).2, same ▸ period_expected _ _ plan turns, apart_of neat plan apart turns⟩
  · rcases List.mem_cons.1 mem with rfl | mem
    · exact (each i).1.1.1.1.1.1 (W.source, 0) List.mem_cons_self
    · exact (each i).1.1.1.1.1.1 fact (List.mem_cons_of_mem _ mem)
  · obtain ⟨⟨⟨⟨⟨_, ⟨⟨low, high⟩, other⟩, free⟩, ⟨pre, body⟩, post⟩, ⟨one, two⟩, three⟩, _⟩, _⟩ := each i
    refine ⟨pre.add _ one, ⟨low, high, List.not_mem_nil, ?_, List.mem_cons_self, small, body.add _ two⟩, post.add _ three⟩
    change W.index ∉ (W.source, _).1 :: (W.facts i).map Prod.fst
    exact fun mem => (List.mem_cons.1 mem).elim other fun mem => free (by simpa using mem)

end Wheel

theorem wheel_expected : WheelExpected := fun _ _ _ _ ok _ small => Wheel.right_of_check ok small

theorem wheel_ends_expected : WheelEndsExpected := fun _ _ _ _ ok _ small _ begins => right_ends (Wheel.right_of_check ok small) begins

theorem wheel_begins_expected : WheelBeginsExpected := fun _ _ _ _ ok _ small => right_starts (Wheel.right_of_check ok small)

/-- A check of a list of examples, one evaluation for each. -/
theorem map_eq_replicate_of_parts {α β : Type} {f : α → β} {value : β} {list : List α} {n : Nat} (length : list.length = n)
    (parts : ∀ k < n, list[k]?.map f = some value) : list.map f = List.replicate n value := by
  refine List.ext_getElem? fun k => ?_
  rw [List.getElem?_map, List.getElem?_replicate]
  split
  · exact parts k ‹_›
  · rw [List.getElem?_eq_none (by omega), Option.map_none]

theorem accepted_wheel_0 : acceptedWheels[0]?.map (·.check 2) = some true := by decide +kernel
theorem accepted_wheel_1 : acceptedWheels[1]?.map (·.check 2) = some true := by decide +kernel
theorem accepted_wheel_2 : acceptedWheels[2]?.map (·.check 2) = some true := by decide +kernel
theorem accepted_wheel_3 : acceptedWheels[3]?.map (·.check 2) = some true := by decide +kernel
theorem accepted_wheel_4 : acceptedWheels[4]?.map (·.check 2) = some true := by decide +kernel

theorem accepted_wheels : acceptedWheels.map (·.check 2) = List.replicate 5 true := by
  refine map_eq_replicate_of_parts (by decide +kernel) fun k small => ?_
  match k, small with
  | 0, _ => exact accepted_wheel_0
  | 1, _ => exact accepted_wheel_1
  | 2, _ => exact accepted_wheel_2
  | 3, _ => exact accepted_wheel_3
  | 4, _ => exact accepted_wheel_4

theorem refused_wheels : refusedWheels.map (·.check 2) = List.replicate 11 false := by
  refine map_eq_replicate_of_parts (by decide +kernel) fun k small => ?_
  match k, small with
  | 0, _ => decide +kernel
  | 1, _ => decide +kernel
  | 2, _ => decide +kernel
  | 3, _ => decide +kernel
  | 4, _ => decide +kernel
  | 5, _ => decide +kernel
  | 6, _ => decide +kernel
  | 7, _ => decide +kernel
  | 8, _ => decide +kernel
  | 9, _ => decide +kernel
  | 10, _ => decide +kernel

theorem wheel_cases_expected : WheelCasesExpected := ⟨accepted_wheels, refused_wheels⟩

end AMDGPU.Pipeline
