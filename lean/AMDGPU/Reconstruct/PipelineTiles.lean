import AMDGPU.Reconstruct.PipelineArrive
import AMDGPU.Reconstruct.PipelineCopy
import AMDGPU.Reconstruct.PipelineCode

/-! Proofs of the statements on tiles in `PipelineCopySpec`. -/

set_option linter.unusedSectionVars false

namespace AMDGPU.Pipeline

open Lowering.Rows Rings Model

variable {Group : Type} [DecidableEq Group] {waves : Nat} {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ### The order of the uses of a slot -/

section Order

variable {R : Rings ι} {rank : ι → Job → Nat}

theorem apart_sooner (O : R.Ordered rank) {p c : ι} {r n m a b : Nat} (same : n % R.slots r = m % R.slots r) (le : n ≤ m)
    (fill : R.At p a (.fill r n)) (take : R.At c b (.take r m)) : Apart R.model R.plan (p, a) (c, b + 1) :=
  ⟨b, rfl, (slots_expected _ R rank O p c r n m a b same).1 le fill take⟩

theorem apart_later (O : R.Ordered rank) {p c : ι} {r n m a b : Nat} (same : n % R.slots r = m % R.slots r) (less : m < n)
    (fill : R.At p a (.fill r n)) (take : R.At c b (.take r m)) : Apart R.model R.plan (c, b + 1) (p, a) := by
  obtain ⟨consumer, inside⟩ := (O.take c r m).mp take.mem
  obtain ⟨producer, inside'⟩ := (O.fill p r n).mp fill.mem
  obtain ⟨f, free⟩ := find ((O.free c r m).mpr ⟨consumer, inside⟩)
  have room : R.slots r ≤ n := by
    have := Nat.mod_add_div n (R.slots r)
    have := Nat.mod_add_div m (R.slots r)
    by_contra small
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at same
    omega
  obtain ⟨q, reserve⟩ := find ((O.reserve p r n).mpr ⟨producer, room, inside'⟩)
  have order := (slots_expected _ R rank O p c r n m q f same).2 less free reserve
  have first : b < f := O.place take free (O.usage c r m consumer inside)
  have last : q < a := O.place reserve fill (O.filling p r n producer room inside')
  refine ⟨a - 1, by simp only; omega, ?_⟩
  have left : R.model.Before R.plan (c, b + 1) (p, q) := by
    rcases Nat.lt_or_ge (b + 1) f with more | le
    · exact (before_lt more free.inside).trans order
    · rw [show b + 1 = f by omega]; exact order
  rcases Nat.lt_or_ge q (a - 1) with more | le
  · exact left.trans (before_lt more (lt_of_le_of_lt (Nat.sub_le _ _) fill.inside))
  · rw [show a - 1 = q by omega]; exact left

/-- The items of one slot are filled in their order. -/
theorem fill_order (O : R.Ordered rank) {p c : ι} {r n m a a' : Nat} (same : n % R.slots r = m % R.slots r) (less : m < n)
    (fill : R.At p a (.fill r n)) (fill' : R.At p a' (.fill r m)) {b : Nat} (take : R.At c b (.take r m)) : a' < a := by
  obtain ⟨consumer, inside⟩ := (O.take c r m).mp take.mem
  by_contra late
  have order := (apart_later O same less fill take)
  obtain ⟨last, here, before⟩ := order
  have first := (slots_expected _ R rank O p c r m m a' b rfl).1 le_rfl fill' take
  simp only at here
  obtain ⟨rk, acyclic⟩ := O.scheduled.acyclic
  have up : ∀ {x y}, R.model.Before R.plan x y → rk x < rk y := by
    intro x y path
    induction path with
    | single edge => exact acyclic _ _ edge
    | tail _ edge ih => exact ih.trans (acyclic _ _ edge)
  have one : rk (p, a') < rk (c, b) := up first
  have two : rk (c, b + 1) < rk (p, last) := up before
  have three : rk (c, b) < rk (c, b + 1) := by
    refine up (before_lt (Nat.lt_succ_self _) ?_)
    obtain ⟨f, free⟩ := find ((O.free c r m).mpr ⟨consumer, inside⟩)
    exact lt_of_le_of_lt (Nat.succ_le_of_lt (O.place take free (O.usage c r m consumer inside))) free.inside
  have four : rk (p, last) < rk (p, a') := up (before_lt (by omega) fill'.inside)
  omega

end Order

/-! ### What the copies use -/

variable {S : Streams ι} {T : Tiles ι} {C : Counters Group}

def InTile (place parts byte : Nat) : Prop := place ≤ byte ∧ byte < place + 256 * parts

/-- The bytes that wave `i` uses after `k` actions. -/
inductive Using (S : Streams ι) (T : Tiles ι) (i : ι) (k : Nat) : Space → Nat → Use → Prop
  | slotRead {b r n p byte} (here : k = b + 1) (at_ : S.program.At i b (.take r n)) (from_ : S.producer p r = true) (inside : InTile (T.slot r (n % S.slots r) p) (T.parts r) byte) :
      Using S T i k .lds byte .read
  | sinkWrite {b r n p byte} (here : k = b + 1) (at_ : S.program.At i b (.take r n)) (from_ : S.producer p r = true) (inside : InTile (T.sink i r n p) (T.parts r) byte) :
      Using S T i k .global byte .write
  | sourceRead {r n byte} (at_ : S.program.At i k (.fill r n)) (inside : InTile (T.source r n i) (T.parts r) byte) : Using S T i k .global byte .read
  | slotWrite {r n byte} (at_ : S.program.At i k (.fill r n)) (inside : InTile (T.slot r (n % S.slots r) i) (T.parts r) byte) :
      Using S T i k .lds byte .write

/-- The copies of a wave. -/
theorem copy_cases {i : ι} {k : Nat} {c : Copy} (member : c ∈ T.list S i k) :
    (∃ b r n p q, k = b + 1 ∧ S.program.At i b (.take r n) ∧ S.producer p r = true ∧ q < T.parts r ∧
        c = ⟨.lds, T.slot r (n % S.slots r) p + 256 * q, .global, T.sink i r n p + 256 * q⟩) ∨
      ∃ r n q, S.program.At i k (.fill r n) ∧ q < T.parts r ∧ c = ⟨.global, T.source r n i + 256 * q, .lds, T.slot r (n % S.slots r) i + 256 * q⟩ := by
  rcases List.mem_append.mp member with member | member
  · split_ifs at member with zero
    · cases member
    · unfold Tiles.get at member
      split at member
      · rename_i r n at_
        obtain ⟨⟨p, q⟩, chosen, rfl⟩ := List.mem_map.mp member
        obtain ⟨chosen, piece⟩ := List.mem_product.mp chosen
        exact .inl ⟨k - 1, r, n, p, q, by omega, at_, (Finset.mem_filter.mp (Finset.mem_toList.mp chosen)).2, List.mem_range.mp piece, rfl⟩
      · cases member
  · unfold Tiles.give at member
    split at member
    · rename_i r n at_
      obtain ⟨q, piece, rfl⟩ := List.mem_map.mp member
      exact .inr ⟨r, n, q, at_, List.mem_range.mp piece, rfl⟩
    · cases member

theorem using_of_copies {i : ι} {k : Nat} {space : Space} {byte : Nat} {use : Use} (h : copiesUse (T.list S i k) space byte use) :
    Using S T i k space byte use := by
  obtain ⟨c, member, uses⟩ := h
  rcases copy_cases member with ⟨b, r, n, p, q, here, at_, from_, piece, rfl⟩ | ⟨r, n, q, at_, piece, rfl⟩ <;>
    rcases uses with ⟨rfl, rfl, low, high⟩ | ⟨rfl, rfl, low, high⟩ <;> dsimp only at low high
  · exact .slotRead here at_ from_ ⟨by omega, by omega⟩
  · exact .sinkWrite here at_ from_ ⟨by omega, by omega⟩
  · exact .sourceRead at_ ⟨by omega, by omega⟩
  · exact .slotWrite at_ ⟨by omega, by omega⟩

theorem Streams.ring_take {i : ι} {k r n : Nat} (h : S.program.At i k (.take r n)) : r < S.rings ∧ n < S.total r :=
  S.items_iff.mp (S.take_mem.mp h.mem).2

theorem Streams.ring_fill {i : ι} {k r n : Nat} (h : S.program.At i k (.fill r n)) : r < S.rings ∧ n < S.total r :=
  S.items_iff.mp (S.fill_mem.mp h.mem).2

theorem copies_good (valid : S.Valid) (apart : T.Apart S C) (g : Group) (i : ι) (k : Nat) :
    ∀ c ∈ T.list S i k, c.Fits ∧ c.Clear C g := by
  intro c member
  rcases copy_cases member with ⟨b, r, n, p, q, here, at_, from_, piece, rfl⟩ | ⟨r, n, q, at_, piece, rfl⟩
  · obtain ⟨ring, item⟩ := S.ring_take at_
    have slot := Nat.mod_lt n (valid.slots r)
    have reached := apart.reached r ring q piece
    refine ⟨⟨reached.1 _ slot p, (reached.2 n item p).2 i⟩, fun o known _ same => ?_⟩
    have far := apart.counters o known r ring
    split_ifs at same far with home
    have := (far n item p).2 i
    dsimp only; omega
  · obtain ⟨ring, item⟩ := S.ring_fill at_
    have slot := Nat.mod_lt n (valid.slots r)
    have reached := apart.reached r ring q piece
    refine ⟨⟨(reached.2 n item i).1, reached.1 _ slot i⟩, fun o known _ same => ?_⟩
    have far := apart.counters o known r ring
    split_ifs at same far with home
    have := far _ slot i
    dsimp only; omega

/-- A tile in use has no byte of a counter in the same memory. -/
theorem using_no_counter (valid : S.Valid) (apart : T.Apart S C) {i : ι} {k : Nat} {space : Space} {byte : Nat} {use : Use}
    (using_ : Using S T i k space byte use) {o : Nat} (known : o < C.number) (here : space = if (C.home o).isSome then .lds else .global)
    (low : C.place o ≤ byte) (high : byte < C.place o + 4) : False := by
  cases using_ with
  | @slotRead b r n p _ _ at_ _ inside =>
    obtain ⟨ring, item⟩ := S.ring_take at_
    have far := apart.counters o known r ring
    split_ifs at here far
    have := far _ (Nat.mod_lt n (valid.slots r)) p
    have := inside.1; have := inside.2; omega
  | @sinkWrite b r n p _ _ at_ _ inside =>
    obtain ⟨ring, item⟩ := S.ring_take at_
    have far := apart.counters o known r ring
    split_ifs at here far
    have := (far n item p).2 i
    have := inside.1; have := inside.2; omega
  | @sourceRead r n _ at_ inside =>
    obtain ⟨ring, item⟩ := S.ring_fill at_
    have far := apart.counters o known r ring
    split_ifs at here far
    have := (far n item i).1
    have := inside.1; have := inside.2; omega
  | @slotWrite r n _ at_ inside =>
    obtain ⟨ring, item⟩ := S.ring_fill at_
    have far := apart.counters o known r ring
    split_ifs at here far
    have := far _ (Nat.mod_lt n (valid.slots r)) i
    have := inside.1; have := inside.2; omega

/-- Bytes of two slots are the same only if the slots are. -/
theorem slot_same (valid : S.Valid) (apart : T.Apart S C) {r n r' n' byte : Nat} {p p' : ι} (ring : r < S.rings) (ring' : r' < S.rings)
    (inside : InTile (T.slot r (n % S.slots r) p) (T.parts r) byte) (inside' : InTile (T.slot r' (n' % S.slots r') p') (T.parts r') byte) :
    r = r' ∧ n % S.slots r = n' % S.slots r' ∧ p = p' := by
  by_contra other
  have far := apart.slots r ring _ (Nat.mod_lt n (valid.slots r)) p r' ring' _ (Nat.mod_lt n' (valid.slots r')) p' fun same => other
    ⟨congrArg (·.1) same, congrArg (·.2.1) same, congrArg (·.2.2) same⟩
  have := inside.1; have := inside.2; have := inside'.1; have := inside'.2
  unfold Blocks at far
  omega

theorem using_planned (valid : S.Valid) (apart : T.Apart S C) {i j : ι} {k l : Nat} {space : Space} {byte : Nat} {a b : Use} (other : i ≠ j)
    (first : Using S T i k space byte a) (second : Using S T j l space byte b) (clash : a.Clashes b) :
    Apart S.program.model S.program.plan (i, k) (j, l) ∨ Apart S.program.model S.program.plan (j, l) (i, k) := by
  have O := Streams.ordered valid
  have slots {p c : ι} {u v r n r' n' q : Nat} {p' : ι} (fill : S.program.At p u (.fill r n)) (here : v = q + 1)
      (take : S.program.At c q (.take r' n')) (inside : InTile (T.slot r (n % S.slots r) p) (T.parts r) byte)
      (inside' : InTile (T.slot r' (n' % S.slots r') p') (T.parts r') byte) :
      Apart S.program.model S.program.plan (p, u) (c, v) ∨ Apart S.program.model S.program.plan (c, v) (p, u) := by
    subst here
    obtain ⟨rfl, same, -⟩ := slot_same valid apart (S.ring_fill fill).1 (S.ring_take take).1 inside inside'
    rcases Nat.lt_or_ge n' n with less | le
    · exact .inr (apart_later O same less fill take)
    · exact .inl (apart_sooner O same le fill take)
  cases first with
  | slotRead =>
    cases second with
    | slotRead => exact absurd rfl clash.1
    | slotWrite => exact absurd rfl clash.1
  | sourceRead =>
    cases second with
    | sourceRead => exact absurd rfl clash.1
    | sinkWrite => exact absurd rfl clash.1
  | @sinkWrite b r n p _ here at_ _ inside =>
    obtain ⟨ring, item⟩ := S.ring_take at_
    cases second with
    | @sinkWrite b' r' n' p' _ here' at' _ inside' =>
      have := apart.sinks i r ring n item p j r' (S.ring_take at').1 n' (S.ring_take at').2 p' other
      have := inside.1; have := inside.2; have := inside'.1; have := inside'.2
      unfold Blocks at *; omega
    | @sourceRead r' n' _ at' inside' =>
      have := apart.sources r' (S.ring_fill at').1 n' (S.ring_fill at').2 j i r ring n item p
      have := inside.1; have := inside.2; have := inside'.1; have := inside'.2
      unfold Blocks at *; omega
  | @slotWrite r n _ at_ inside =>
    cases second with
    | slotRead here take _ inside' => exact slots at_ here take inside inside'
    | @slotWrite r' n' _ at' inside' =>
      exact absurd (slot_same valid apart (S.ring_fill at_).1 (S.ring_fill at').1 inside inside').2.2 other

/-! ### The copies in an execution -/

abbrev tileUses (S : Streams ι) (T : Tiles ι) (C : Counters Group) : ι → Nat → Space → Nat → Use → Prop :=
  workUses C (fun i k => copiesUse (T.list S i k)) S.program.model.prog

/-- The copies that take a tile. Those behind it have other places. -/
theorem list_take {c p : ι} {b r n q : Nat} (take : S.program.At c b (.take r n)) (from_ : S.producer p r = true) (piece : q < T.parts r) :
    ∃ before after, T.list S c (b + 1) =
        before ++ ⟨.lds, T.slot r (n % S.slots r) p + 256 * q, .global, T.sink c r n p + 256 * q⟩ :: after ∧
      ∀ c' ∈ after, c'.target = .lds ∨ ∃ p' q', (p', q') ≠ (p, q) ∧ S.producer p' r = true ∧ q' < T.parts r ∧
        c'.last = T.sink c r n p' + 256 * q' := by
  let pieces := (Finset.univ.filter fun p => S.producer p r = true).toList.product (List.range (T.parts r))
  have chosen {x : ι × Nat} : x ∈ pieces ↔ S.producer x.1 r = true ∧ x.2 < T.parts r := by
    obtain ⟨p, q⟩ := x
    simp [pieces, List.mem_product]
  have once : pieces.Nodup := (Finset.nodup_toList _).product List.nodup_range
  obtain ⟨before, after, split⟩ := List.append_of_mem (chosen.mpr (show S.producer (p, q).1 r = true ∧ (p, q).2 < T.parts r from ⟨from_, piece⟩))
  have all : ∀ x ∈ after, S.producer x.1 r = true ∧ x.2 < T.parts r := fun x member =>
    chosen.mp (by rw [split]; exact List.mem_append_right _ (.tail _ member))
  rw [split] at once
  have apart : (p, q) ∉ after := (List.nodup_cons.mp (List.nodup_append.mp once).2.1).1
  have at_ : (S.program.jobs c)[b + 1 - 1]? = some (.take r n) := take
  let copy (x : ι × Nat) : Copy := ⟨.lds, T.slot r (n % S.slots r) x.1 + 256 * x.2, .global, T.sink c r n x.1 + 256 * x.2⟩
  refine ⟨before.map copy, after.map copy ++ T.give S c (S.program.jobs c)[b + 1]?, ?_, ?_⟩
  · unfold Tiles.list
    rw [ite_eq_right (Nat.succ_ne_zero b), at_]
    change pieces.map copy ++ _ = _
    rw [split, List.map_append, List.map_cons, List.append_assoc, List.cons_append]
  · intro c' member
    rcases List.mem_append.mp member with member | member
    · obtain ⟨x, inside, rfl⟩ := List.mem_map.mp member
      exact .inr ⟨x.1, x.2, fun same => apart (same ▸ inside), (all x inside).1, (all x inside).2, rfl⟩
    · unfold Tiles.give at member
      split at member
      · obtain ⟨_, -, rfl⟩ := List.mem_map.mp member
        exact .inl rfl
      · cases member

/-- The copies that fill a slot. -/
theorem list_fill {p : ι} {a r n q : Nat} (fill : S.program.At p a (.fill r n)) (piece : q < T.parts r) : ∃ before after,
    T.list S p a = before ++ ⟨.global, T.source r n p + 256 * q, .lds, T.slot r (n % S.slots r) p + 256 * q⟩ :: after ∧
      ∀ c' ∈ after, ∃ q', q' ≠ q ∧ c'.last = T.slot r (n % S.slots r) p + 256 * q' := by
  obtain ⟨before, after, split⟩ := List.append_of_mem (List.mem_range.mpr piece)
  have once := split ▸ List.nodup_range (n := T.parts r)
  have apart : q ∉ after := (List.nodup_cons.mp (List.nodup_append.mp once).2.1).1
  have at_ : (S.program.jobs p)[a]? = some (.fill r n) := fill
  let copy (q : Nat) : Copy := ⟨.global, T.source r n p + 256 * q, .lds, T.slot r (n % S.slots r) p + 256 * q⟩
  refine ⟨(if a = 0 then [] else T.get S p (S.program.jobs p)[a - 1]?) ++ before.map copy, after.map copy, ?_, fun c' member => ?_⟩
  · unfold Tiles.list
    rw [at_]
    change _ ++ (List.range (T.parts r)).map copy = _
    rw [split, List.map_append, List.map_cons, List.append_assoc]
  · obtain ⟨q', inside, rfl⟩ := List.mem_map.mp member
    exact ⟨q', fun same => apart (same ▸ inside), rfl⟩

/-- The piece of a tile that has the byte. -/
theorem InTile.piece {place parts byte : Nat} (inside : InTile place parts byte) :
    ∃ q < parts, place + 256 * q ≤ byte ∧ byte < place + 256 * q + 256 := by
  obtain ⟨low, high⟩ := inside
  exact ⟨(byte - place) / 256, by omega, by omega, by omega⟩

theorem copies_of_using {i : ι} {k : Nat} {space : Space} {byte : Nat} {use : Use} (h : Using S T i k space byte use) :
    copiesUse (T.list S i k) space byte use := by
  cases h with
  | slotRead here take from_ inside =>
    subst here
    obtain ⟨q, piece, low, high⟩ := inside.piece
    obtain ⟨before, after, split, -⟩ := list_take take from_ piece
    exact ⟨_, split ▸ List.mem_append_right _ (.head _), .inl ⟨rfl, rfl, low, high⟩⟩
  | sinkWrite here take from_ inside =>
    subst here
    obtain ⟨q, piece, low, high⟩ := inside.piece
    obtain ⟨before, after, split, -⟩ := list_take take from_ piece
    exact ⟨_, split ▸ List.mem_append_right _ (.head _), .inr ⟨rfl, rfl, low, high⟩⟩
  | sourceRead fill inside =>
    obtain ⟨q, piece, low, high⟩ := inside.piece
    obtain ⟨before, after, split, -⟩ := list_fill fill piece
    exact ⟨_, split ▸ List.mem_append_right _ (.head _), .inl ⟨rfl, rfl, low, high⟩⟩
  | slotWrite fill inside =>
    obtain ⟨q, piece, low, high⟩ := inside.piece
    obtain ⟨before, after, split, -⟩ := list_fill fill piece
    exact ⟨_, split ▸ List.mem_append_right _ (.head _), .inr ⟨rfl, rfl, low, high⟩⟩

theorem copies_own (valid : S.Valid) (apart : T.Apart S C) (g : Group) (i : ι) (k : Nat) : ∀ c ∈ T.list S i k, c.Fits ∧
    ∀ byte, c.last ≤ byte → byte < c.last + 256 → Using S T i k c.target byte .write := by
  intro c member
  refine ⟨(copies_good valid apart g i k c member).1, fun byte low high => ?_⟩
  rcases copy_cases member with ⟨b, r, n, p, q, here, at_, from_, piece, rfl⟩ | ⟨r, n, q, at_, piece, rfl⟩ <;> dsimp only at low high
  · exact .sinkWrite here at_ from_ ⟨by omega, by omega⟩
  · exact .slotWrite at_ ⟨by omega, by omega⟩

/-- The code of the waves in a launch, and what its proofs give. -/
structure TilesIn (S : Streams ι) (T : Tiles ι) (C : Counters Group) (site : ι → Group × Fin waves) (program : Program) (start : Machine Group waves)
    (stages : Stages Group waves ι) : Prop where
  valid : S.Valid
  apart : T.Apart S C
  all : Function.Bijective site
  one : ∀ i j, (site i).1 = (site j).1
  known : ∀ i, ∀ a ∈ S.program.model.prog i, a.counter < C.number
  ready : WorkReady program C site (fun i k => copies (T.list S i k)) S.program.model.prog start
  counters : stages.counters = C
  sites : stages.site = site
  prog : stages.prog = S.program.model.prog
  model : stages.model = S.program.model
  obeys : Obeys program start stages
  stands : ∀ i k t w, stages.stage i k t w →
    Stands C (fun k => copies (T.list S i k)) (S.program.model.prog i) (start.wave (site i).1 (site i).2).pc k w
  own : ∀ i k t w, stages.stage i k t w → ∀ op ∈ w.outstanding, ∀ space byte,
    (op.WritesAt space byte → tileUses S T C i k space byte (.of op .write)) ∧ (op.ReadsAt space byte → tileUses S T C i k space byte (.of op .read))

namespace TilesIn

variable {site : ι → Group × Fin waves} {program : Program} {start : Machine Group waves} {stages : Stages Group waves ι}

theorem ordered (P : TilesIn S T C site program start stages) : S.program.Ordered fun _ => S.time := Streams.ordered P.valid

theorem scheduled_ (P : TilesIn S T C site program start stages) : stages.model.Scheduled S.program.plan := P.model ▸ rings_expected _ _ _ P.ordered

theorem counter (P : TilesIn S T C site program start stages) {i : ι} {k : Nat} {space : Space} {byte : Nat} {use : Use}
    (h : tileUses S T C i k space byte use) : Using S T i k space byte use ∨ use = .atomic ∧ ∃ o < C.number,
      space = (if (C.home o).isSome then .lds else .global) ∧ C.place o ≤ byte ∧ byte < C.place o + 4 := by
  rcases h with h | ⟨atomic, a, act, touched⟩
  · exact .inl (using_of_copies h)
  · exact .inr ⟨atomic, a.counter, P.known i a (List.mem_of_getElem? act), touched⟩

theorem planned (P : TilesIn S T C site program start stages) : Planned stages S.program.plan (tileUses S T C) := by
  intro i j k l space byte a b other _ first second clash
  rw [P.model]
  rcases P.counter first with first | ⟨rfl, o, less, here, low, high⟩ <;> rcases P.counter second with second | ⟨rfl, o', less', here', low', high'⟩
  · exact using_planned P.valid P.apart other first second clash
  · exact (using_no_counter P.valid P.apart first less' here' low' high').elim
  · exact (using_no_counter P.valid P.apart second less here low high).elim
  · exact absurd ⟨rfl, rfl⟩ clash.2

theorem covers (P : TilesIn S T C site program start stages) : Covers program start stages (tileUses S T C) :=
  ⟨P.own, fun m _ h j none => by
    obtain ⟨i, here⟩ := P.all.2 (h, j)
    exact absurd (by rw [P.sites]; exact here) (none i)⟩

/-- An operation that writes a byte of a tile belongs to a wave that uses the tile now, or the byte is one of a counter. -/
theorem writer (P : TilesIn S T C site program start stages) {m : Machine Group waves} {s : State ι}
    (stage : ∀ i, stages.stage i (s.pos i) (s.ticket i) (stages.wave m i)) {h : Group} {w : Fin waves} {op : Pending} (member : op ∈ (m.wave h w).outstanding)
    {space : Space} {byte : Nat} (writes : op.WritesAt space byte) : ∃ i use, site i = (h, w) ∧ use ≠ .read ∧ (Using S T i (s.pos i) space byte use ∨
      ∃ o < C.number, space = (if (C.home o).isSome then .lds else .global) ∧ C.place o ≤ byte ∧ byte < C.place o + 4) := by
  obtain ⟨i, here⟩ := P.all.2 (h, w)
  have wave : stages.wave m i = m.wave h w := by unfold Stages.wave; rw [P.sites, here]
  have use := (P.own i _ _ _ (stage i) op (wave ▸ member) space byte).1 writes
  exact ⟨i, _, here, of_write op, (P.counter use).imp id And.right⟩

theorem position (P : TilesIn S T C site program start stages) {run : Nat → Machine Group waves} (E : Execution program start run) (n : Nat) (i : ι) :
    Stands C (fun k => copies (T.list S i k)) (S.program.model.prog i) (start.wave (site i).1 (site i).2).pc ((follow P.obeys E n).1.pos i)
      ((run n).wave (site i).1 (site i).2) := by
  have := P.stands i _ _ _ ((follow P.obeys E n).2.stage i)
  unfold Stages.wave at this
  rwa [P.sites] at this

theorem follows (P : TilesIn S T C site program start stages) {run : Nat → Machine Group waves} (E : Execution program start run) :
    T.Follows S C site run fun n => (follow P.obeys E n).1 :=
  ⟨P.model ▸ follow_run P.obeys E, fun n i => by rw [E.start]; exact P.position E n i⟩

theorem order (P : TilesIn S T C site program start stages) {run : Nat → Machine Group waves} (E : Execution program start run) (n : Nat) :
    ∀ a b, stages.model.Before S.program.plan a b → (follow P.obeys E n).1.Performed b → (follow P.obeys E n).1.Performed a :=
  (ordered_expected _ _ _ P.scheduled_ _ (follow_reachable P.obeys E n)).2.2.2

theorem held (P : TilesIn S T C site program start stages) {run : Nat → Machine Group waves} (E : Execution program start run) :
    T.Held S site run fun n => (follow P.obeys E n).1 := by
  intro p c r n a b byte fill take low high
  have near : (stages.site p).1 = (stages.site c).1 := by rw [P.sites]; exact P.one p c
  have reads : Using S T c (b + 1) .lds byte .read := .slotRead rfl take (S.fill_mem.mp (List.mem_of_getElem? fill)).1 ⟨low, high⟩
  obtain ⟨before, after⟩ := hand_off P.obeys P.scheduled_ P.covers E p a c (b + 1) .lds byte (fun _ => near) (.inl (copies_of_using reads))
    (by rw [P.model]; exact apart_sooner P.ordered rfl le_rfl fill take) (fun h q use used writes _ => by
      rw [P.model]
      rcases P.counter used with using_ | ⟨-, o, less, here, low', high'⟩
      · cases using_ with
        | slotRead => exact absurd rfl writes
        | @slotWrite r' n' _ at_ inside =>
          obtain ⟨rfl, slot, rfl⟩ := slot_same P.valid P.apart (S.ring_fill at_).1 (S.ring_fill fill).1 inside ⟨low, high⟩
          rcases Nat.lt_trichotomy n' n with less | rfl | more
          · obtain ⟨consumer, room⟩ := S.take_mem.mp (List.mem_of_getElem? take)
            obtain ⟨b', take'⟩ := find (S.take_mem.mpr ⟨consumer, less.trans room⟩)
            exact .inl ⟨rfl, (fill_order P.ordered slot.symm less fill at_ take').le⟩
          · exact .inl ⟨rfl, (P.ordered.once at_ fill).le⟩
          · exact .inr (.inr (.inr (apart_later P.ordered slot more at_ take)))
      · exact (using_no_counter P.valid P.apart reads less here low' high').elim)
  rw [P.sites] at after
  refine ⟨fun k past => before k past, fun k later passed le late => ?_⟩
  obtain ⟨kept, seen⟩ := after k later passed le late
  exact ⟨kept, seen rfl⟩

/-- Only one workgroup writes, so it finds the last value of each byte. -/
theorem private_ (P : TilesIn S T C site program start stages) {m : Machine Group waves} (reached : start.Reachable program m) (i : ι) {byte : Nat}
    (settled : start.Settled byte) : m.Private (site i).1 byte ∧ ∀ memory, m.Leaves memory → memory byte = m.global byte :=
  Machine.one_group_expected Group waves program start m (site i).1 byte (settled.private _) reached fun _ _ _ h w other => absurd (by
    obtain ⟨j, here⟩ := P.all.2 (h, w)
    exact (congrArg Prod.fst here).symm.trans (P.one j i)) other

theorem tracked (P : TilesIn S T C site program start stages) {run : Nat → Machine Group waves} (E : Execution program start run) (i : ι) :
    Walk program run (site i).1 (site i).2 C (fun k => copies (T.list S i k)) (S.program.model.prog i) (start.wave (site i).1 (site i).2).pc
      fun n => (follow P.obeys E n).1.pos i := by
  have wave : stages.wave start i = start.wave (site i).1 (site i).2 := by unfold Stages.wave; rw [P.sites]
  have := track P.obeys E i (work := fun k => copies (T.list S i k)) (by rw [P.counters, P.prog, wave]; exact P.stands i)
    (by rw [P.counters, P.prog, wave]; exact P.ready.laid i) (by rw [wave]; exact P.ready.between i)
  rwa [P.counters, P.prog, P.sites, wave] at this

/-- Nobody else writes the bytes that a wave writes now. -/
theorem alone (P : TilesIn S T C site program start stages) {run : Nat → Machine Group waves} (E : Execution program start run) (n : Nat) {i : ι} {space : Space}
    {byte : Nat} (used : Using S T i ((follow P.obeys E n).1.pos i) space byte .write) (h : Group) (w : Fin waves) (other : (h, w) ≠ site i)
    (shared : space = .lds → h = (site i).1) : ∀ op ∈ ((run n).wave h w).outstanding, ¬op.WritesAt space byte :=
  others_spare P.covers P.planned (E.reachable n) (follow P.obeys E n).2.stage (P.order E n) (.inr (.inl (copies_of_using used))) h w
    (by rw [P.sites]; exact other) (by rw [P.sites]; exact shared)

/-- When a wave has done its copies before action `k`, each of them has put its bytes in place. -/
theorem lands (P : TilesIn S T C site program start stages) (launched : start.Launched) {run : Nat → Machine Group waves} (E : Execution program start run) {i : ι}
    {n : Nat} (moved : (follow P.obeys E (n + 1)).1.pos i ≠ (follow P.obeys E n).1.pos i) {before after : List Copy} {c : Copy}
    (split : T.list S i ((follow P.obeys E n).1.pos i) = before ++ c :: after) {x : Nat} (small : x < 256)
    (last : ∀ c' ∈ after, ¬c'.Target c.target (c.last + x)) :
    let at_ := (follow P.obeys E n).1.pos i
    let first := (start.wave (site i).1 (site i).2).pc
    at_ < (S.program.model.prog i).length ∧ ∃ from' m, from' ≤ m ∧ m ≤ n ∧ (follow P.obeys E from').1.pos i = at_ ∧ (follow P.obeys E m).1.pos i = at_ ∧
      ((run from').wave (site i).1 (site i).2).pc = workAt C (fun k => copies (T.list S i k)) (S.program.model.prog i) first at_ ∧
      ((run m).wave (site i).1 (site i).2).pc = actAt C (fun k => copies (T.list S i k)) (S.program.model.prog i) first at_ ∧
      ∃ seen : Machine Group waves, (run from').Reachable program seen ∧ seen.Reachable program (run m) ∧
        seen.Visible (site i).1 .vector c.source (c.first + x) ((run m).memory (site i).1 c.target (c.last + x)) := by
  have tracked := P.tracked E i
  obtain ⟨inside, running, pc⟩ := tracked.crosses moved
  refine ⟨inside, tracked.lands (own := fun space byte => Using S T i ((follow P.obeys E n).1.pos i) space byte .write) (.inl (by rw [pc]; omega))
    (by rw [pc, actAt]; omega) (congrArg copies split) (split ▸ copies_own P.valid P.apart (site i).1 i _) small last
    (fun m byte _ => (P.private_ (E.reachable m) i (Machine.settled_of_stale launched.stale _)).1) fun m here still space byte mine => ?_⟩
  refine ⟨?_, fun _ _ => (P.private_ (E.reachable (m + 1)) i (Machine.settled_of_stale launched.stale _)).1⟩
  by_contra changed
  obtain ⟨h, w, shared, moved, op, member, writes, -⟩ := changed_trace E.step m changed
  exact P.alone E m (here.symm ▸ mine) h w (fun same => moved (by
    rw [show h = (site i).1 from congrArg Prod.fst same, show w = (site i).2 from congrArg Prod.snd same]; exact still)) shared op member writes

/-- From the end of its copies on, a wave writes nothing there. -/
theorem calm (P : TilesIn S T C site program start stages) {run : Nat → Machine Group waves} (E : Execution program start run) {i : ι} {k m n : Nat}
    (here : (follow P.obeys E m).1.pos i = k) (pc : ((run m).wave (site i).1 (site i).2).pc = actAt C (fun k => copies (T.list S i k)) (S.program.model.prog i)
      (start.wave (site i).1 (site i).2).pc k) (after : m ≤ n) (same : (follow P.obeys E n).1.pos i = k) {space : Space} {byte : Nat}
    (used : Using S T i k space byte .write) : ∀ op ∈ ((run n).wave (site i).1 (site i).2).outstanding, ¬op.WritesAt space byte := by
  intro op member writes
  subst here
  have past := (P.tracked E i).stays_until pc.ge after same
  rw [← same] at past
  obtain ⟨a, act, place, low, high⟩ := (P.position E n i).writes past member writes
  exact using_no_counter P.valid P.apart used (P.known i a (List.mem_of_getElem? act)) place low high

theorem arrives (P : TilesIn S T C site program start stages) (launched : start.Launched) {run : Nat → Machine Group waves} (E : Execution program start run) :
    T.Arrives S run fun n => (follow P.obeys E n).1 := by
  intro c r n p b take from_ byte small k past clear
  dsimp only at past clear
  obtain ⟨q, piece, x, short, rfl⟩ : ∃ q < T.parts r, ∃ x < 256, byte = 256 * q + x := ⟨byte / 256, by omega, byte % 256, by omega, by omega⟩
  obtain ⟨ring, item⟩ := S.ring_take take
  obtain ⟨a, fill⟩ := find (S.fill_mem.mpr ⟨from_, S.items_iff.mpr ⟨ring, item⟩⟩)
  -- The consumer copies the tile.
  obtain ⟨n₁, before₁, here₁, next₁⟩ := last_at (pos := fun n => (follow P.obeys E n).1.pos c) rfl (P.tracked E c).next past
  obtain ⟨front, back, split, others⟩ := list_take take from_ piece
  have sink : Using S T c (b + 1) .global (T.sink c r n p + (256 * q + x)) .write := .sinkWrite rfl take from_ ⟨Nat.le_add_right _ _, by omega⟩
  obtain ⟨inside, from', m, order₁, order₂, count₁, count₂, pc₁, pc₂, seen, reach₁, reach₂, value⟩ := P.lands launched E (i := c) (n := n₁) (by omega)
    (by rw [here₁]; exact split) short (fun c' member target => by
      rcases others c' member with lds | ⟨p', q', other, from', piece', place⟩
      · have same := target.1
        rw [lds] at same; cases same
      · have near := target.2
        rw [place] at near; dsimp only at near
        by_cases same : p' = p
        · subst same
          have : q' ≠ q := fun same => other (by rw [same])
          omega
        · have far := clear b p' _ _ le_rfl (by omega) (fun equal => same (congrArg Prod.snd equal)) ⟨r, n, take, from', rfl, rfl⟩
          omega)
  simp only [Nat.add_assoc] at value
  rw [here₁] at inside count₁ count₂ pc₁ pc₂
  -- It found in the slot what was there when it began.
  have found : (run m).global (T.sink c r n p + (256 * q + x)) = (run from').lds (site c).1 (T.slot r (n % S.slots r) p + (256 * q + x)) := by
    obtain ⟨run', E', s, t, early, late, same, seen', last⟩ := through E reach₁ reach₂
    have count {n' : Nat} {m' : Nat} (equal : run' n' = run m') (at_ : (follow P.obeys E m').1.pos c = b + 1)
        (pc : ((run m').wave (site c).1 (site c).2).pc = workAt C (fun k => copies (T.list S c k)) (S.program.model.prog c)
            (start.wave (site c).1 (site c).2).pc (b + 1) ∨
          ((run m').wave (site c).1 (site c).2).pc = actAt C (fun k => copies (T.list S c k)) (S.program.model.prog c)
            (start.wave (site c).1 (site c).2).pc (b + 1)) : (follow P.obeys E' n').1.pos c = b + 1 := by
      have stands := P.position E' n' c
      have running := (P.position E m' c).running (by omega)
      rw [show (run' n').wave (site c).1 (site c).2 = (run m').wave (site c).1 (site c).2 by rw [equal]] at stands
      have : workAt C (fun k => copies (T.list S c k)) (S.program.model.prog c) (start.wave (site c).1 (site c).2).pc (b + 1) ≤
          actAt C (fun k => copies (T.list S c k)) (S.program.model.prog c) (start.wave (site c).1 (site c).2).pc (b + 1) := Nat.le_add_right _ _
      exact stands.in_work running inside.le (by omega) (by omega)
    have first := count same count₁ (.inl pc₁)
    have final := count last count₂ (.inr pc₂)
    have grows := follow_grows P.obeys E' c late
    obtain ⟨passed, kept⟩ := P.held E' p c r n a b (T.slot r (n % S.slots r) p + (256 * q + x)) fill take (Nat.le_add_right _ _) (by omega)
    dsimp only at passed kept
    have := ((kept from' s (passed from' (by omega)) early (by omega)).2 .vector _).mp (by rw [seen']; exact value)
    rw [same] at this
    exact this
  -- The producer put it there.
  obtain ⟨passed, kept⟩ := P.held E p c r n a b (T.slot r (n % S.slots r) p + (256 * q + x)) fill take (Nat.le_add_right _ _) (by omega)
  dsimp only at passed kept
  obtain ⟨n₂, before₂, here₂, next₂⟩ := last_at (pos := fun n => (follow P.obeys E n).1.pos p) rfl (P.tracked E p).next (passed from' (by omega))
  obtain ⟨front', back', split', others'⟩ := list_fill fill piece
  obtain ⟨-, from₂, m₂, -, order₃, -, count₃, -, pc₃, seen₂, reach₃, -, value₂⟩ := P.lands launched E (i := p) (n := n₂) (by omega)
    (by rw [here₂]; exact split') short (fun c' member target => by
      obtain ⟨q', other, place⟩ := others' c' member
      have near := target.2
      rw [place] at near; dsimp only at near; omega)
  simp only [Nat.add_assoc] at value₂
  rw [here₂] at count₃ pc₃
  have slot : Using S T p a .lds (T.slot r (n % S.slots r) p + (256 * q + x)) .write := .slotWrite fill ⟨Nat.le_add_right _ _, by omega⟩
  have given : (run m₂).lds (site p).1 (T.slot r (n % S.slots r) p + (256 * q + x)) = start.global (T.source r n p + (256 * q + x)) := by
    refine (untouched launched ((E.reachable from₂).trans reach₃) (byte := T.source r n p + (256 * q + x)) fun m reached h w op member writes => ?_).2 _ _ value₂
    obtain ⟨s, -, stage, -⟩ := passed_expected Group waves ι program start stages _ P.obeys P.scheduled_ m reached
    have source : Using S T p a .global (T.source r n p + (256 * q + x)) .read := .sourceRead fill ⟨Nat.le_add_right _ _, by omega⟩
    obtain ⟨i, use, -, plain, use_ | ⟨o, known, here, low, high⟩⟩ := P.writer stage member writes
    · cases use_ with
      | sourceRead => exact plain rfl
      | @sinkWrite b' r' n' p' _ _ take' _ inside' =>
        have far := P.apart.sources r ring n item p i r' (S.ring_take take').1 n' (S.ring_take take').2 p'
        have := inside'.1; have := inside'.2
        unfold Blocks at far; omega
    · exact using_no_counter P.valid P.apart source known here low high
  have stays : (run (n₂ + 1)).lds (site p).1 (T.slot r (n % S.slots r) p + (256 * q + x)) = (run m₂).lds (site p).1 (T.slot r (n % S.slots r) p + (256 * q + x)) := by
    refine kept_trace E.step (g := (site p).1) (space := .lds) (by omega) fun n' low high h w shared op member writes => ?_
    have same : (follow P.obeys E n').1.pos p = a := by
      have := follow_grows P.obeys E p low
      have := follow_grows P.obeys E p (Nat.le_of_lt_succ high)
      omega
    by_cases here : (h, w) = site p
    · refine P.calm E count₃ pc₃ low same slot op ?_ writes
      rw [← here]; exact member
    · exact P.alone E n' (same.symm ▸ slot) h w here shared op member writes
  have waits := (kept (n₂ + 1) from' (by omega) (by omega) (by omega)).1
  rw [P.one p c] at given stays
  rw [E.start, ← given, ← stays, ← waits, ← found]
  -- It stays there.
  refine kept_trace E.step (g := (site c).1) (space := .global) (by omega) fun n' low high h w _ op member writes => ?_
  have grown := follow_grows P.obeys E c low
  have grows := follow_grows P.obeys E c high.le
  obtain ⟨i, use, here, plain, use_ | ⟨o, known, place, low', high'⟩⟩ := P.writer (follow P.obeys E n').2.stage member writes
  · cases use_ with
    | sourceRead => exact plain rfl
    | @sinkWrite b' r' n'' p' _ at_ take' from'' inside' =>
      have low' := inside'.1
      have high' := inside'.2
      by_cases mine : i = c
      · subst mine
        by_cases same : (b', p') = (b, p)
        · cases same
          have wave : ((run n').wave h w) = (run n').wave (site i).1 (site i).2 := by rw [here]
          exact P.calm E count₂ pc₂ low at_ sink op (wave ▸ member) writes
        · have := clear b' p' _ _ (by omega) (by omega) same ⟨r', n'', take', from'', rfl, rfl⟩
          omega
      · have far := P.apart.sinks i r' (S.ring_take take').1 n'' (S.ring_take take').2 p' c r ring n item p mine
        unfold Blocks at far; omega
  · exact using_no_counter P.valid P.apart sink known place low' high'

theorem finished (P : TilesIn S T C site program start stages) {m : Machine Group waves} (done : ∀ i, (stages.wave m i).status = .done) : m.Finished := fun g i => by
  obtain ⟨j, here⟩ := P.all.2 (g, i)
  have := done j
  unfold Stages.wave at this
  rw [P.sites, here] at this
  exact this

/-- At the end each consumer has done the action after each of its takes. -/
theorem copied (P : TilesIn S T C site program start stages) (launched : start.Launched) (once : T.Once S) {run : Nat → Machine Group waves}
    (E : Execution program start run) {k : Nat} (done : (run k).Finished) : T.Copied S start (run k) := by
  intro c r p consumer producer ring n item byte small
  obtain ⟨b, take⟩ := find (S.take_mem.mpr ⟨consumer, S.items_iff.mpr ⟨ring, item⟩⟩)
  obtain ⟨f, free⟩ := find (S.free_mem.mpr ⟨consumer, S.items_iff.mpr ⟨ring, item⟩⟩)
  have later : b < f := P.ordered.place take free (P.ordered.usage c r n consumer (S.items_iff.mpr ⟨ring, item⟩))
  have all : (S.program.model.prog c).length ≤ (follow P.obeys E k).1.pos c := by
    cases P.position E k c with
    | ended _ _ all => exact all
    | before running | within running | behind _ _ running => rw [done] at running; cases running
  rw [P.arrives launched E c r n p b take producer byte small k (by have := free.inside; dsimp only; omega) ?_, E.start]
  rintro b' p' place parts - - other ⟨r', n', take', producer', rfl, rfl⟩
  have far := once c r' (S.ring_take take').1 n' (S.ring_take take').2 p' r ring n item p fun same => other (by
    cases same; rw [P.ordered.once take take'])
  unfold Blocks at far; omega

end TilesIn

theorem follows_end_expected : FollowsEndExpected := by
  intro ι _ _ S Group waves T C site run follow F n i done
  have all : (S.program.model.prog i).length ≤ (follow n).pos i := by
    cases F.stands n i with
    | ended _ _ all => exact all
    | before running | within running | behind _ _ running => rw [done] at running; cases running
  simpa [Rings.model] using all

theorem tiles_pass_expected : TilesPassExpected := by
  intro ι _ _ S valid Group _ waves site C T fits all one known sizes apart program start ready quiet
  have single : ∀ i, ∀ a ∈ S.program.model.prog i, a.Single C (site i).1 := fun i a mem => by
    refine ⟨(known _ a mem).1, (known _ a mem).2, fun o amount same => ?_⟩
    obtain ⟨job, -, act⟩ := List.mem_map.mp mem
    cases job <;> cases act.trans same <;> rfl
  choose inside serial using fun i k => copies_expected Group waves C (site i).1 (T.list S i k) (copies_good valid apart (site i).1 i k)
  obtain ⟨stages, counters, sites, prog, obeys, stands, own⟩ := work_expected Group waves ι program start C site S.program.model.prog
    (fun i k => copies (T.list S i k)) (fun i k => copiesUse (T.list S i k)) inside fits all.1 single (fun i k _ => serial i k) ready quiet
  have model : stages.model = S.program.model := by
    unfold Stages.model
    rw [counters, prog]
    have need : (fun o (_ : Nat) => C.expected o) = S.program.model.need := by
      funext o phase; exact sizes o phase
    rw [need]
  have P : TilesIn S T C site program start stages :=
    ⟨valid, apart, all, one, fun i a mem => (known i a mem).1, ready, counters, sites, prog, model, obeys, stands, own⟩
  obtain ⟨stops, fair⟩ := ends_expected Group waves ι program start stages S.program.plan obeys P.scheduled_
  refine ⟨fun m reached stuck => P.finished (stops m reached stuck), fun run E F => ?_, fun m reached race => ?_, fun m reached byte settled memory left => ?_,
    fun run E => ⟨_, P.follows E, P.held E, fun launched => P.arrives launched E⟩, fun launched once run E F => ?_⟩
  · obtain ⟨n, ended⟩ := fair run E F
    exact ⟨n, fun k late => P.finished fun i => (ended k late i).1⟩
  · obtain ⟨g, i, h, j, other, a, memberA, b, memberB, space, byte, near, conflict⟩ := race
    obtain ⟨p, hereP⟩ := all.2 (g, i)
    obtain ⟨c, hereC⟩ := all.2 (h, j)
    rw [← sites] at hereP hereC
    refine separate_expected Group waves ι program start stages S.program.plan _ obeys P.scheduled_ own P.planned m reached p c
      (fun equal => other (by rw [← hereP, ← hereC, equal])) a ?_ b ?_ space byte ?_ conflict
    · unfold Stages.wave; rw [hereP]; exact memberA
    · unfold Stages.wave; rw [hereC]; exact memberB
    · intro lds; rw [hereP, hereC]; exact near lds
  · by_cases some_ : Nonempty ι
    · obtain ⟨i⟩ := some_
      exact (P.private_ reached i settled).2 memory left
    · -- Without waves nothing is written.
      have none {memory : Memory} (left : m.Leaves memory) : memory byte = start.global byte := by
        by_contra changed
        obtain ⟨_, _, h, w, _⟩ := Machine.left_expected Group waves program start m reached byte settled memory left changed
        obtain ⟨j, -⟩ := all.2 (h, w)
        exact some_ ⟨j⟩
      exact (none left).trans (none m.leaves_global).symm
  · obtain ⟨n, ended⟩ := fair run E F
    have done (k : Nat) (late : n ≤ k) : (run k).Finished := P.finished fun i => (ended k late i).1
    exact ⟨n, fun k late => ⟨done k late, P.copied launched once E (done k late)⟩⟩

/-! ### Places for the tiles, and programs -/

theorem digit_lt {a A W p : Nat} (inside : a < A) (low : p < W) : a * W + p < A * W := by
  have := Nat.mul_le_mul_right W (Nat.succ_le_of_lt inside)
  rw [Nat.succ_mul] at this
  omega

theorem digit_same {a a' W p p' : Nat} (low : p < W) (low' : p' < W) (same : a * W + p = a' * W + p') : a = a' ∧ p = p' := by
  have whole : (a * W + p) / W = (a' * W + p') / W := by rw [same]
  have positive : 0 < W := by omega
  rw [Nat.mul_comm a, Nat.mul_comm a', Nat.mul_add_div positive, Nat.mul_add_div positive, Nat.div_eq_of_lt low, Nat.div_eq_of_lt low',
    Nat.add_zero, Nat.add_zero] at whole
  subst whole
  exact ⟨rfl, by omega⟩

/-- Tiles with room for `P` pieces each. -/
theorem blocks_scaled {base a b P m n : Nat} (differ : a ≠ b) (first : m ≤ P) (second : n ≤ P) : Blocks (base + 256 * (a * P)) m (base + 256 * (b * P)) n := by
  unfold Blocks
  rcases Nat.lt_or_gt_of_ne differ with less | less <;> have := Nat.mul_le_mul_right P (Nat.succ_le_of_lt less) <;> rw [Nat.succ_mul] at this <;> omega

theorem packed_expected : PackedExpected := by
  intro ι _ S Group C parts K M P low high small lowWhole highWhole below lowRoom highRoom
  let W := Fintype.card ι
  let number (i : ι) : Nat := Fintype.equivFin ι i
  have inside (i : ι) : number i < W := (Fintype.equivFin ι i).isLt
  have number_same {i j : ι} (same : number i = number j) : i = j := (Fintype.equivFin ι).injective (Fin.ext same)
  have slot_lt {r s : Nat} (p : ι) (hr : r < S.rings) (hs : s < S.slots r) : (r * K + s) * W + number p < S.rings * K * W :=
    digit_lt (digit_lt hr (hs.trans_le (small r hr).1)) (inside p)
  have source_lt {r n : Nat} (p : ι) (hr : r < S.rings) (hn : n < S.total r) : (r * M + n) * W + number p < S.rings * M * W :=
    digit_lt (digit_lt hr (hn.trans_le (small r hr).2.1)) (inside p)
  have sink_lt {r n : Nat} (p j : ι) (hr : r < S.rings) (hn : n < S.total r) :
      ((r * M + n) * W + number p) * W + number j < S.rings * M * W * W := digit_lt (source_lt p hr hn) (inside j)
  have room : high + 256 * ((S.rings * M * W + S.rings * M * W * W) * P) ≤ 2 ^ 64 := by
    refine le_trans (Nat.le_of_eq ?_) highRoom
    change _ = high + 256 * (S.rings * M * W * (1 + W) * P)
    ring
  have reach {space : Space} {base x limit q : Nat} (whole : 256 ∣ base) (room : base + 256 * (limit * P) ≤ if space = .lds then 2 ^ 32 else 2 ^ 64)
      (less : x < limit) (piece : q < P) : Copy.Reached space (base + 256 * (x * P) + 256 * q) := by
    obtain ⟨y, rfl⟩ := whole
    have := digit_lt less piece
    exact ⟨by omega, lt_of_lt_of_le (by omega) room⟩
  refine ⟨⟨fun r hr s hs p r' hr' s' hs' p' other => ?_, fun j r hr n hn p j' r' hr' n' hn' p' other => ?_, fun r hr n hn p j r' hr' n' hn' p' => ?_,
    fun o known r hr => ?_, fun r hr q piece => ⟨fun s hs p => ?_, fun n hn p => ⟨?_, fun j => ?_⟩⟩⟩,
    fun j r hr n hn p r' hr' n' hn' p' other => ?_⟩
  · have differ : (r * K + s) * W + number p ≠ (r' * K + s') * W + number p' := fun same => by
      obtain ⟨row, last⟩ := digit_same (inside p) (inside p') same
      obtain ⟨rfl, rfl⟩ := digit_same (hs.trans_le (small r hr).1) (hs'.trans_le (small r' hr').1) row
      exact other (by rw [number_same last])
    exact blocks_scaled differ (small r hr).2.2 (small r' hr').2.2
  · have differ : ((r * M + n) * W + number p) * W + number j ≠ ((r' * M + n') * W + number p') * W + number j' := fun same =>
      other (number_same (digit_same (inside j) (inside j') same).2)
    have apart : S.rings * M * W + ((r * M + n) * W + number p) * W + number j ≠ S.rings * M * W + ((r' * M + n') * W + number p') * W + number j' := by omega
    exact blocks_scaled apart (small r hr).2.2 (small r' hr').2.2
  · have less := source_lt p hr hn
    have apart : (r * M + n) * W + number p ≠ S.rings * M * W + ((r' * M + n') * W + number p') * W + number j := by omega
    exact blocks_scaled apart (small r hr).2.2 (small r' hr').2.2
  · have near := below o known
    split_ifs at near ⊢ with home
    · intro s _ p
      exact .inl (near.trans (Nat.le_add_right _ _))
    · exact fun n _ p => ⟨.inl (near.trans (Nat.le_add_right _ _)), fun j => .inl (near.trans (Nat.le_add_right _ _))⟩
  · exact reach lowWhole lowRoom (slot_lt p hr hs) (piece.trans_le (small r hr).2.2)
  · refine reach highWhole (limit := S.rings * M * W + S.rings * M * W * W) (by simpa only [reduceCtorEq, ite_false] using room) ?_ (piece.trans_le (small r hr).2.2)
    exact (source_lt p hr hn).trans_le (Nat.le_add_right _ _)
  · have := sink_lt p j hr hn
    have below : S.rings * M * W + ((r * M + n) * W + number p) * W + number j < S.rings * M * W + S.rings * M * W * W := by omega
    exact reach highWhole (by simpa only [reduceCtorEq, ite_false] using room) below
      (piece.trans_le (small r hr).2.2)
  · have differ : (r * M + n) * W + number p ≠ (r' * M + n') * W + number p' := fun same => by
      obtain ⟨row, last⟩ := digit_same (inside p) (inside p') same
      obtain ⟨rfl, rfl⟩ := digit_same (hn.trans_le (small r hr).2.1) (hn'.trans_le (small r' hr').2.1) row
      exact other (by rw [number_same last])
    have differ' : ((r * M + n) * W + number p) * W + number j ≠ ((r' * M + n') * W + number p') * W + number j := fun same =>
      differ (digit_same (inside j) (inside j) same).1
    have apart : S.rings * M * W + ((r * M + n) * W + number p) * W + number j ≠ S.rings * M * W + ((r' * M + n') * W + number p') * W + number j := by omega
    exact blocks_scaled apart (small r hr).2.2 (small r' hr').2.2

theorem tiles_run_expected : TilesRunExpected := by
  intro ι _ _ S waves site T content few
  obtain ⟨C, home, known, sizes, place, fits, number⟩ := counters_expected ι S Unit (some ()) few
  obtain ⟨program, start, ready, quiet, launched, global⟩ := work_ready_expected Unit waves C (fun x k => copies (T.list S (site.symm x) k))
    (fun x => S.program.model.prog (site.symm x)) content (fun x k entry member => by
      obtain ⟨c, -, member⟩ := List.mem_flatMap.mp member
      have all : ∀ entry ∈ c.code, 0 < entry.2 := by simp [Copy.code]
      exact all entry member) fun o _ none => by rw [home] at none; cases none
  refine ⟨C, program, start, home, place, fun room => fits (by simpa using room), known, sizes, ⟨fun i => ?_, fun i => ready.between (site i), ready.zero, ready.clean⟩,
    fun m m' agent reached acts none => quiet m m' agent reached acts fun x serves => ?_, launched, global, number, ?_⟩
  · have := ready.laid (site i)
    simpa only [id, Equiv.symm_apply_apply] using this
  · exact none (site.symm x) (by rw [Equiv.apply_symm_apply]; exact serves)
  · obtain ⟨run, first, steps, fair⟩ := Machine.fair_run_expected Unit waves program start
    exact ⟨run, ⟨first, steps⟩, fair⟩

theorem delivers_expected : DeliversExpected := by
  intro ι _ _ S valid waves site parts K M P low high content few small lowWhole highWhole behind lowRoom highRoom
  obtain ⟨C, program, start, home, place, fits, known, sizes, ready, quiet, launched, global, number, run, E, F⟩ :=
    tiles_run_expected ι S waves site (packed S parts K M P low high) content few
  have count := number K valid fun r ring => (small r ring).1
  obtain ⟨apart, once⟩ := packed_expected ι S Unit C parts K M P low high small lowWhole highWhole (fun o less => by
    rw [home, place]; show 4 * o + 4 ≤ low; omega) lowRoom highRoom
  have passes := tiles_pass_expected ι S valid Unit waves site C _ (fits (by omega)) site.bijective (fun _ _ => rfl)
    (fun i a member => ⟨known i a member, fun _ _ => rfl⟩) sizes apart program start ready quiet
  exact ⟨C, program, start, global, launched, ready, ⟨run, E, F⟩, passes.2.2.2.2.2 launched once⟩

/-! ### What is not accepted -/

theorem no_count_expected : NoCountExpected := fun _ _ _ _ _ _ _ _ _ _ n i some_ done follows =>
  some_ (List.eq_nil_of_length_eq_zero (Nat.le_zero.mp (follows_end_expected _ _ _ _ _ _ _ _ _ follows n i done)))

theorem overwritten_expected : OverwrittenExpected := fun _ _ _ _ _ _ _ _ _ _ _ p c r n a b byte k later fill take low high passed after before changed held =>
  changed ((held p c r n a b byte fill take low high).2 k later passed after before).1

theorem misread_expected : MisreadExpected := fun _ _ _ _ _ other _ _ wrong c r p n byte consumer producer producer' ring item small differ right =>
  differ ((wrong c r p consumer producer ring n item byte small).symm.trans (right c r (other p) consumer producer' ring n item byte small))

theorem shared_slot_expected : SharedSlotExpected := by
  intro _ S _ T C r s s' p ring inside inside' some_ other same apart
  have far := apart.slots r ring s inside p r ring s' inside' p fun equal => other (congrArg (·.2.1) equal)
  rw [same] at far
  unfold Blocks at far; omega

end AMDGPU.Pipeline
