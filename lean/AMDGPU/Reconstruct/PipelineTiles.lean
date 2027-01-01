import AMDGPU.Reconstruct.HandOff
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

def InTile (place byte : Nat) : Prop := place ≤ byte ∧ byte < place + 256

/-- The bytes that wave `i` uses after `k` actions. -/
inductive Using (S : Streams ι) (T : Tiles ι) (i : ι) (k : Nat) : Space → Nat → Use → Prop
  | slotRead {b r n p byte} (here : k = b + 1) (at_ : S.program.At i b (.take r n)) (inside : InTile (T.slot r (n % S.slots r) p) byte) :
      Using S T i k .lds byte .read
  | sinkWrite {b r n p byte} (here : k = b + 1) (at_ : S.program.At i b (.take r n)) (inside : InTile (T.sink i r n p) byte) :
      Using S T i k .global byte .write
  | sourceRead {r n byte} (at_ : S.program.At i k (.fill r n)) (inside : InTile (T.source r n i) byte) : Using S T i k .global byte .read
  | slotWrite {r n byte} (at_ : S.program.At i k (.fill r n)) (inside : InTile (T.slot r (n % S.slots r) i) byte) :
      Using S T i k .lds byte .write

/-- The copies of a wave. -/
theorem copy_cases {i : ι} {k : Nat} {c : Copy} (member : c ∈ T.list S i k) :
    (∃ b r n p, k = b + 1 ∧ S.program.At i b (.take r n) ∧ c = ⟨.lds, T.slot r (n % S.slots r) p, .global, T.sink i r n p⟩) ∨
      ∃ r n, S.program.At i k (.fill r n) ∧ c = ⟨.global, T.source r n i, .lds, T.slot r (n % S.slots r) i⟩ := by
  rcases List.mem_append.mp member with member | member
  · split_ifs at member with zero
    · cases member
    · unfold Tiles.get at member
      split at member
      · rename_i r n at_
        obtain ⟨p, -, rfl⟩ := List.mem_map.mp member
        exact .inl ⟨k - 1, r, n, p, by omega, at_, rfl⟩
      · cases member
  · unfold Tiles.give at member
    split at member
    · rename_i r n at_
      exact .inr ⟨r, n, at_, List.mem_singleton.mp member⟩
    · cases member

theorem using_of_copies {i : ι} {k : Nat} {space : Space} {byte : Nat} {use : Use} (h : copiesUse (T.list S i k) space byte use) :
    Using S T i k space byte use := by
  obtain ⟨c, member, uses⟩ := h
  rcases copy_cases member with ⟨b, r, n, p, here, at_, rfl⟩ | ⟨r, n, at_, rfl⟩ <;>
    rcases uses with ⟨rfl, rfl, low, high⟩ | ⟨rfl, rfl, low, high⟩
  · exact .slotRead here at_ ⟨low, high⟩
  · exact .sinkWrite here at_ ⟨low, high⟩
  · exact .sourceRead at_ ⟨low, high⟩
  · exact .slotWrite at_ ⟨low, high⟩

theorem Streams.ring_take {i : ι} {k r n : Nat} (h : S.program.At i k (.take r n)) : r < S.rings ∧ n < S.total r :=
  S.items_iff.mp (S.take_mem.mp h.mem).2

theorem Streams.ring_fill {i : ι} {k r n : Nat} (h : S.program.At i k (.fill r n)) : r < S.rings ∧ n < S.total r :=
  S.items_iff.mp (S.fill_mem.mp h.mem).2

theorem copies_good (valid : S.Valid) (apart : T.Apart S C) (g : Group) (i : ι) (k : Nat) :
    ∀ c ∈ T.list S i k, c.Fits ∧ c.Clear C g := by
  intro c member
  rcases copy_cases member with ⟨b, r, n, p, here, at_, rfl⟩ | ⟨r, n, at_, rfl⟩
  · obtain ⟨ring, item⟩ := S.ring_take at_
    have slot := Nat.mod_lt n (valid.slots r)
    have reached := apart.reached r ring
    refine ⟨⟨reached.1 _ slot p, (reached.2 n item p).2 i⟩, fun o known _ same => ?_⟩
    have far := apart.counters o known r ring
    split_ifs at same far with home
    exact (far n item p).2 i
  · obtain ⟨ring, item⟩ := S.ring_fill at_
    have slot := Nat.mod_lt n (valid.slots r)
    have reached := apart.reached r ring
    refine ⟨⟨(reached.2 n item i).1, reached.1 _ slot i⟩, fun o known _ same => ?_⟩
    have far := apart.counters o known r ring
    split_ifs at same far with home
    exact far _ slot i

/-- A tile in use has no byte of a counter in the same memory. -/
theorem using_no_counter (valid : S.Valid) (apart : T.Apart S C) {i : ι} {k : Nat} {space : Space} {byte : Nat} {use : Use}
    (using_ : Using S T i k space byte use) {o : Nat} (known : o < C.number) (here : space = if (C.home o).isSome then .lds else .global)
    (low : C.place o ≤ byte) (high : byte < C.place o + 4) : False := by
  cases using_ with
  | @slotRead b r n p _ _ at_ inside =>
    obtain ⟨ring, item⟩ := S.ring_take at_
    have far := apart.counters o known r ring
    split_ifs at here far
    have := far _ (Nat.mod_lt n (valid.slots r)) p
    have := inside.1; have := inside.2; omega
  | @sinkWrite b r n p _ _ at_ inside =>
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
    (inside : InTile (T.slot r (n % S.slots r) p) byte) (inside' : InTile (T.slot r' (n' % S.slots r') p') byte) :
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
      (take : S.program.At c q (.take r' n')) (inside : InTile (T.slot r (n % S.slots r) p) byte)
      (inside' : InTile (T.slot r' (n' % S.slots r') p') byte) :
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
  | @sinkWrite b r n p _ here at_ inside =>
    obtain ⟨ring, item⟩ := S.ring_take at_
    cases second with
    | @sinkWrite b' r' n' p' _ here' at' inside' =>
      have := apart.sinks i r ring n item p j r' (S.ring_take at').1 n' (S.ring_take at').2 p' other
      have := inside.1; have := inside.2; have := inside'.1; have := inside'.2
      unfold Blocks at *; omega
    | @sourceRead r' n' _ at' inside' =>
      have := apart.sources r' (S.ring_fill at').1 n' (S.ring_fill at').2 j i r ring n item p
      have := inside.1; have := inside.2; have := inside'.1; have := inside'.2
      unfold Blocks at *; omega
  | @slotWrite r n _ at_ inside =>
    cases second with
    | slotRead here take inside' => exact slots at_ here take inside inside'
    | @slotWrite r' n' _ at' inside' =>
      exact absurd (slot_same valid apart (S.ring_fill at_).1 (S.ring_fill at').1 inside inside').2.2 other

theorem tiles_pass_expected : TilesPassExpected := by
  intro ι _ _ S valid Group _ waves site C T fits all one known sizes apart program start ready quiet
  have O := Streams.ordered valid
  have single : ∀ i, ∀ a ∈ S.program.model.prog i, a.Single C (site i).1 := fun i a mem => by
    refine ⟨(known _ a mem).1, (known _ a mem).2, fun o amount same => ?_⟩
    obtain ⟨job, -, act⟩ := List.mem_map.mp mem
    cases job <;> cases act.trans same <;> rfl
  choose inside serial using fun i k => copies_expected Group waves C (site i).1 (T.list S i k) (copies_good valid apart (site i).1 i k)
  obtain ⟨stages, counters, sites, prog, obeys, own⟩ := work_expected Group waves ι program start C site S.program.model.prog
    (fun i k => copies (T.list S i k)) (fun i k => copiesUse (T.list S i k)) inside fits all.1 single (fun i k _ => serial i k) ready quiet
  have same : stages.model = S.program.model := by
    unfold Stages.model
    rw [counters, prog]
    have need : (fun o (_ : Nat) => C.expected o) = S.program.model.need := by
      funext o phase; exact sizes o phase
    rw [need]
  have scheduled : stages.model.Scheduled S.program.plan := same ▸ rings_expected _ _ _ O
  let uses := workUses C (fun i k => copiesUse (T.list S i k)) S.program.model.prog
  have counter {i : ι} {k : Nat} {space : Space} {byte : Nat} {use : Use} (h : uses i k space byte use) :
      Using S T i k space byte use ∨ use = .atomic ∧ ∃ o < C.number, space = (if (C.home o).isSome then .lds else .global) ∧
        C.place o ≤ byte ∧ byte < C.place o + 4 := by
    rcases h with h | ⟨atomic, a, act, touched⟩
    · exact .inl (using_of_copies h)
    · exact .inr ⟨atomic, a.counter, (known i a (List.mem_of_getElem? act)).1, touched⟩
  have planned : Planned stages S.program.plan uses := by
    intro i j k l space byte a b other _ first second clash
    rw [same]
    rcases counter first with first | ⟨rfl, o, less, here, low, high⟩ <;> rcases counter second with second | ⟨rfl, o', less', here', low', high'⟩
    · exact using_planned valid apart other first second clash
    · exact absurd (using_no_counter valid apart first less' here' low' high') id
    · exact absurd (using_no_counter valid apart second less here low high) id
    · exact absurd ⟨rfl, rfl⟩ clash.2
  have covers : Covers program start stages uses :=
    ⟨own, fun m _ h j none => by
      obtain ⟨i, here⟩ := all.2 (h, j)
      exact absurd (by rw [sites]; exact here) (none i)⟩
  have finished {m : Machine Group waves} (done : ∀ i, (stages.wave m i).status = .done) : m.Finished := fun g i => by
    obtain ⟨j, here⟩ := all.2 (g, i)
    have := done j
    unfold Stages.wave at this
    rw [sites, here] at this
    exact this
  obtain ⟨stops, fair⟩ := ends_expected Group waves ι program start stages S.program.plan obeys scheduled
  refine ⟨fun m reached stuck => finished (stops m reached stuck), fun run E F => ?_, fun m reached race => ?_, fun m reached byte settled memory left => ?_, fun run E => ?_⟩
  · obtain ⟨n, ended⟩ := fair run E F
    exact ⟨n, fun k late => finished fun i => (ended k late i).1⟩
  · obtain ⟨g, i, h, j, other, a, memberA, b, memberB, space, byte, near, conflict⟩ := race
    obtain ⟨p, hereP⟩ := all.2 (g, i)
    obtain ⟨c, hereC⟩ := all.2 (h, j)
    rw [← sites] at hereP hereC
    refine separate_expected Group waves ι program start stages S.program.plan uses obeys scheduled own planned m reached p c
      (fun equal => other (by rw [← hereP, ← hereC, equal])) a ?_ b ?_ space byte ?_ conflict
    · unfold Stages.wave; rw [hereP]; exact memberA
    · unfold Stages.wave; rw [hereC]; exact memberB
    · intro lds; rw [hereP, hereC]; exact near lds
  · by_cases some_ : Nonempty ι
    · obtain ⟨i⟩ := some_
      refine (Machine.one_group_expected Group waves program start m (site i).1 byte (settled.private _) reached
        fun _ _ _ h w other => absurd ?_ other).2 memory left
      obtain ⟨j, here⟩ := all.2 (h, w)
      exact (congrArg Prod.fst here).symm.trans (one j i)
    · -- Without waves nothing is written.
      have none {memory : Memory} (left : m.Leaves memory) : memory byte = start.global byte := by
        by_contra changed
        obtain ⟨_, _, h, w, _⟩ := Machine.left_expected Group waves program start m reached byte settled memory left changed
        obtain ⟨j, -⟩ := all.2 (h, w)
        exact some_ ⟨j⟩
      exact (none left).trans (none m.leaves_global).symm
  · obtain ⟨follow, runs, -, passes⟩ := hand_off_expected Group waves ι program start stages S.program.plan uses obeys scheduled covers run E
    refine ⟨follow, same ▸ runs, fun p c r n a b byte fill take low high => ?_⟩
    have near : (stages.site p).1 = (stages.site c).1 := by rw [sites]; exact one p c
    have reads : uses c (b + 1) .lds byte .read := by
      refine .inl ⟨⟨.lds, T.slot r (n % S.slots r) p, .global, T.sink c r n p⟩, ?_, .inl ⟨rfl, rfl, low, high⟩⟩
      refine List.mem_append_left _ ?_
      rw [ite_eq_right (Nat.succ_ne_zero b), Nat.add_sub_cancel, take]
      refine List.mem_map.mpr ⟨p, Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ p, ?_⟩), rfl⟩
      exact (S.fill_mem.mp (List.mem_of_getElem? fill)).1
    obtain ⟨before, after⟩ := passes p a c (b + 1) .lds byte (fun _ => near) reads
      (by rw [same]; exact apart_sooner O rfl le_rfl fill take) (fun h q use used writes _ => by
        rw [same]
        rcases counter used with using_ | ⟨-, o, less, here, low', high'⟩
        · cases using_ with
          | slotRead => exact absurd rfl writes
          | @slotWrite r' n' _ at_ inside =>
            obtain ⟨rfl, slot, rfl⟩ := slot_same valid apart (S.ring_fill at_).1 (S.ring_fill fill).1 inside ⟨low, high⟩
            rcases Nat.lt_trichotomy n' n with less | rfl | more
            · obtain ⟨consumer, room⟩ := S.take_mem.mp (List.mem_of_getElem? take)
              obtain ⟨b', take'⟩ := find (S.take_mem.mpr ⟨consumer, less.trans room⟩)
              exact .inl ⟨rfl, (fill_order O slot.symm less fill at_ take').le⟩
            · exact .inl ⟨rfl, (O.once at_ fill).le⟩
            · exact .inr (.inr (.inr (apart_later O slot more at_ take)))
        · exact absurd (using_no_counter valid apart (.slotRead (i := c) (p := p) rfl take ⟨low, high⟩) less here low' high') id)
    rw [sites] at after
    refine ⟨fun k past => before k past, fun k later passed le late => ?_⟩
    obtain ⟨kept, seen⟩ := after k later passed le late
    exact ⟨kept, seen rfl⟩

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

theorem packed_expected : PackedExpected := by
  intro ι _ S Group C K M low high small lowWhole highWhole below lowRoom highRoom
  let W := Fintype.card ι
  let number (i : ι) : Nat := Fintype.equivFin ι i
  have inside (i : ι) : number i < W := (Fintype.equivFin ι i).isLt
  have number_same {i j : ι} (same : number i = number j) : i = j := (Fintype.equivFin ι).injective (Fin.ext same)
  have slot_lt {r s : Nat} (p : ι) (hr : r < S.rings) (hs : s < S.slots r) : (r * K + s) * W + number p < S.rings * K * W :=
    digit_lt (digit_lt hr (hs.trans_le (small r hr).1)) (inside p)
  have source_lt {r n : Nat} (p : ι) (hr : r < S.rings) (hn : n < S.total r) : (r * M + n) * W + number p < S.rings * M * W :=
    digit_lt (digit_lt hr (hn.trans_le (small r hr).2)) (inside p)
  have sink_lt {r n : Nat} (p j : ι) (hr : r < S.rings) (hn : n < S.total r) :
      ((r * M + n) * W + number p) * W + number j < S.rings * M * W * W := digit_lt (source_lt p hr hn) (inside j)
  have room : high + 256 * (S.rings * M * W) + 256 * (S.rings * M * W * W) ≤ 2 ^ 64 := by
    refine le_trans (Nat.le_of_eq ?_) highRoom
    change _ = high + 256 * (S.rings * M * W * (1 + W))
    ring
  have reach {space : Space} {base x limit : Nat} (whole : 256 ∣ base) (room : base + 256 * limit ≤ if space = .lds then 2 ^ 32 else 2 ^ 64)
      (less : x < limit) : Copy.Reached space (base + 256 * x) := by
    obtain ⟨q, rfl⟩ := whole
    refine ⟨by omega, lt_of_lt_of_le ?_ room⟩
    omega
  refine ⟨fun r hr s hs p r' hr' s' hs' p' other => ?_, fun j r hr n hn p j' r' hr' n' hn' p' other => ?_, fun r hr n hn p j r' hr' n' hn' p' => ?_,
    fun o known r hr => ?_, fun r hr => ⟨fun s hs p => ?_, fun n hn p => ⟨?_, fun j => ?_⟩⟩⟩
  · have differ : (r * K + s) * W + number p ≠ (r' * K + s') * W + number p' := fun same => by
      obtain ⟨row, last⟩ := digit_same (inside p) (inside p') same
      obtain ⟨rfl, rfl⟩ := digit_same (hs.trans_le (small r hr).1) (hs'.trans_le (small r' hr').1) row
      exact other (by rw [number_same last])
    change Blocks (low + 256 * ((r * K + s) * W + number p)) (low + 256 * ((r' * K + s') * W + number p'))
    unfold Blocks; omega
  · have differ : ((r * M + n) * W + number p) * W + number j ≠ ((r' * M + n') * W + number p') * W + number j' := fun same =>
      other (number_same (digit_same (inside j) (inside j') same).2)
    change Blocks (high + 256 * (S.rings * M * W + ((r * M + n) * W + number p) * W + number j))
      (high + 256 * (S.rings * M * W + ((r' * M + n') * W + number p') * W + number j'))
    unfold Blocks; omega
  · have less := source_lt p hr hn
    change Blocks (high + 256 * ((r * M + n) * W + number p)) (high + 256 * (S.rings * M * W + ((r' * M + n') * W + number p') * W + number j))
    unfold Blocks; omega
  · have near := below o known
    split_ifs at near ⊢ with home
    · intro s _ p
      exact .inl (near.trans (Nat.le_add_right _ _))
    · exact fun n _ p => ⟨.inl (near.trans (Nat.le_add_right _ _)), fun j => .inl (near.trans (Nat.le_add_right _ _))⟩
  · exact reach lowWhole lowRoom (slot_lt p hr hs)
  · exact reach highWhole (limit := S.rings * M * W) (by simp only [reduceCtorEq, ite_false]; omega) (source_lt p hr hn)
  · have := sink_lt p j hr hn
    change Copy.Reached .global (high + 256 * (S.rings * M * W + ((r * M + n) * W + number p) * W + number j))
    exact reach highWhole (limit := S.rings * M * W + S.rings * M * W * W) (by simp only [reduceCtorEq, ite_false]; omega) (by omega)

theorem tiles_run_expected : TilesRunExpected := by
  intro ι _ _ S waves site T few
  obtain ⟨C, home, known, sizes, place, fits⟩ := counters_expected ι S Unit (some ()) few
  obtain ⟨program, start, ready, quiet, launched⟩ := work_ready_expected Unit waves C (fun x k => copies (T.list S (site.symm x) k))
    (fun x => S.program.model.prog (site.symm x)) (fun x k entry member => by
      obtain ⟨c, -, member⟩ := List.mem_flatMap.mp member
      have all : ∀ entry ∈ c.code, 0 < entry.2 := by simp [Copy.code]
      exact all entry member)
  refine ⟨C, program, start, home, place, fun room => fits (by simpa using room), known, sizes, ⟨fun i => ?_, fun i => ready.between (site i), ready.zero, ready.clean⟩,
    fun m m' agent reached acts none => quiet m m' agent reached acts fun x serves => ?_, launched, ?_⟩
  · have := ready.laid (site i)
    simpa only [id, Equiv.symm_apply_apply] using this
  · exact none (site.symm x) (by rw [Equiv.apply_symm_apply]; exact serves)
  · obtain ⟨run, first, steps, fair⟩ := Machine.fair_run_expected Unit waves program start
    exact ⟨run, ⟨first, steps⟩, fair⟩

end AMDGPU.Pipeline
