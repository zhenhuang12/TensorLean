import AMDGPU.Symbolic.MetaTheory.Elements
import AMDGPU.Symbolic.MetaTheory.StoredWords
import AMDGPU.Symbolic.Places

/-! What the places of a run say about its memory operations. -/

namespace AMDGPU.Symbolic

open Lanes Separation Wide

attribute [local irreducible] ones full ofWords pack

variable {scalars : SReg → Word} {global : Memory} {named : Nat → Word} {atoms : Nat → Word} {G : Graph} {env : Env}
  {forms : Log (Option Wide)} {at_ : Coordinates} {place : Elements} {buffers outputs : List RowTensor}

/-! ### Elements -/

/-- Where column `column` of row `row` begins, in bytes from the start of the tensor. -/
def RowTensor.offset (tensor : RowTensor) (at_ : Coordinates) (atoms : Nat → Word) (row column : Nat) : Nat :=
  tensor.unit * ((atoms at_.batch).toNat * (atoms tensor.batch).toNat +
    (atoms at_.head).toNat * (atoms tensor.head).toNat +
    match tensor.row with
      | some stride => row * (atoms stride).toNat
      | none => row) + column

def RowTensor.pointer (tensor : RowTensor) (atoms : Nat → Word) : Nat :=
  (pair (atoms tensor.low) (atoms tensor.high)).toNat

/-- A word of a tensor, by its row and its column in bytes. -/
structure RowTensor.Word (tensor : RowTensor) (at_ : Coordinates) (atoms : Nat → AMDGPU.Word) (address row column : Nat) :
    Prop where
  inside : row < (atoms tensor.rows).toNat
  fits : column % 4 = 0 ∧ column + 4 ≤ tensor.width
  place : address = tensor.pointer atoms + tensor.offset at_ atoms row column

/-- The shape of the tensors that `inside` treats. -/
def RowTensor.Shaped (tensor : RowTensor) : Prop := tensor.row = none → tensor.width = 4 ∧ tensor.unit = 4

theorem Elements.inside_lane {deltas : List Nat} (h : place.inside deltas = true) (lane : Fin 64) :
    place.digitAt lane < 64 ∧ ∀ delta ∈ deltas, (place.columnAt lane + delta) % 4 = 0 ∧
      (place.buffer.row.isSome = true → place.columnAt lane + delta + 4 ≤ place.buffer.width) ∧
      (place.buffer.row = none → place.digitAt lane / 16 * 16 * place.buffer.unit ≤ place.columnAt lane + delta ∧
        place.columnAt lane + delta + 4 ≤ (place.digitAt lane / 16 + 1) * 16 * place.buffer.unit) := by
  have here := List.all_eq_true.mp h lane (List.mem_range.mpr lane.isLt)
  simp only [Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at here
  refine ⟨here.1.1, fun delta member => ?_⟩
  obtain ⟨aligned, rest⟩ := here.2 delta member
  refine ⟨Nat.eq_of_beq_eq_true aligned, fun some => ?_, fun none => ?_⟩
  · obtain ⟨stride, found⟩ := Option.isSome_iff_exists.mp some
    rw [found] at rest
    exact Nat.ble_eq.mp rest
  · rw [none] at rest
    simp only [Bool.and_eq_true, Nat.ble_eq] at rest
    exact rest

/-- The word at a distance from the place of a lane, if the tensor has the row of the lane. The row is in the block
of the place. -/
theorem Elements.word_of {deltas : List Nat} (inside : place.inside deltas = true) (shaped : place.buffer.Shaped)
    (multiple : (atoms place.buffer.rows).toNat % 16 = 0) (lane : Fin 64)
    (below : place.rowAt atoms lane < (atoms place.buffer.rows).toNat) {delta : Nat} (member : delta ∈ deltas) :
    ∃ digit column, digit < 64 ∧ place.buffer.Word at_ atoms
        (place.buffer.pointer atoms + place.total at_ atoms lane + delta)
        (64 * (atoms place.block).toNat + digit) column ∧
      (place.buffer.row.isSome = true → digit = place.digitAt lane ∧ column = place.columnAt lane + delta) := by
  obtain ⟨digits, each⟩ := place.inside_lane inside lane
  obtain ⟨aligned, wide, short⟩ := each delta member
  unfold Elements.rowAt at below
  cases stride : place.buffer.row with
  | some stride =>
    refine ⟨place.digitAt lane, place.columnAt lane + delta, digits, ⟨below, ⟨aligned, wide (by rw [stride]; rfl)⟩, ?_⟩,
      fun _ => ⟨rfl, rfl⟩⟩
    unfold RowTensor.offset Elements.total Elements.rowAt
    rw [stride]
    dsimp only
    omega
  | none =>
    obtain ⟨width, unit⟩ := shaped stride
    obtain ⟨low, high⟩ := short stride
    rw [unit] at low high
    refine ⟨(place.columnAt lane + delta) / 4, 0, by omega, ⟨by omega, ⟨rfl, by omega⟩, ?_⟩, fun some => by cases some⟩
    unfold RowTensor.offset Elements.total
    rw [stride, unit]
    dsimp only
    omega

/-! ### Sites -/

theorem Event.site?_cases {event : Event} {site : ElementSite} (h : event.site? G forms at_ buffers = some site) :
    (∃ interval dst low high address deltas, event = .access interval (.vload dst low high address deltas) ∧
      G.locate forms at_ buffers address deltas = some site.place ∧ site.stores = false) ∨
    ∃ interval low high address words, event = .access interval (.store low high address site.words words) ∧
      G.locate forms at_ buffers address (site.words.map (·.1)) = some site.place ∧ site.stores = true := by
  unfold Event.site? at h
  split at h
  · split at h
    · obtain ⟨place, found, rfl⟩ := Option.map_eq_some_iff.mp h
      exact .inl ⟨_, _, _, _, _, _, rfl, found, rfl⟩
    · obtain ⟨place, found, rfl⟩ := Option.map_eq_some_iff.mp h
      exact .inr ⟨_, _, _, _, _, rfl, found, rfl⟩
    · cases h
  · cases h

/-- What a run takes for granted of its tensors in one workgroup. -/
structure TensorsHold (setting : Setting) (atoms : Nat → Word) : Prop where
  holds : ∀ tensor ∈ setting.tensors, ∃ extent, tensor.Holds setting.coordinates atoms extent
  shaped : ∀ tensor ∈ setting.tensors, tensor.Shaped

/-- A word that a stored entry of a site writes. -/
theorem site_store (wf : G.Wf) (known : Known? atoms env G forms) (eq : launchAtoms scalars global named = atoms)
    {setting : Setting} (tensors : TensorsHold setting atoms) {event : Event} {site : ElementSite}
    (found : event.site? G forms setting.coordinates setting.tensors = some site) (stores : site.stores = true)
    (few : 64 * (atoms site.place.block).toNat + 64 ≤ 2 ^ 31) {low high : Id} {address : Address}
    {interval words : Nat} (same : event = .access interval (.store low high address site.words words))
    (full : fullMask forms low high = true) {entry : Stored} :
    entry ∈ entriesOf ((SymOp.store low high address site.words words).denote env G) .global ↔
      ∃ lane : Fin 64, site.place.rowAt atoms lane < (atoms site.place.buffer.rows).toNat ∧ ∃ word ∈ site.words,
        entry = ⟨site.place.buffer.pointer atoms + site.place.total setting.coordinates atoms lane + word.1, 4,
          G.value env word.2 lane⟩ := by
  rcases Event.site?_cases found with ⟨_, _, _, _, _, _, -, -, other⟩ | ⟨_, _, _, _, _, here, located, -⟩
  · rw [stores] at other; cases other
  rw [same] at here
  cases here
  obtain ⟨member, inside, space, -⟩ := G.locate_sound wf known eq located
  obtain ⟨extent, holds⟩ := tensors.holds _ member
  rw [← space, mem_storeEntries]
  have each (lane : Fin 64) {word : Nat × Id} (listed : word ∈ site.words) :=
    G.locate_element wf known eq located holds lane
      (by have := (site.place.inside_lane inside lane).1; unfold Elements.rowAt; omega)
      (List.mem_map.mpr ⟨word, listed, rfl⟩)
  constructor
  · rintro ⟨lane, -, word, listed, byte, at_, rfl⟩
    have here := each lane listed
    by_cases below : site.place.rowAt atoms lane < (atoms site.place.buffer.rows).toNat
    · refine ⟨lane, below, word, listed, ?_⟩
      rw [(here.1 below).1] at at_
      cases at_
      rfl
    · rw [here.2 (Nat.not_lt.mp below)] at at_
      cases at_
  · rintro ⟨lane, below, word, listed, rfl⟩
    exact ⟨lane, fullMask_active known full lane, word, listed, _, ((each lane listed).1 below).1, rfl⟩

/-- A global word that a loaded site reads. -/
theorem site_load (wf : G.Wf) (known : Known? atoms env G forms) (eq : launchAtoms scalars global named = atoms)
    {setting : Setting} (tensors : TensorsHold setting atoms) {dst low high : Nat} {address : Address} {deltas : List Nat}
    (located : G.locate forms setting.coordinates setting.tensors address deltas = some place)
    (few : 64 * (atoms place.block).toNat + 64 ≤ 2 ^ 31) {read : Space × Nat}
    (member : read ∈ ((SymOp.vload dst low high address deltas).denote env G).reads) :
    read.1 = .global ∧ ∃ lane : Fin 64, place.rowAt atoms lane < (atoms place.buffer.rows).toNat ∧ ∃ delta ∈ deltas,
      read.2 = place.buffer.pointer atoms + place.total setting.coordinates atoms lane + delta := by
  obtain ⟨inBuffers, inside, space, -⟩ := G.locate_sound wf known eq located
  obtain ⟨extent, holds⟩ := tensors.holds _ inBuffers
  simp only [SymOp.denote, Pending.reads, List.mem_flatMap, List.mem_map, List.mem_filterMap, List.mem_finRange,
    true_and] at member
  obtain ⟨_, ⟨delta, listed, rfl⟩, lane, at_⟩ := member
  split at at_
  swap
  · cases at_
  simp only [Fin.getElem_fin, Vector.getElem_ofFn] at at_
  have at_ : (address.byte? env G delta lane).map (address.space, ·) = some read := at_
  have here := G.locate_element wf known eq located holds lane
    (by have := (place.inside_lane inside lane).1; unfold Elements.rowAt; omega) listed
  by_cases below : place.rowAt atoms lane < (atoms place.buffer.rows).toNat
  · rw [(here.1 below).1] at at_
    cases at_
    exact ⟨space, lane, below, delta, listed, rfl⟩
  · rw [here.2 (Nat.not_lt.mp below)] at at_
    cases at_

/-! ### Stores that are apart -/

theorem addFresh_nodup : ∀ (numbers : List Nat) (seen : Nat), (addFresh numbers seen).isSome = true →
    numbers.Nodup ∧ ∀ number ∈ numbers, seen.testBit number = false
  | [], _, _ => ⟨.nil, nofun⟩
  | number :: rest, seen, h => by
    unfold addFresh at h
    cases old : seen.testBit number with
    | true => rw [old] at h; cases h
    | false =>
      rw [old, cond_false, force_eq] at h
      obtain ⟨nodup, others⟩ := addFresh_nodup rest _ h
      have apart : ∀ other ∈ rest, seen.testBit other = false ∧ number ≠ other := fun other member => by
        have := others other member
        rw [Nat.testBit_or, Bool.or_eq_false_iff, Nat.one_shiftLeft, Nat.testBit_two_pow] at this
        exact ⟨this.1, of_decide_eq_false this.2⟩
      refine ⟨List.nodup_cons.mpr ⟨fun member => (apart _ member).2 rfl, nodup⟩, fun other member => ?_⟩
      rcases List.mem_cons.mp member with rfl | member
      · exact old
      · exact (apart _ member).1

/-- A word that a site stores in one lane. -/
structure StoredWord where
  site : ElementSite
  word : Nat × Id
  lane : Nat

def storedWords (sites : List ElementSite) : List StoredWord :=
  sites.flatMap fun site => bif site.stores then
    site.words.flatMap fun word => (List.range 64).map fun lane => ⟨site, word, lane⟩
  else []

theorem storedKeys_eq (outputs : List RowTensor) (sites : List ElementSite) :
    storedKeys outputs sites = (storedWords sites).map fun stored => stored.site.key outputs stored.word.1 stored.lane := by
  unfold storedKeys storedWords
  rw [List.map_flatMap]
  refine List.flatMap_congr fun site _ => ?_
  cases site.stores
  · rfl
  · simp only [cond_true, List.map_flatMap, List.map_map]
    rfl

theorem mem_storedWords {sites : List ElementSite} {site : ElementSite} (member : site ∈ sites) (stores : site.stores = true)
    {word : Nat × Id} (listed : word ∈ site.words) (lane : Fin 64) :
    (⟨site, word, lane⟩ : StoredWord) ∈ storedWords sites := by
  refine List.mem_flatMap.mpr ⟨site, member, ?_⟩
  rw [stores, cond_true]
  exact List.mem_flatMap.mpr ⟨word, listed, List.mem_map.mpr ⟨lane, List.mem_range.mpr lane.isLt, rfl⟩⟩

/-- Two stored words with one key are the same word of the same wave. -/
theorem storesApart_sound {waves : List (List ElementSite)} (h : storesApart outputs waves = true) {i j : Nat}
    {first second : List ElementSite} (atI : waves[i]? = some first) (atJ : waves[j]? = some second) {a b : StoredWord}
    (inA : a ∈ storedWords first) (inB : b ∈ storedWords second)
    (same : a.site.key outputs a.word.1 a.lane = b.site.key outputs b.word.1 b.lane) : i = j ∧ a = b := by
  have nodup := (addFresh_nodup _ _ h).1
  rw [List.nodup_flatMap] at nodup
  have keyed {sites : List ElementSite} {stored : StoredWord} (member : stored ∈ storedWords sites) :
      stored.site.key outputs stored.word.1 stored.lane ∈ storedKeys outputs sites := by
    rw [storedKeys_eq]
    exact List.mem_map.mpr ⟨stored, member, rfl⟩
  have waveEq : i = j := by
    by_contra other
    have apart := List.pairwise_iff_getElem.mp nodup.2
    obtain ⟨boundI, rfl⟩ := List.getElem?_eq_some_iff.mp atI
    obtain ⟨boundJ, rfl⟩ := List.getElem?_eq_some_iff.mp atJ
    rcases Nat.lt_or_gt_of_ne other with less | less
    · exact apart i j boundI boundJ less (keyed inA) (same ▸ keyed inB)
    · exact apart j i boundJ boundI less (keyed inB) (same ▸ keyed inA)
  subst waveEq
  cases Option.some.inj (atI.symm.trans atJ)
  have one := nodup.1 _ (List.mem_of_getElem? atI)
  rw [storedKeys_eq] at one
  exact ⟨rfl, List.inj_on_of_nodup_map one inA inB same⟩

end AMDGPU.Symbolic
