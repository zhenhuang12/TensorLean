import AMDGPU.Reconstruct.TwinRuns
import AMDGPU.Symbolic.MetaTheory.HalfWords

/-! What the tables of a run say, and the tiles of half words that the waves of a workgroup store to LDS. -/

namespace AMDGPU.Symbolic

open Lanes Separation Timeline Wide

private theorem full_words : Lanes.full = (0xffffffff : Word).toNat * ones := by
  rw [Lanes.full, show (0xffffffff : Word).toNat = 2 ^ 32 - 1 by decide]

attribute [local irreducible] ones full ofWords pack

variable {G : Graph} {env : Env} {table : NodeTable} {forms : Log (Option Wide)} {atoms : Nat → Word}

/-! ### Tables -/

theorem NodeTable.shown_right {setting : Setting} {blocks : Nat → Nat} (known : Known? atoms env G forms)
    (shown : table.shown G forms setting blocks = true) : table.Right G env := by
  intro entry listed
  have here := List.all_eq_true.mp (Bool.and_eq_true_iff.mp shown).1 entry listed
  split at here
  · rename_i number found
    exact (Nat.eq_of_beq_eq_true here).symm.trans (constant_of_stands (known entry.1 _ found))
  · cases here

/-- The place of a loaded word of the table, and what the node reads there. -/
theorem NodeTable.shown_load {scalars : SReg → Word} {global : Memory} {named : Nat → Word} {setting : Setting}
    {blocks : Nat → Nat} (wf : G.Wf) (known : Known? atoms env G forms) (eq : launchAtoms scalars global named = atoms)
    (tensors : TensorsHold setting atoms) (shown : table.shown G forms setting blocks = true)
    {id : Id} {load : LoadedWord} (listed : (id, load) ∈ table.loads) (few : 64 * (atoms (blocks load.tensor)).toNat + 64 ≤ 2 ^ 31) :
    ∃ place : Elements, setting.tensors[load.tensor]? = some place.buffer ∧ place.inside [load.delta] = true ∧
      place.block = blocks load.tensor ∧ place.digit = load.digit ∧ place.column = load.column ∧ ∀ lane,
        G.value env id lane = if place.rowAt atoms lane < (atoms place.buffer.rows).toNat then
          env.global.read (place.buffer.pointer atoms + place.total setting.coordinates atoms lane + load.delta) else 0 := by
  have here := List.all_eq_true.mp (Bool.and_eq_true_iff.mp shown).2 (id, load) listed
  dsimp only at here
  split at here
  · rename_i delta low high offset records node
    rw [Bool.and_eq_true] at here
    obtain ⟨same, here⟩ := here
    obtain rfl := Nat.eq_of_beq_eq_true same
    split at here
    · rename_i place tensor located found
      simp only [Bool.and_eq_true, decide_eq_true_eq] at here
      obtain ⟨rfl, block, digit, column⟩ := here
      have block := Nat.eq_of_beq_eq_true block
      obtain ⟨member, inside, -, -⟩ := G.locate_sound wf known eq located
      obtain ⟨extent, holds⟩ := tensors.holds _ member
      refine ⟨place, found, inside, block, Nat.eq_of_beq_eq_true digit, Nat.eq_of_beq_eq_true column, fun lane => ?_⟩
      have each := G.locate_element wf known eq located holds lane
        (by have := (place.inside_lane inside lane).1; unfold Elements.rowAt; rw [block]; omega) (List.mem_singleton_self _)
      rw [Graph.value_of_get env wf node]
      have byte : (Address.buffer low high offset records).byte? env G load.delta lane =
          if (G.value env offset lane).toNat + load.delta < (G.value env records lane).toNat then
            some ((pair (G.value env low lane) (G.value env high lane)).toNat + (G.value env offset lane).toNat + load.delta)
          else none := rfl
      by_cases below : place.rowAt atoms lane < (atoms place.buffer.rows).toNat
      · rw [ite_eq_left below]
        have here := (each.1 below).1
        rw [byte] at here
        split at here
        · rename_i inBuffer
          show (if _ then _ else _) = _
          rw [ite_eq_left inBuffer, Option.some.inj here]
          rfl
        · cases here
      · rw [ite_eq_right below]
        have here := each.2 (Nat.not_lt.mp below)
        rw [byte] at here
        split at here
        · cases here
        · rename_i outside
          exact ite_eq_right outside
    · cases here
  · cases here

/-! ### Tiles -/

theorem NodeTable.Right.active (right : table.Right G env) {low high : Id} (first : table.full low = true)
    (second : table.full high = true) (lane : Fin 64) : (laneMask env G low high)[lane] = true := by
  have word {id : Id} (full : table.full id = true) : G.value env id 0 = 0xffffffff := by
    obtain ⟨number, found, same⟩ := (Option.any_eq_true _ _).mp full
    rw [Nat.eq_of_beq_eq_true same] at found
    exact right.same (word := 0xffffffff) (by rw [found, full_words]) 0
  unfold laneMask maskOf
  rw [word first, word second]
  have all : pair 0xffffffff 0xffffffff = BitVec.allOnes 64 := by decide
  rw [all, Fin.getElem_fin, Vector.getElem_ofFn, BitVec.getLsbD_allOnes]
  exact decide_eq_true lane.isLt

/-- The stored half covers its two bytes. -/
theorem StoredHalf.written (right : table.Right G env) {stored : StoredHalf} {interval : Nat} {events : List Event}
    (found : events.any (stored.storedBy table interval) = true) {place : Nat} (known : table.number stored.offset = some place)
    (lane : Fin 64) : stored.half < 2 ∧ ∃ entry ∈ ldsStoresIn (operations env G events) (env.start + interval),
      ∀ k < 2, At entry (stored.address place lane + k) ∧
        byteOf entry (stored.address place lane + k) = wordByte (G.value env stored.data lane) (2 * stored.half + k) := by
  obtain ⟨event, member, by_⟩ := List.any_eq_true.mp found
  have at_ := right.lane known lane
  unfold StoredHalf.storedBy at by_
  split at by_
  · rename_i interval' low high offset data
    simp only [Bool.and_eq_true] at by_
    obtain ⟨same, same', ⟨first, second⟩, small, listed⟩ := by_
    obtain rfl := Nat.eq_of_beq_eq_true same
    obtain rfl := Nat.eq_of_beq_eq_true same'
    have small := Nat.blt_eq.mp small
    obtain ⟨entry, inside, both⟩ := List.any_eq_true.mp listed
    rw [Bool.and_eq_true] at both
    have delta := Nat.eq_of_beq_eq_true both.1
    have data' := Nat.eq_of_beq_eq_true both.2
    refine ⟨small, ⟨(G.value env stored.offset lane).toNat + entry.1, 4, G.value env entry.2 lane⟩, ?_, fun k less => ?_⟩
    · refine Timeline.mem_ldsStoresIn.mpr ⟨_, List.mem_filterMap.mpr ⟨_, member, rfl⟩, ?_⟩
      exact mem_storeEntries.mpr ⟨lane, right.active first second lane, entry, inside, _, rfl, rfl⟩
    · unfold StoredHalf.address At byteOf
      rw [at_, ← delta, ← data']
      exact ⟨⟨by dsimp only; omega, by dsimp only; omega⟩, by dsimp only; congr 1; omega⟩
  · rename_i interval' low high offset delta data
    simp only [Bool.and_eq_true] at by_
    obtain ⟨same, same', ⟨first, second⟩, zero, delta', data'⟩ := by_
    obtain rfl := Nat.eq_of_beq_eq_true same
    obtain rfl := Nat.eq_of_beq_eq_true same'
    have zero := Nat.eq_of_beq_eq_true zero
    have delta' := Nat.eq_of_beq_eq_true delta'
    have data' := Nat.eq_of_beq_eq_true data'
    refine ⟨by omega, ⟨(G.value env stored.offset lane).toNat + delta, 2, G.value env data lane⟩, ?_, fun k less => ?_⟩
    · refine Timeline.mem_ldsStoresIn.mpr ⟨_, List.mem_filterMap.mpr ⟨_, member, rfl⟩, ?_⟩
      refine List.mem_map.mpr ⟨((G.value env stored.offset lane).toNat + delta, G.value env data lane), ?_, rfl⟩
      refine List.mem_filterMap.mpr ⟨lane, List.mem_finRange _, ?_⟩
      rw [right.active first second lane]
      rfl
    · unfold StoredHalf.address At byteOf
      rw [at_, zero, ← delta', ← data']
      exact ⟨⟨by dsimp only; omega, by dsimp only; omega⟩, by dsimp only; congr 1; omega⟩
  · cases by_

/-- LDS after an interval in which the waves store the half words of a tile. `half_` says of every stored half what its
place says. -/
theorem Tile.stored {tile : Tile} {tables : Fin 4 → NodeTable} {envs : Fin 4 → Env} {events : List Event}
    {halves : List StoredHalf} {supplies : Fin 4 → Supply} {interval writers : Nat} {means : Meaning}
    (right : ∀ wave, (tables wave).Right G (envs wave))
    (fits : ∀ wave : Fin 4, tile.fits G (tables wave) (supplies wave) wave interval events halves = true)
    (covered : ∀ wave : Fin 4, tile.covered (tables wave) writers wave halves = true)
    (meaning : ∀ (wave : Fin 4) (id half : Nat), half < 2 → ∀ lane : Fin 64, ∀ place,
      (G.leaf (tables wave) (supplies wave) id half).place wave lane = place → place / 65536 = tile.tag →
      place ≠ noPlace → means.at_ place (G.halfOf (envs wave) id lane half))
    {stores : Fin 4 → List Stored} (alike : Alike stores)
    (all : ∀ wave, ∀ entry ∈ ldsStoresIn (operations (envs wave) G events) ((envs wave).start + interval), entry ∈ stores wave)
    (memory : Memory) : tile.Holds means (landed stores memory) := by
  intro index small
  set entry := (writers >>> (32 * index)) % 0x100000000 with entry_eq
  let wave : Fin 4 := ⟨entry % 4, Nat.mod_lt _ (by decide)⟩
  let lane : Fin 64 := ⟨entry / 4 % 64, Nat.mod_lt _ (by decide)⟩
  have here := List.all_eq_true.mp (covered wave) index (List.mem_range.mpr small)
  rw [force_eq, ← entry_eq, show (entry % 4).beq wave.val = true from Nat.beq_refl _, cond_true] at here
  split at here
  · rename_i stored found
    obtain ⟨place, known, address⟩ := (Option.any_eq_true _ _).mp here
    have address : stored.address place lane = 2 * index := Nat.eq_of_beq_eq_true address
    have fit := List.all_eq_true.mp (fits wave) stored (List.mem_of_getElem? found)
    rw [Bool.and_eq_true] at fit
    obtain ⟨half, written, member, bytes⟩ := StoredHalf.written (right wave) fit.1 known lane
    have fit := fit.2
    rw [known] at fit
    have fit := List.all_eq_true.mp fit lane (List.mem_range.mpr lane.isLt)
    rw [force_eq, Bool.and_eq_true, address] at fit
    have inside : tile.at_ (2 * index) = placeOf tile.tag (tile.code index) := by
      unfold Tile.at_
      rw [show (2 * index) % 2 = 0 by omega, show 2 * index / 2 = index by omega,
        show index.blt tile.count = true from Nat.blt_eq.mpr small]
      rfl
    have code : tile.code index < 65536 := Nat.mod_lt _ (by decide)
    have leaf := (Nat.eq_of_beq_eq_true fit.2).symm
    rw [inside] at leaf fit
    have means_ := meaning wave stored.data stored.half half lane _ leaf (placeOf_tag code)
      (Nat.ne_of_lt (Nat.blt_eq.mp fit.1))
    have same : halfAt (landed stores memory) (2 * index) = G.halfOf (envs wave) stored.data lane stored.half := by
      have first := bytes 0 (by decide)
      have second := bytes 1 (by decide)
      rw [address] at first second
      unfold halfAt
      rw [alike.landed memory (all wave _ member) second.1, second.2]
      have low := alike.landed memory (all wave _ member) first.1
      rw [first.2] at low
      rw [show landed stores memory (2 * index) = _ from low]
      exact bytes_half _
    rwa [same]
  · cases here

end AMDGPU.Symbolic
