import AMDGPU.Symbolic.Meaning.HalfWords
import AMDGPU.Symbolic.MetaTheory.Places
import AMDGPU.Symbolic.MetaTheory.SwappedHalves
import AMDGPU.Symbolic.MetaTheory.ValueEval
import AMDGPU.Symbolic.Softmax.Factors

/-! What the checks of `Meaning.HalfWords` say about the values of a run. -/

namespace AMDGPU.Symbolic

open Lanes Softmax

attribute [local irreducible] ones full ofWords pack

variable {G : Graph} {env : Env} {table : NodeTable} {supply : Supply}

/-! ### Half words of memory and of nodes -/

/-- The half word at an address. -/
def halfAt (memory : Memory) (address : Nat) : Half := memory (address + 1) ++ memory address

theorem read_halves (memory : Memory) (address : Nat) :
    memory.read address = halfAt memory (address + 2) ++ halfAt memory address := by
  unfold Memory.read halfAt
  refine BitVec.eq_of_getLsbD_eq fun i small => ?_
  simp only [BitVec.getLsbD_append]
  repeat' split
  all_goals first | omega | (congr 1; omega) | rfl

theorem read_half (memory : Memory) (address : Nat) {half : Nat} (small : half < 2) :
    (memory.read address).extractLsb' (16 * half) 16 = halfAt memory (address + 2 * half) := by
  rw [read_halves]
  have : half = 0 ∨ half = 1 := by omega
  rcases this with rfl | rfl
  · exact join_low _ _
  · exact join_high _ _

theorem bytes_half (value : Word) {half : Nat} :
    wordByte value (2 * half + 1) ++ wordByte value (2 * half) = value.extractLsb' (16 * half) 16 := by
  refine BitVec.eq_of_getLsbD_eq fun i small => ?_
  simp only [wordByte, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases low : i < 8
  · simp only [low, ite_true, decide_true, Bool.true_and, small]
    congr 1
    omega
  · simp only [low, ite_false, show i - 8 < 8 by omega, decide_true, Bool.true_and, small]
    congr 1
    omega

def Graph.halfOf (G : Graph) (env : Env) (id : Id) (lane : Fin 64) (half : Nat) : Half :=
  (G.value env id lane).extractLsb' (16 * half) 16

theorem entryOf_mem {α : Type} : ∀ {list : List (Id × α)} {id : Id} {value : α}, entryOf list id = some value →
    (id, value) ∈ list
  | entry :: rest, id, value, found => by
    unfold entryOf at found
    cases same : entry.1.beq id with
    | true =>
      rw [same, cond_true] at found
      cases Nat.eq_of_beq_eq_true same
      cases found
      exact List.mem_cons_self
    | false =>
      rw [same, cond_false] at found
      exact List.mem_cons_of_mem _ (entryOf_mem found)

/-- The packed numbers of the table are the values of the nodes. -/
def NodeTable.Right (table : NodeTable) (G : Graph) (env : Env) : Prop :=
  ∀ entry ∈ table.numbers, entry.2 = ofWords (G.value env entry.1)

theorem NodeTable.Right.found (right : table.Right G env) {id number : Nat} (found : table.number id = some number) :
    number = ofWords (G.value env id) := right _ (entryOf_mem found)

theorem NodeTable.Right.lane (right : table.Right G env) {id number : Nat} (found : table.number id = some number)
    (lane : Fin 64) : Lanes.lane number lane = (G.value env id lane).toNat := by
  rw [right.found found, read_expected]

theorem NodeTable.Right.same (right : table.Right G env) {id : Id} {word : Word}
    (found : table.number id = some (word.toNat * ones)) (lane : Fin 64) : G.value env id lane = word := by
  have same := right.lane found lane
  rw [show word.toNat * ones = ofWords fun _ => word by
    have := Elements.small_words (number := word.toNat) word.isLt
    rw [this, BitVec.ofNat_toNat, BitVec.setWidth_eq], read_expected] at same
  exact BitVec.eq_of_toNat_eq same.symm

theorem NodeTable.Right.holds (right : table.Right G env) {id : Id} (holds : table.holds id = true) (lane : Fin 64) :
    G.value env id lane ≠ 0 := by
  obtain ⟨number, found, all⟩ := (Option.any_eq_true _ _).mp holds
  rw [right.found found] at all
  exact Footprint.nonzero_ones all lane

/-! ### Copies -/

private theorem perm_part (high low : Word) (index : Nat) (small : index < 8) :
    permByte high low (BitVec.ofNat 8 index) = (high ++ low).extractLsb' (8 * index) 8 := by
  have value : (BitVec.ofNat 8 index).toNat = index := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  unfold permByte
  rw [value]
  simp only [show ¬13 ≤ index by omega, show ¬index = 12 by omega, show ¬8 ≤ index by omega, ite_false]

/-- Two bytes of a pair of words that make up one of its halves. -/
private theorem joined_half (high low : Word) {index : Nat} {half : Half} (same : ∀ i < 16, half.getLsbD i =
    (high ++ low).getLsbD (8 * index + i)) :
    (high ++ low).extractLsb' (8 * (index + 1)) 8 ++ (high ++ low).extractLsb' (8 * index) 8 = half := by
  refine BitVec.eq_of_getLsbD_eq fun i small => ?_
  rw [same i small, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
  by_cases first : i < 8
  · simp only [first, ite_true, decide_true, Bool.true_and]
  · simp only [first, ite_false, show i - 8 < 8 by omega, decide_true, Bool.true_and]
    congr 1
    omega

private theorem low_bits (high low : Word) (start i : Nat) (small : i < 16) (inside : start + 16 ≤ 32) :
    (low.extractLsb' start 16).getLsbD i = (high ++ low).getLsbD (start + i) := by
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, ite_eq_left (by omega), decide_eq_true small, Bool.true_and]

private theorem high_bits (high low : Word) (start i : Nat) (small : i < 16) :
    (high.extractLsb' start 16).getLsbD i = (high ++ low).getLsbD (32 + start + i) := by
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, ite_eq_right (by omega), decide_eq_true small, Bool.true_and]
  congr 1
  omega

theorem perm_lower (high low : Word) : (AMDGPU.perm high low 0x05040100).extractLsb' 0 16 = low.extractLsb' 0 16 ∧
    (AMDGPU.perm high low 0x05040100).extractLsb' 16 16 = high.extractLsb' 0 16 := by
  rw [perm_low, perm_high]
  constructor
  · show (permByte high low (BitVec.ofNat 8 1) ++ permByte high low (BitVec.ofNat 8 0) : Half) = _
    rw [perm_part _ _ 1 (by decide), perm_part _ _ 0 (by decide)]
    exact joined_half high low (index := 0) fun i small => by rw [low_bits high low 0 i small (by decide)]
  · show (permByte high low (BitVec.ofNat 8 5) ++ permByte high low (BitVec.ofNat 8 4) : Half) = _
    rw [perm_part _ _ 5 (by decide), perm_part _ _ 4 (by decide)]
    exact joined_half high low (index := 4) fun i small => by rw [high_bits high low 0 i small]

theorem perm_upper (high low : Word) : (AMDGPU.perm high low 0x07060302).extractLsb' 0 16 = low.extractLsb' 16 16 ∧
    (AMDGPU.perm high low 0x07060302).extractLsb' 16 16 = high.extractLsb' 16 16 := by
  rw [perm_low, perm_high]
  constructor
  · show (permByte high low (BitVec.ofNat 8 3) ++ permByte high low (BitVec.ofNat 8 2) : Half) = _
    rw [perm_part _ _ 3 (by decide), perm_part _ _ 2 (by decide)]
    exact joined_half high low (index := 2) fun i small => by rw [low_bits high low 16 i small (by decide)]
  · show (permByte high low (BitVec.ofNat 8 7) ++ permByte high low (BitVec.ofNat 8 6) : Half) = _
    rw [perm_part _ _ 7 (by decide), perm_part _ _ 6 (by decide)]
    exact joined_half high low (index := 6) fun i small => by rw [high_bits high low 16 i small]

theorem Graph.origin_sound (wf : G.Wf) (right : table.Right G env) (lane : Fin 64) : ∀ (fuel : Nat) (id : Id) (half : Nat),
    half < 2 → (G.origin table fuel id half).2 < 2 ∧
      G.halfOf env (G.origin table fuel id half).1 lane (G.origin table fuel id half).2 = G.halfOf env id lane half
  | 0, _, _, small => ⟨small, rfl⟩
  | fuel + 1, id, half, small => by
    have next := origin_sound wf right lane fuel
    have halves : half = 0 ∨ half = 1 := by omega
    unfold Graph.origin
    split
    · rename_i condition a b found
      cases holds : table.holds condition with
      | false => exact ⟨small, rfl⟩
      | true =>
        have some := right.holds holds lane
        obtain ⟨bound, same⟩ := next a half small
        refine ⟨bound, same.trans ?_⟩
        simp only [Graph.halfOf, Graph.value_of_get env wf found, Op.eval, LaneOp.eval, List.map_cons, List.map_nil,
          ite_eq_right some]
    · rename_i high low selection found
      have value : G.value env id lane = AMDGPU.perm (G.value env high lane) (G.value env low lane)
          (G.value env selection lane) := by
        rw [Graph.value_of_get env wf found]; rfl
      split
      · rename_i number known
        cases first : number.beq (0x05040100 * ones) with
        | true =>
          rw [Nat.eq_of_beq_eq_true first] at known
          have word := right.same (word := 0x05040100) known lane
          have both := perm_lower (G.value env high lane) (G.value env low lane)
          rcases halves with rfl | rfl
          · obtain ⟨bound, same⟩ := next low 0 (by decide)
            exact ⟨bound, same.trans (by rw [Graph.halfOf, Graph.halfOf, value, word]; exact both.1.symm)⟩
          · obtain ⟨bound, same⟩ := next high 0 (by decide)
            exact ⟨bound, same.trans (by rw [Graph.halfOf, Graph.halfOf, value, word]; exact both.2.symm)⟩
        | false =>
          cases second : number.beq (0x07060302 * ones) with
          | true =>
            rw [Nat.eq_of_beq_eq_true second] at known
            have word := right.same (word := 0x07060302) known lane
            have both := perm_upper (G.value env high lane) (G.value env low lane)
            rcases halves with rfl | rfl
            · obtain ⟨bound, same⟩ := next low 1 (by decide)
              exact ⟨bound, same.trans (by rw [Graph.halfOf, Graph.halfOf, value, word]; exact both.1.symm)⟩
            · obtain ⟨bound, same⟩ := next high 1 (by decide)
              exact ⟨bound, same.trans (by rw [Graph.halfOf, Graph.halfOf, value, word]; exact both.2.symm)⟩
          | false => exact ⟨small, rfl⟩
      · exact ⟨small, rfl⟩
    · rename_i a distance found
      cases test : half.beq 0 && (G.const? distance).any (·.beq 16) with
      | false => exact ⟨small, rfl⟩
      | true =>
        rw [Bool.and_eq_true] at test
        obtain rfl := Nat.eq_of_beq_eq_true test.1
        obtain ⟨number, known, sixteen⟩ := (Option.any_eq_true _ _).mp test.2
        obtain rfl := Nat.eq_of_beq_eq_true sixteen
        obtain ⟨bound, same⟩ := next a 1 (by decide)
        refine ⟨bound, same.trans ?_⟩
        have word : G.value env distance lane = 16 := by
          rw [Graph.value_of_get env wf (Graph.const?_get known)]; rfl
        have value : G.value env id lane = G.value env a lane >>> 16 := by
          rw [Graph.value_of_get env wf found]
          simp only [Op.eval, LaneOp.eval, BinOp.eval, List.map_cons, List.map_nil, word]
          rfl
        rw [Graph.halfOf, Graph.halfOf, value]
        refine BitVec.eq_of_getLsbD_eq fun i inside => ?_
        simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight]
        rw [show 16 * 1 + i = 16 + (16 * 0 + i) by omega]
    · exact ⟨small, rfl⟩

/-! ### Places -/

/-- What a half word at a place has to be, by the tag, the row and the column of the place. -/
abbrev Meaning := Nat → Nat → Nat → Half → Prop

def Meaning.at_ (means : Meaning) (place : Nat) (half : Half) : Prop :=
  means (place / 65536) (place % 65536 / 128) (place % 128) half

theorem Meaning.at_place {means : Meaning} {tag row column : Nat} {half : Half} (rowSmall : row < 512)
    (columnSmall : column < 128) : means.at_ (placeOf tag (128 * row + column)) half ↔ means tag row column half := by
  unfold Meaning.at_ placeOf
  rw [show (65536 * tag + (128 * row + column)) / 65536 = tag by omega,
    show (65536 * tag + (128 * row + column)) % 65536 / 128 = row by omega,
    show (65536 * tag + (128 * row + column)) % 128 = column by omega]

/-- LDS holds the half words of a tile. -/
def Tile.Holds (tile : Tile) (means : Meaning) (memory : Memory) : Prop :=
  ∀ index < tile.count, means.at_ (placeOf tile.tag (tile.code index)) (halfAt memory (2 * index))

theorem Tile.Holds.at_ {tile : Tile} {means : Meaning} {memory : Memory} (holds : tile.Holds means memory)
    {address : Nat} (inside : tile.at_ address ≠ noPlace) : means.at_ (tile.at_ address) (halfAt memory address) := by
  unfold Tile.at_ at inside ⊢
  cases test : (address % 2).beq 0 && (address / 2).blt tile.count with
  | false => rw [test] at inside; exact (inside rfl).elim
  | true =>
    rw [Bool.and_eq_true] at test
    have even := Nat.eq_of_beq_eq_true test.1
    have here := holds (address / 2) (Nat.blt_eq.mp test.2)
    rwa [show 2 * (address / 2) = address by omega] at here

theorem Tile.at_tag {tile : Tile} {address : Nat} (inside : tile.at_ address ≠ noPlace) :
    tile.at_ address / 65536 = tile.tag := by
  unfold Tile.at_ at inside ⊢
  cases test : (address % 2).beq 0 && (address / 2).blt tile.count with
  | false => rw [test] at inside; exact (inside rfl).elim
  | true =>
    have : tile.code (address / 2) < 65536 := Nat.mod_lt _ (by decide)
    rw [cond_true, placeOf]
    omega

/-- The numbers of the entries are in range, whatever the values are. -/
structure Tidy (table : NodeTable) (supply : Supply) : Prop where
  loads : ∀ entry ∈ table.loads, ∀ lane : Fin 64, Lanes.lane entry.2.digit lane < 64 ∧
    (Lanes.lane entry.2.column lane + entry.2.delta) % 4 = 0 ∧
    (Lanes.lane entry.2.column lane + entry.2.delta + 4 ≤ 256)
  held : ∀ entry ∈ supply.held, entry.2.2 < 32
  weights : ∀ entry ∈ supply.weights, entry.2.2 < 32

/-- What belongs to one tag in the registers, nodes and LDS of a wave. -/
structure Supplied (G : Graph) (env : Env) (table : NodeTable) (supply : Supply) (wave : Nat) (means : Meaning)
    (tag : Nat) : Prop where
  loads : ∀ entry ∈ table.loads, entry.2.tensor = tag → ∀ lane : Fin 64, ∀ half < 2,
    means tag (Lanes.lane entry.2.digit lane) ((Lanes.lane entry.2.column lane + entry.2.delta) / 2 + half)
      (G.halfOf env entry.1 lane half)
  held : ∀ entry ∈ supply.held, entry.2.1 = tag → ∀ lane : Fin 64, ∀ half < 2,
    means tag (rightRow wave lane) (16 * (entry.2.2 / 4) + 8 * (lane.val / 32) + 2 * (entry.2.2 % 4) + half)
      (((env.regs.vgpr entry.1)[lane]).extractLsb' (16 * half) 16)
  weights : ∀ entry ∈ supply.weights, entry.2.1 = tag → ∀ lane : Fin 64,
    means tag (leftRow entry.2.2 lane) (rightRow wave lane) (F32.toBf16 .gfx950 (G.value env entry.1 lane))
  tiles : ∀ entry ∈ supply.tiles, entry.2.tag = tag → entry.2.Holds means (env.lds (env.start + entry.1))

theorem rightRow_small (wave : Nat) (lane : Fin 64) : rightRow wave lane < 64 := by
  unfold rightRow; omega

theorem leftRow_small {position : Nat} (small : position < 32) (lane : Fin 64) : leftRow position lane < 64 := by
  unfold leftRow; omega

theorem placeOf_tag {tag code : Nat} (small : code < 65536) : placeOf tag code / 65536 = tag := by
  unfold placeOf; omega

/-- The half word of a node is what its place says. -/
theorem Graph.leaf_sound (wf : G.Wf) (right : table.Right G env) (tidy : Tidy table supply)
    (transpose : BlockTranspose (device .gfx950)) {wave : Nat} {means : Meaning} {id half : Nat} (small : half < 2)
    (lane : Fin 64) {place : Nat} (found : (G.leaf table supply id half).place wave lane = place)
    (inside : place ≠ noPlace) (supplied : Supplied G env table supply wave means (place / 65536)) :
    means.at_ place (G.halfOf env id lane half) := by
  obtain ⟨small', same⟩ := G.origin_sound wf right lane 12 id half small
  rw [← same]
  unfold Graph.leaf at found
  generalize G.origin table 12 id half = source at *
  obtain ⟨source, half⟩ := source
  dsimp only at found small' same ⊢
  have laneSmall := lane.isLt
  split at found
  · rename_i load listed
    have member := entryOf_mem listed
    obtain ⟨digit, aligned, wide⟩ := tidy.loads _ member lane
    dsimp only at digit aligned wide
    subst found
    simp only [Leaf.place] at inside supplied ⊢
    rw [show (Lanes.lane load.column lane + (load.delta + 2 * half)) / 2 =
      (Lanes.lane load.column lane + load.delta) / 2 + half by omega] at supplied ⊢
    rw [placeOf_tag (by omega)] at supplied
    exact (Meaning.at_place (by omega) (by omega)).mpr (supplied.loads _ member rfl lane half small')
  · split at found
    · rename_i interval delta offset node
      split at found
      · rename_i address tile known listed
        have member := entryOf_mem listed
        subst found
        simp only [Leaf.place] at inside supplied ⊢
        rw [Tile.at_tag inside] at supplied
        have here := (supplied.tiles _ member rfl).at_ inside
        rw [right.lane known] at here ⊢
        rw [Graph.halfOf, Graph.value_of_get env wf node]
        simp only [List.map_cons, List.map_nil, Op.eval]
        rw [read_half _ _ small', Nat.add_assoc]
        exact here
      · exact (inside found.symm).elim
    · rename_i interval delta upper offset node
      split at found
      · rename_i address tile known listed
        have member := entryOf_mem listed
        subst found
        simp only [Leaf.place] at inside supplied ⊢
        rw [Tile.at_tag inside] at supplied
        have here := (supplied.tiles _ member rfl).at_ inside
        have bit : upper.toNat < 2 := by cases upper <;> decide
        have item : (Fin.ofNat 4 (2 * upper.toNat + half)).val = 2 * upper.toNat + half := Nat.mod_eq_of_lt (by omega)
        have moved := transposed_half transpose (env.lds (env.start + interval))
          (Vector.ofFn fun lane => (G.value env offset lane).toNat + delta) lane bit small'
        have source_ : (transposedItem lane (Fin.ofNat 4 (2 * upper.toNat + half))).1.val =
            lane.val / 16 * 16 + lane.val % 16 / 4 + 4 * (2 * upper.toNat + half) := by
          simp only [transposedItem, item]
          exact Nat.mod_eq_of_lt (by omega)
        have column : (transposedItem lane (Fin.ofNat 4 (2 * upper.toNat + half))).2 = Fin.ofNat 4 (lane.val % 4) := by
          simp only [transposedItem]
          exact Fin.ext (by simp)
        rw [Graph.halfOf, Graph.value_of_get env wf node]
        simp only [List.map_cons, List.map_nil, Op.eval]
        rw [show decide (upper.toNat = 1) = upper by cases upper <;> rfl] at moved
        rw [moved, column, item_word _ _ (by omega)]
        simp only [Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta]
        rw [read_half _ _ (by omega)]
        rw [← source_, right.lane known] at here ⊢
        convert here using 2
        omega
      · exact (inside found.symm).elim
    · rename_i register node
      split at found
      · rename_i tag position listed
        have member := entryOf_mem listed
        have positionSmall := tidy.held _ member
        dsimp only at positionSmall
        have row := rightRow_small wave lane
        subst found
        simp only [Leaf.place] at inside supplied ⊢
        rw [placeOf_tag (by omega)] at supplied
        refine (Meaning.at_place (by omega) (by omega)).mpr ?_
        have here := supplied.held _ member rfl lane half small'
        rw [Graph.halfOf, Graph.value_of_get env wf node]
        exact here
      · exact (inside found.symm).elim
    · rename_i a b node
      split at found
      · rename_i tag position listed
        have member := entryOf_mem listed
        have positionSmall := tidy.weights _ member
        dsimp only at positionSmall
        have row := rightRow_small wave lane
        have left := leftRow_small positionSmall lane
        subst found
        simp only [Leaf.place] at inside supplied ⊢
        rw [placeOf_tag (by omega)] at supplied
        refine (Meaning.at_place (by omega) (by omega)).mpr ?_
        have here := supplied.weights _ member rfl lane
        have both := cvtPk_halves .gfx950 (G.value env a lane) (G.value env b lane)
        rw [Graph.halfOf, Graph.value_of_get env wf node]
        have halves : half = 0 ∨ half = 1 := by omega
        rcases halves with rfl | rfl
        · exact both.1 ▸ here
        · exact both.2 ▸ here
      · exact (inside found.symm).elim
    · exact (inside found.symm).elim

end AMDGPU.Symbolic
