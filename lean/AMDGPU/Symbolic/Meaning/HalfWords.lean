import AMDGPU.Symbolic.Places

/-!
Half words that a run moves between registers and LDS. Each half word is an element of a tensor or a weight that the
run calculates, and its place is one number: the tag of what it belongs to, its row and one of 128 columns.
`Leaf.place` finds the place of a half word in a register, and a `Tile` lists the places of the half words in LDS.
`MetaTheory.HalfWords` proves what the checks say.
-/

namespace AMDGPU.Symbolic

/-- The first entry of a node. -/
def entryOf {α : Type} : List (Id × α) → Id → Option α
  | [], _ => none
  | entry :: rest, id => bif entry.1.beq id then some entry.2 else entryOf rest id

/-- A word that a node loads from a tensor of the setting, with a row in the block and a first byte for each lane. -/
structure LoadedWord where
  tensor : Nat
  digit : Nat
  column : Nat
  delta : Nat
  deriving DecidableEq, Repr

/-- What the address forms say about nodes of a run in one wave: packed numbers and loaded words. -/
structure NodeTable where
  numbers : List (Id × Nat)
  loads : List (Id × LoadedWord)
  deriving DecidableEq, Repr

/-- The forms show the table. `blocks` names the block of each tensor. -/
def NodeTable.shown (table : NodeTable) (G : Graph) (forms : Log (Option Wide)) (setting : Setting)
    (blocks : Nat → Nat) : Bool :=
  (table.numbers.all fun entry => match (forms.get entry.1).join with
    | some ⟨number, []⟩ => number.beq entry.2
    | _ => false) &&
  table.loads.all fun entry => match G.get entry.1 with
    | some ⟨.readBuffer false delta, [low, high, offset, records]⟩ =>
      delta.beq entry.2.delta && match G.locate forms setting.coordinates setting.tensors
          (.buffer low high offset records) [delta], setting.tensors[entry.2.tensor]? with
        | some place, some tensor => decide (place.buffer = tensor) && (place.block.beq (blocks entry.2.tensor) &&
          (place.digit.beq entry.2.digit && place.column.beq entry.2.column))
        | _, _ => false
    | _ => false

def NodeTable.number (table : NodeTable) (id : Id) : Option Nat := entryOf table.numbers id

/-- The number of a node is not 0 in any lane. -/
def NodeTable.holds (table : NodeTable) (id : Id) : Bool :=
  (table.number id).any fun number => (Lanes.nonzero number).beq Lanes.ones

/-- The node and its half that a half of a node is a copy of. -/
def Graph.origin (G : Graph) (table : NodeTable) : Nat → Id → Nat → Id × Nat
  | 0, id, half => (id, half)
  | fuel + 1, id, half => match G.get id with
    | some ⟨.lanes .select, [condition, a, _]⟩ => bif table.holds condition then G.origin table fuel a half else (id, half)
    | some ⟨.lanes (.vop3 .perm), [high, low, selection]⟩ => match table.number selection with
      | some number =>
        bif number.beq (0x05040100 * Lanes.ones) then
          bif half.beq 0 then G.origin table fuel low 0 else G.origin table fuel high 0
        else bif number.beq (0x07060302 * Lanes.ones) then
          bif half.beq 0 then G.origin table fuel low 1 else G.origin table fuel high 1
        else (id, half)
      | none => (id, half)
    | some ⟨.lanes (.bin .shr), [a, distance]⟩ =>
      bif half.beq 0 && (G.const? distance).any (·.beq 16) then G.origin table fuel a 1 else (id, half)
    | _ => (id, half)

/-- The places of half words in the first `2 * count` bytes of LDS. Each has 16 bits in `codes`. -/
structure Tile where
  tag : Nat
  count : Nat
  codes : Nat
  deriving DecidableEq, Repr

/-- The number of half word `code` of a tensor or of weights. -/
def placeOf (tag code : Nat) : Nat := 65536 * tag + code

/-- A number that is no place. -/
def noPlace : Nat := 0x100000000

def Tile.code (tile : Tile) (index : Nat) : Nat := (tile.codes >>> (16 * index)) % 65536

/-- The place of the half word at an address. -/
def Tile.at_ (tile : Tile) (address : Nat) : Nat :=
  bif (address % 2).beq 0 && (address / 2).blt tile.count then placeOf tile.tag (tile.code (address / 2)) else noPlace

/-- The row of the second factor of a product for a lane. Waves 1 and 3 work on the second 32 rows. -/
def rightRow (wave lane : Nat) : Nat := 32 * (wave % 2) + lane % 32

/-- The row of the first factor of register `position` of two products of 16 registers. -/
def leftRow (position lane : Nat) : Nat :=
  32 * (position / 16) + (8 * (position % 16 / 4) + 4 * (lane / 32) + position % 4)

/-- What the checks take for granted about a run: LDS in its intervals, the registers that hold elements at its start,
and the nodes that hold weights. Register `position` of a tensor has 4 of its columns in each lane. -/
structure Supply where
  tiles : List (Nat × Tile)
  held : List (VReg × Nat × Nat)
  weights : List (Id × Nat × Nat)
  deriving DecidableEq, Repr

/-- Where a half word in a register comes from. -/
inductive Leaf where
  | element (tag digit column shift : Nat)
  | loaded (tile : Tile) (address shift : Nat)
  | transposed (tile : Tile) (address shift item : Nat)
  | register (tag position half : Nat)
  | weight (tag position : Nat)
  | other
  deriving Repr

def Graph.leaf (G : Graph) (table : NodeTable) (supply : Supply) (id half : Nat) : Leaf :=
  match G.origin table 12 id half with
  | (source, half) => match entryOf table.loads source with
    | some load => .element load.tensor load.digit load.column (load.delta + 2 * half)
    | none => match G.get source with
      | some ⟨.readLds interval delta, [offset]⟩ => match table.number offset, entryOf supply.tiles interval with
        | some address, some tile => .loaded tile address (delta + 2 * half)
        | _, _ => .other
      | some ⟨.readTransposed .gfx950 interval delta upper, [offset]⟩ =>
        match table.number offset, entryOf supply.tiles interval with
        | some address, some tile => .transposed tile address delta (2 * upper.toNat + half)
        | _, _ => .other
      | some ⟨.vgpr register, []⟩ => match entryOf supply.held register with
        | some (tag, position) => .register tag position half
        | none => .other
      | some ⟨.lanes (.vop2 (.cvtPkBf16 .gfx950)), [a, b]⟩ =>
        match entryOf supply.weights (bif half.beq 0 then a else b) with
        | some (tag, position) => .weight tag position
        | none => .other
      | _ => .other

def Leaf.place (wave lane : Nat) : Leaf → Nat
  | .element tag digit column shift =>
    placeOf tag (128 * Lanes.lane digit lane + (Lanes.lane column lane + shift) / 2)
  | .loaded tile address shift => tile.at_ (Lanes.lane address lane + shift)
  | .transposed tile address shift item =>
    tile.at_ (Lanes.lane address (lane / 16 * 16 + lane % 16 / 4 + 4 * item) + shift + 2 * (lane % 4))
  | .register tag position half =>
    placeOf tag (128 * rightRow wave lane + (16 * (position / 4) + 8 * (lane / 32) + 2 * (position % 4) + half))
  | .weight tag position => placeOf tag (128 * leftRow position lane + rightRow wave lane)
  | .other => noPlace

/-! ### LDS -/

/-- Half `half` of node `data`, which every lane stores `delta` bytes after node `offset`. -/
structure StoredHalf where
  offset : Id
  delta : Nat
  data : Id
  half : Nat
  deriving DecidableEq, Repr

def NodeTable.full (table : NodeTable) (id : Id) : Bool := (table.number id).any (·.beq Lanes.full)

/-- The event stores the half in `interval`. -/
def StoredHalf.storedBy (stored : StoredHalf) (table : NodeTable) (interval : Nat) : Event → Bool
  | .access at_ (.store low high (.lds offset) data _) => at_.beq interval && (offset.beq stored.offset &&
      ((table.full low && table.full high) && (stored.half.blt 2 &&
        data.any fun entry => entry.1.beq stored.delta && entry.2.beq stored.data)))
  | .access at_ (.nstore true low high (.lds offset) delta data) => at_.beq interval && (offset.beq stored.offset &&
      ((table.full low && table.full high) && (stored.half.beq 0 && (delta.beq stored.delta && data.beq stored.data))))
  | _ => false

/-- All halves that are stored in `interval`. -/
def storedHalves (interval : Nat) (events : List Event) : List StoredHalf :=
  events.flatMap fun
    | .access at_ (.store _ _ (.lds offset) data _) => bif at_.beq interval then
        data.flatMap fun entry => [⟨offset, entry.1, entry.2, 0⟩, ⟨offset, entry.1, entry.2, 1⟩] else []
    | .access at_ (.nstore _ _ _ (.lds offset) delta data) => bif at_.beq interval then [⟨offset, delta, data, 0⟩] else []
    | _ => []

/-- The address of a stored half. -/
def StoredHalf.address (stored : StoredHalf) (place lane : Nat) : Nat :=
  Lanes.lane place lane + stored.delta + 2 * stored.half

/-- Every stored half is the one that the tile lists at its address. -/
def Tile.fits (tile : Tile) (G : Graph) (table : NodeTable) (supply : Supply) (wave interval : Nat)
    (events : List Event) (halves : List StoredHalf) : Bool :=
  halves.all fun stored => events.any (stored.storedBy table interval) &&
    match table.number stored.offset with
    | some place =>
      let leaf := G.leaf table supply stored.data stored.half
      (List.range 64).all fun lane => force (tile.at_ (stored.address place lane)) fun place =>
        place.blt noPlace && place.beq (leaf.place wave lane)
    | none => false

/-- The wave stores the half words that `writers` assigns to it. An entry has 32 bits, with the wave, the lane and the
position of the stored half. -/
def Tile.covered (tile : Tile) (table : NodeTable) (writers wave : Nat) (halves : List StoredHalf) : Bool :=
  (List.range tile.count).all fun index => force ((writers >>> (32 * index)) % 0x100000000) fun entry =>
    bif (entry % 4).beq wave then
      match halves[entry / 256]? with
      | some stored => (table.number stored.offset).any fun place =>
        (stored.address place (entry / 4 % 64)).beq (2 * index)
      | none => false
    else true

/-! ### Products -/

/-- Product `k` of a step of 16 reads half `k % 2` of register `k % 8 / 2` in lane `line + 32 * (k / 8)`. Each
register is checked in all lanes. -/
def factorFits (G : Graph) (table : NodeTable) (supply : Supply) (wave : Nat) (registers : List Id)
    (place : Nat → Nat → Nat) : Bool :=
  (List.range 4).all fun register => (List.range 2).all fun half =>
    let leaf := G.leaf table supply (registers.getD register 0) half
    (List.range 64).all fun lane =>
      force (leaf.place wave lane) fun here => here.blt noPlace &&
        here.beq (place (lane % 32) (8 * (lane / 32) + 2 * register + half))

end AMDGPU.Symbolic
