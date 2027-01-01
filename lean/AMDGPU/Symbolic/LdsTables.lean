import AMDGPU.Symbolic.Meaning.LaneSymmetry
import AMDGPU.Symbolic.Meaning.StoredWords
import AMDGPU.Symbolic.Meaning.SwappedHalves

/-!
The use of LDS by a run with any number of barriers. A kernel describes it by tables: the number that each
address node has in every lane, and which lane stores which word in each interval. `LdsTables.check` compares
the tables with the run, and `MetaTheory.LdsTables` proves what a successful check means for every launch.
No table is trusted.
-/

namespace AMDGPU.Symbolic

structure LdsTables where
  waves : Nat := 4
  /-- Bytes of LDS of one workgroup. -/
  bytes : Nat := 32768
  /-- What wave `wave` knows before the run. -/
  known : Nat → Known
  /-- How deep an address may be nested. -/
  depth : Nat := 60
  /-- The numbers of the address nodes. -/
  places : Places
  /-- The intervals in which LDS is written. -/
  storing : List Nat
  /-- How many words from address 0 on an interval stores. -/
  words : Nat → Nat
  /-- The store of each word of an interval. -/
  writer : Nat → Nat → Site
  /-- The lane that `writer` names among those that store the same word. -/
  canon : Nat → Nat → Nat := fun _ lane => lane
  /-- The intervals in which lanes store the same word after they combined the same numbers in a different
  order. Their values agree if the nodes of `numbers` are no NaN. -/
  swapped : List Nat := []
  numbers : List Id := []
  /-- The partial results that those lanes agree on, in the order of the calculation. -/
  links : List Id := []

namespace LdsTables

/-- The words that the operations of an interval store, by address and data. -/
def stores (interval : Nat) : List Event → List (Id × List (Nat × Id))
  | [] => []
  | .access at_ (.store _ _ (.lds offset) data _) :: rest =>
    bif at_.beq interval then (offset, data) :: stores interval rest else stores interval rest
  | _ :: rest => stores interval rest

/-- The lane that `canon` names computes the same values as the storing lane. -/
def canonOk (tables : LdsTables) (G : Graph) (interval : Nat) (events : List Event) : Bool :=
  (List.range 64).all fun lane => force (tables.canon interval lane) fun other =>
    other.beq lane || (other.blt 64 && (stores interval events).all fun store => store.2.all fun entry =>
      G.agree tables.depth (Fin.ofNat 64 other) (Fin.ofNat 64 lane) entry.2 entry.2)

/-- `canonOk` for lanes that exchange operands, if the nodes of `numbers` are no NaN. -/
def swappedOk (tables : LdsTables) (G : Graph) (interval : Nat) (events : List Event) : Bool :=
  (List.range tables.waves).all fun wave => waveOk wave
where
  waveOk (wave : Nat) : Bool := (List.range 64).all fun lane =>
    force (tables.canon interval lane) fun other => other.beq lane ||
      G.agreeLinks (tables.known wave) tables.numbers tables.depth (Fin.ofNat 64 other) (Fin.ofNat 64 lane) []
          tables.links &&
        (stores interval events).all fun store => store.2.all fun entry =>
          G.agreeNumbers (tables.known wave) tables.numbers
            (isLink (Fin.ofNat 64 other) (Fin.ofNat 64 lane) tables.links) tables.depth (Fin.ofNat 64 other)
            (Fin.ofNat 64 lane) entry.2 entry.2

/-- Whether an event is an operation of LDS or of private memory, or a check of an address, which `check`
covers. The others are operations of global memory and the conditions that the run assumes. -/
def covers : Event → Bool
  | .access _ (.deliver ..) => true
  | .access _ op => !op.isGlobal
  | .check _ => true
  | _ => false

/-- Each word of an interval is stored by the lane that the tables name. -/
def writersListed (tables : LdsTables) (G : Graph) (events : List Event) (interval : Nat) : Bool :=
  storesOk G tables.places tables.waves tables.bytes events (tables.writer interval) (tables.canon interval)
      interval &&
    writersOk tables.places tables.waves (tables.words interval) (stores interval events)
      (tables.writer interval) &&
    listedOk events (stores interval events) interval

def checkInterval (tables : LdsTables) (G : Graph) (events : List Event) (interval : Nat) : Bool :=
  tables.writersListed G events interval &&
    bif tables.swapped.contains interval then tables.swappedOk G interval events
    else tables.canonOk G interval events

/-- All facts about LDS of a run. -/
def check (tables : LdsTables) (G : Graph) (events : List Event) : Bool :=
  placesOk G tables.known tables.depth tables.waves tables.places &&
    events.all (ldsEventSpares tables.storing) &&
    (events.all fun event => !covers event ||
      ldsEventOk G tables.places tables.waves tables.bytes tables.storing event) &&
    tables.storing.all (tables.checkInterval G events)

/-- `check` without the comparison of what several lanes store in one word. It decides who stores each word, and
that every access is aligned, in bounds and free of races. -/
def sitesOk (tables : LdsTables) (G : Graph) (events : List Event) : Bool :=
  placesOk G tables.known tables.depth tables.waves tables.places &&
    events.all (ldsEventSpares tables.storing) &&
    (events.all fun event => !covers event ||
      ldsEventOk G tables.places tables.waves tables.bytes tables.storing event) &&
    tables.storing.all (tables.writersListed G events)

/-- No two stores of an interval have a word at the same address node and distance. -/
def onceOk (tables : LdsTables) (events : List Event) : Bool :=
  tables.storing.all fun interval => distinct (stores interval events)
where
  distinct : List (Id × List (Nat × Id)) → Bool
    | [] => true
    | (offset, data) :: rest => (rest.all fun other => !offset.beq other.1 ||
        data.all fun word => other.2.all fun word' => !word.1.beq word'.1) && distinct rest

end LdsTables

end AMDGPU.Symbolic
