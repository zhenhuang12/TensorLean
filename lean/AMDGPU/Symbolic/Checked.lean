import AMDGPU.Frontend.DecodeMode
import AMDGPU.Symbolic.Meaning.StoredWords

/-!
One check for a compiled kernel without branches whose waves are full. `checkWords` decodes the captured
words, runs them symbolically and decides every fact about control flow, wait states, registers and LDS
that does not depend on the launch arguments. `MetaTheory.Checked` proves what a successful check means, so a
kernel needs its words and one evaluation of this function, and no generated proof.
-/

namespace AMDGPU.Symbolic

/-- What the check is told about a kernel. None of it is trusted. A wrong entry makes the check fail. -/
structure Layout where
  /-- Where the run starts, in words. Before it lies the code that loads preloaded arguments. -/
  entry : Nat := 64
  waves : Nat
  /-- Bytes of LDS of one workgroup. -/
  bytes : Nat
  /-- The lanes of a group of `share` consecutive ones store the same values. -/
  share : Nat := 1
  deriving DecidableEq, Repr

namespace Checked

/-- `EXEC` of a full wave. -/
def fullExec : List (SReg × Word) := [(execReg, 0xffffffff), (execReg + 1, 0xffffffff)]

def start (entry : Nat) : SymPoint := { regs := .launch fullExec, pc := entry }

/-- The symbolic run of the decoded words. A branch on an unknown condition makes it fail. -/
def trace (target : AMDGPU.Target) (mode : Decode.Mode) (words : List Nat) (entry : Nat) :
    Option (SymPoint × List Event) :=
  match Decode.codeInMode target mode words with
  | .error _ => none
  | .ok entries =>
    match run (Code.ofEntries entries) [] (words.length + 1) [] (start entry) with
    | .error _ => none
    | .ok result => some result

/-- Work items are numbered from 0 through the waves of a workgroup. Nothing else is used. -/
def known (wave : Nat) : Known where
  sgpr _ := none
  item := 64 * wave
  argument _ := none
  product _ _ := none

/-- How deep the address of an LDS operation may be nested. -/
def depth : Nat := 40

/-- The nodes that are addresses in LDS. -/
def ldsNodes : List Event → List Id
  | [] => []
  | .access _ (.vload _ _ _ (.lds offset) _) :: rest | .access _ (.store _ _ (.lds offset) _ _) :: rest
  | .access _ (.tload _ _ offset _) :: rest | .access _ (.bload _ _ offset _) :: rest
  | .check (.aligned _ _ offset _ _) :: rest =>
    let others := ldsNodes rest
    bif others.any (·.beq offset) then others else offset :: others
  | _ :: rest => ldsNodes rest

/-- The numbers a node has, by wave and lane. -/
def numbers (G : Graph) (waves : Nat) (id : Id) : List (List Nat) :=
  (List.range waves).map fun wave => (List.range 64).map fun lane =>
    match G.affine (known wave) depth (Fin.ofNat 64 lane) id with
    | some ⟨value, []⟩ => value
    | _ => 0x100000000

def lookup (table : List (List Nat)) (wave lane : Nat) : Nat := ((table[wave]?).bind (·[lane]?)).getD 0

def places (G : Graph) (waves : Nat) (events : List Event) : Places :=
  (ldsNodes events).map fun id => (id, lookup (numbers G waves id))

/-- The words that the operations of an interval store, by address and data. -/
def ldsStores (interval : Nat) : List Event → List (Id × List (Nat × Id))
  | [] => []
  | .access at_ (.store _ _ (.lds offset) data _) :: rest =>
    bif at_.beq interval then (offset, data) :: ldsStores interval rest else ldsStores interval rest
  | _ :: rest => ldsStores interval rest

/-- The first lane of the group. -/
def canon (share lane : Nat) : Nat := lane / share * share

/-- The sites of the stores, one for each group of lanes. -/
def sites (waves share : Nat) (stores : List (Id × List (Nat × Id))) : List Site :=
  stores.flatMap fun store => store.2.flatMap fun word => (List.range waves).flatMap fun wave =>
    (List.range (64 / share)).map fun group => ⟨wave, group * share, store.1, word.1, word.2⟩

/-- Which site stores a word. -/
def writer (sites : List (Nat × Site)) (word : Nat) : Site :=
  match sites.find? fun entry => entry.1.beq word with
  | some entry => entry.2
  | none => ⟨0, 0, 0, 0, 0⟩

/-- A table of the writers of all words in the order of the words. -/
def writers (words : Nat) (places : Places) (sites : List Site) : List Site :=
  let addressed := sites.map fun site =>
    (((places.at_ site.offset site.wave site.lane).getD 0 + site.delta) / 4, site)
  (List.range words).map (writer addressed)

/-- The first bound is the number of nodes the first interval uses, and the last one the whole graph. -/
def settledSize (G : Graph) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, id =>
    match G.get id with
    | some node => bif node.op.settledBy 0 then settledSize G fuel (id + 1) else id
    | none => id

/-- Every operand of a node comes before it. -/
def ordered (G : Graph) : Bool :=
  (List.range G.size).all fun id => (G.get id).all fun node => node.args.all (·.blt id)

/-- The event is an operation on global memory. -/
def isGlobal : Event → Bool
  | .access _ op => op.isGlobal
  | _ => false

def writerTable (layout : Layout) (G : Graph) (events : List Event) : List Site :=
  writers (layout.bytes / 4) (places G layout.waves events)
    (sites layout.waves layout.share (ldsStores 0 events))

/-- The site that stores a word of LDS. -/
def writerOf (layout : Layout) (G : Graph) (events : List Event) (word : Nat) : Site :=
  (writerTable layout G events).getD word ⟨0, 0, 0, 0, 0⟩

/-- No two stores to LDS have a word in common. -/
def onceOk : List (Id × List (Nat × Id)) → Bool
  | [] => true
  | (offset, data) :: rest => (rest.all fun other => !(offset.beq other.1) ||
      data.all fun word => other.2.all fun word' => !(word.1.beq word'.1)) && onceOk rest

/-- The facts that are decided for a run with one barrier, where LDS is written before it and read after it. Events on global memory are left. -/
def checkTrace (layout : Layout) (last : SymPoint) (events : List Event) : Bool :=
  let G := last.regs.graph
  let places := places G layout.waves events
  let words := layout.bytes / 4
  let stores := ldsStores 0 events
  let writers := writerTable layout G events
  let writer (word : Nat) := writers.getD word ⟨0, 0, 0, 0, 0⟩
  last.finished && last.interval.beq 1 && ordered G &&
    timely G [settledSize G G.size 0, G.size] events &&
    placesOk G known depth layout.waves places &&
    storesOk G places layout.waves layout.bytes events writer (canon layout.share) 0 &&
    onceOk stores &&
    listedOk events stores 0 &&
    writersOk places layout.waves words stores writer &&
    events.all (ldsEventSpares [0]) &&
    events.all fun event => isGlobal event || ldsEventOk G places layout.waves layout.bytes [0] event

/-- The whole check. The captured words and the mode of their descriptor are the only input besides `layout`. -/
def checkWords (target : AMDGPU.Target) (mode : Decode.Mode) (layout : Layout) (words : List Nat) : Bool :=
  match trace target mode words layout.entry with
  | none => false
  | some (last, events) => checkTrace layout last events

end Checked

end AMDGPU.Symbolic
