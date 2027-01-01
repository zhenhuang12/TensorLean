import AMDGPU.Symbolic.Elements

/-!
The places of all global accesses of a run as a table, and a check that no two stores of a workgroup write to one
word. `MetaTheory.Places` proves what the table says.
-/

namespace AMDGPU.Symbolic

/-- A load or store of elements. `words` has the distances from the place, and for a store the nodes of the data. -/
structure ElementSite where
  place : Elements
  stores : Bool
  words : List (Nat × Id)
  deriving DecidableEq, Repr

def Event.site? (G : Graph) (forms : Log (Option Wide)) (at_ : Coordinates) (buffers : List RowTensor) :
    Event → Option ElementSite
  | .access _ op => match op with
    | .vload _ _ _ address deltas => (G.locate forms at_ buffers address deltas).map fun place =>
      ⟨place, false, deltas.map (·, 0)⟩
    | .store _ _ address data _ => (G.locate forms at_ buffers address (data.map (·.1))).map fun place =>
      ⟨place, true, data⟩
    | _ => none
  | _ => none

/-- The sites of a run from these heads, in program order. -/
def Heads.sites (heads : Heads) (names : List (Id × Nat)) (setting : Setting) (run : SymPoint × List Event) :
    List ElementSite :=
  let forms := heads.forms ⟨names, setting.short⟩ run.1.regs.graph
  run.2.filterMap (·.site? run.1.regs.graph forms setting.coordinates setting.tensors)

/-- Whether all blocks of rows are numbered by these atoms and all stores go to these tensors. -/
def sitesWithin (blocks : List Nat) (outputs : List RowTensor) (sites : List ElementSite) : Bool :=
  sites.all fun site => blocks.contains site.place.block && (!site.stores || outputs.contains site.place.buffer)

/-- The stores among the sites write to rows of the block `block`. -/
def storesIn (block : Nat) (sites : List ElementSite) : Bool :=
  sites.all fun site => !site.stores || site.place.block.beq block

/-- No load is from one of these tensors. -/
def loadsApart (outputs : List RowTensor) (sites : List ElementSite) : Bool :=
  sites.all fun site => site.stores || !outputs.contains site.place.buffer

def loadsOnly (sites : List ElementSite) : Bool := sites.all fun site => !site.stores

/-- The number of a stored word among the words of the workgroup, for tensors with at most 64 words in a row. -/
def ElementSite.key (outputs : List RowTensor) (site : ElementSite) (delta lane : Nat) : Nat :=
  4096 * outputs.idxOf site.place.buffer + 64 * Lanes.lane site.place.digit lane +
    (Lanes.lane site.place.column lane + delta) / 4

/-- Adds the numbers to a set, unless one is in it already. -/
def addFresh : List Nat → Nat → Option Nat
  | [], seen => some seen
  | number :: rest, seen =>
    bif seen.testBit number then none else force (seen ||| 1 <<< number) fun seen => addFresh rest seen

/-- The numbers of all words that the sites store. -/
def storedKeys (outputs : List RowTensor) (sites : List ElementSite) : List Nat :=
  sites.flatMap fun site => bif site.stores then
    site.words.flatMap fun word => (List.range 64).map fun lane => site.key outputs word.1 lane
  else []

/-- No two stores of the waves write to one word. -/
def storesApart (outputs : List RowTensor) (waves : List (List ElementSite)) : Bool :=
  (addFresh (waves.flatMap (storedKeys outputs)) 0).isSome

end AMDGPU.Symbolic
