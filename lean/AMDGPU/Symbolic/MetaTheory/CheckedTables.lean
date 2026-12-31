import AMDGPU.Symbolic.Checked

/-!
`checkWords` from evaluations that the kernel does one at a time. The run, the numbers of the LDS
addresses and the writers of the words of LDS are given as literals, so that no evaluation computes one
of them again for each lane.
-/

namespace AMDGPU.Symbolic.Checked

/-- The numbers of each LDS address, by wave and lane. -/
abbrev NumberTable := List (Id × List (List Nat))

def numberTable (G : Graph) (waves : Nat) (events : List Event) : NumberTable :=
  (ldsNodes events).map fun id => (id, numbers G waves id)

def NumberTable.places (table : NumberTable) : Places := table.map fun entry => (entry.1, lookup entry.2)

/-- Each site with the word it stores. -/
def addressed (places : Places) (sites : List Site) : List (Nat × Site) :=
  sites.map fun site => (((places.at_ site.offset site.wave site.lane).getD 0 + site.delta) / 4, site)

def writerIn (table : List Site) (word : Nat) : Site := table.getD word ⟨0, 0, 0, 0, 0⟩

/-- The parts of `checkTrace` that need no table. -/
def plainOk (last : SymPoint) (events : List Event) : Bool :=
  let G := last.regs.graph
  let stores := ldsStores 0 events
  last.finished && (last.interval.beq 1 && (ordered G && (timely G [settledSize G G.size 0, G.size] events &&
    (onceOk stores && (listedOk events stores 0 && events.all (ldsEventSpares [0]))))))

theorem places_of_table {G : Graph} {waves : Nat} {events : List Event} {table : NumberTable}
    (h : numberTable G waves events = table) : places G waves events = table.places := by
  subst h
  simp only [places, NumberTable.places, numberTable, List.map_map, Function.comp_def]

theorem checkWords_of_tables {target : AMDGPU.Target} {mode : Decode.Mode} {words : List Nat} {waves bytes share : Nat}
    {last : SymPoint} {events : List Event} {table : NumberTable} {located : List (Nat × Site)}
    {writers : List Site}
    (traced : trace target mode words 64 = some (last, events))
    (plain : plainOk last events = true)
    (numbered : numberTable last.regs.graph waves events = table)
    (sited : addressed table.places (sites waves share (ldsStores 0 events)) = located)
    (named : (List.range (bytes / 4)).map (writer located) = writers)
    (placed : placesOk last.regs.graph known depth waves table.places = true)
    (stored : storesOk last.regs.graph table.places waves bytes events (writerIn writers) (canon share) 0 = true)
    (written : writersOk table.places waves (bytes / 4) (ldsStores 0 events) (writerIn writers) = true)
    (each : (events.all fun event => isGlobal event ||
      ldsEventOk last.regs.graph table.places waves bytes [0] event) = true) :
    checkWords target mode { waves, bytes, share } words = true := by
  have same : writerTable { waves, bytes, share } last.regs.graph events = writers := by
    subst named sited
    unfold writerTable
    rw [places_of_table numbered]
    rfl
  unfold plainOk at plain
  simp only [Bool.and_eq_true] at plain
  obtain ⟨finished, interval, ordered, time, once, listed, spares⟩ := plain
  unfold checkWords
  rw [traced]
  dsimp only
  unfold checkTrace
  dsimp only
  rw [same, places_of_table numbered]
  change (_ && placesOk _ _ _ _ _ && storesOk _ _ _ _ _ (writerIn writers) _ _ && _ && _ &&
    writersOk _ _ _ _ (writerIn writers) && _ && _) = true
  rw [finished, interval, ordered, time, once, listed, spares, placed, stored, written, each]
  rfl

end AMDGPU.Symbolic.Checked
