import AMDGPU.Symbolic.Affine
import AMDGPU.Symbolic.Meaning.StoredRuns

/-!
LDS as a table of words. When every LDS address of a run is a known number for each lane, evaluation
decides that each word has one writer, and names the lane and the node whose value a later interval reads.
`MetaTheory.StoredWords` proves this.
-/

namespace AMDGPU.Symbolic

/-- The numbers that some nodes have in lane `lane` of wave `wave`, whatever the launch parameters are. -/
abbrev Places := List (Id × (Nat → Nat → Nat))

def Places.at_ (places : Places) (id wave lane : Nat) : Option Nat :=
  match places.find? fun entry => entry.1.beq id with
  | some entry => some (entry.2 wave lane)
  | none => none

/-- Evaluation of the graph gives these numbers. -/
def placesOk (G : Graph) (known : Nat → Known) (depth waves : Nat) (places : Places) : Bool :=
  places.all fun entry => (List.range waves).all fun wave => (List.range 64).all fun lane =>
    force wave fun wave => force lane fun lane =>
      match G.affine (known wave) depth (Fin.ofNat 64 lane) entry.1 with
      | some ⟨value, []⟩ => value.beq (entry.2 wave lane) && value.blt 0x100000000
      | _ => false

/-- The linear forms that some nodes have in lane `lane` of wave `wave`. -/
abbrev Forms := List (Id × (Nat → Nat → Affine))

def Affine.sameTerms : List (Nat × Nat) → List (Nat × Nat) → Bool
  | [], [] => true
  | (a, c) :: rest, (b, d) :: rest' => a.beq b && (c.beq d && sameTerms rest rest')
  | _, _ => false

def Affine.same (x y : Affine) : Bool := x.constant.beq y.constant && sameTerms x.terms y.terms

def formsOk (G : Graph) (known : Nat → Known) (depth waves : Nat) (forms : Forms) : Bool :=
  forms.all fun entry => (List.range waves).all fun wave => (List.range 64).all fun lane =>
    force wave fun wave => force lane fun lane =>
      match G.affine (known wave) depth (Fin.ofNat 64 lane) entry.1 with
      | some form => form.same (entry.2 wave lane)
      | none => false

/-- One stored word: lane `lane` of wave `wave` stores node `id` at `delta` bytes after node `offset`. -/
structure Site where
  wave : Nat
  lane : Nat
  offset : Id
  delta : Nat
  id : Id
  deriving DecidableEq, Repr

def Site.same (a b : Site) : Bool :=
  a.wave.beq b.wave && (a.lane.beq b.lane && (a.offset.beq b.offset && (a.delta.beq b.delta && a.id.beq b.id)))

def Graph.isOnes (G : Graph) (id : Id) : Bool :=
  match G.const? id with
  | some value => value.beq 0xffffffff
  | none => false

/-- The operation stores nothing in LDS. -/
def SymOp.sparesLds : SymOp → Bool
  | .store _ _ address _ _ | .nstore _ _ _ address _ _ => match address with
    | .lds _ => false
    | _ => true
  | .rmw .. => false
  | _ => true

/-- Every LDS store of `interval` is a store of words by all lanes, stays below `bytes`, and is the one
that `writer` names for its word. Several lanes may store the same value at one address. `canon` picks the
lane that `writer` names among them. -/
def storesOk (G : Graph) (places : Places) (waves bytes : Nat) (events : List Event)
    (writer : Nat → Site) (canon : Nat → Nat) (interval : Nat) : Bool :=
  events.all fun
    | .access at_ op => bif at_.beq interval then
        match op with
        | .store low high (.lds offset) data _ => G.isOnes low && (G.isOnes high &&
          (List.range waves).all fun wave => (List.range 64).all fun lane =>
            force wave fun wave => force lane fun lane =>
              match places.at_ offset wave lane with
              | some start => force start fun start => data.all fun entry =>
                  force (start + entry.1) fun address => (address % 4).beq 0 && ((address + 4).ble bytes &&
                    (writer (address / 4)).same ⟨wave, canon lane, offset, entry.1, entry.2⟩)
              | none => false)
        | op => op.sparesLds
      else true
    | _ => true

/-- The listed stores, given by their address nodes and words, are among those of `interval`. -/
def listedOk (events : List Event) (stores : List (Id × List (Nat × Id))) (interval : Nat) : Bool :=
  stores.all fun entry => events.any fun
    | .access at_ (.store _ _ (.lds offset) data _) => at_.beq interval && (offset.beq entry.1 &&
        entry.2.all fun word => data.any fun word' => word'.1.beq word.1 && word'.2.beq word.2)
    | _ => false

/-- The site that `writer` names for each of the first `words` words exists and stores it. -/
def writersOk (places : Places) (waves words : Nat) (stores : List (Id × List (Nat × Id)))
    (writer : Nat → Site) : Bool :=
  (List.range words).all fun word => force word fun word =>
    let site := writer word
    force site.wave fun wave => force site.lane fun lane => force site.delta fun delta =>
    wave.blt waves && (lane.blt 64 &&
      ((stores.any fun entry => entry.1.beq site.offset && entry.2.any fun stored =>
          stored.1.beq delta && stored.2.beq site.id) &&
      match places.at_ site.offset wave lane with
      | some start => (start + delta).beq (4 * word)
      | none => false))

/-- Only the intervals of `storing` store in LDS. -/
def ldsEventSpares (storing : List Nat) : Event → Bool
  | .access interval op => storing.contains interval || op.sparesLds
  | _ => true

/-- An LDS access or an alignment check that holds in every lane. Loads are in intervals without stores. -/
def ldsEventOk (G : Graph) (places : Places) (waves bytes : Nat) (storing : List Nat) : Event → Bool
  | .access interval (.vload _ _ _ (.lds offset) deltas) => !storing.contains interval &&
      (List.range waves).all fun wave => (List.range 64).all fun lane =>
        match places.at_ offset wave lane with
        | some start => deltas.all fun delta => ((start + delta) % 4).beq 0 && (start + delta + 4).ble bytes
        | none => false
  | .access interval (.tload _ _ offset delta) | .access interval (.bload _ _ offset delta) => !storing.contains interval &&
      (List.range waves).all fun wave => (List.range 64).all fun lane =>
        match places.at_ offset wave lane with
        | some start => ((start + delta) % 8).beq 0 && (start + delta + 8).ble bytes
        | none => false
  | .access _ (.deliver ..) => true
  | .access interval (.store low high (.lds offset) data _) => storing.contains interval &&
      (G.isOnes low && (G.isOnes high && (List.range waves).all fun wave => (List.range 64).all fun lane =>
        match places.at_ offset wave lane with
        | some start => data.all fun entry =>
            ((start + entry.1) % 4).beq 0 && (start + entry.1 + 4).ble bytes
        | none => false))
  | .check (.aligned _ _ offset delta align) =>
      (List.range waves).all fun wave => (List.range 64).all fun lane =>
        match places.at_ offset wave lane with
        | some start => ((start + delta) % align).beq 0
        | none => false
  | _ => false

/-- The environments give the nodes these numbers. -/
def Places.Hold (places : Places) (G : Graph) {waves : Nat} (envs : Fin waves → Env) : Prop :=
  ∀ (i : Fin waves) (lane : Fin 64) id address, places.at_ id i lane = some address →
    (G.value (envs i) id lane).toNat = address

/-- The lane that `canon` picks holds the same values in the nodes that `interval` stores in LDS. -/
def CanonHolds (G : Graph) (events : List Event) (canon : Nat → Nat) (interval : Nat) {waves : Nat}
    (envs : Fin waves → Env) : Prop :=
  ∀ (i : Fin waves) (lane : Fin 64) low high offset data words,
    Event.access interval (.store low high (.lds offset) data words) ∈ events → ∀ entry ∈ data,
      G.value (envs i) entry.2 (Fin.ofNat 64 (canon lane)) = G.value (envs i) entry.2 lane

/-- What a site stores. -/
def Site.value (site : Site) (G : Graph) {waves : Nat} (envs : Fin waves → Env) : Word :=
  if h : site.wave < waves then G.value (envs ⟨site.wave, h⟩) site.id (Fin.ofNat 64 site.lane) else 0

end AMDGPU.Symbolic
