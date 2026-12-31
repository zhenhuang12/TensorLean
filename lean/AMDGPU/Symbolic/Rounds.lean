import AMDGPU.Symbolic.Checked

/-!
LDS that is rewritten between barriers. A round is an interval that stores the first `words` words of LDS.
Its table names the wave and the instruction that store each word. In a round that is not `owned` several
waves may store to one word, by the same instruction. `roundsOk` compares the tables with a run, and
`MetaTheory.Rounds` proves what a successful check means. No table is trusted.
-/

namespace AMDGPU.Symbolic

structure Round where
  interval : Nat
  /-- How many words from address 0 on the interval stores. -/
  words : Nat
  /-- A store of each word. -/
  writers : List Site
  /-- Each word has one wave that stores it. -/
  owned : Bool := true
  deriving DecidableEq, Repr

namespace Round

def writer (round : Round) (word : Nat) : Site := round.writers.getD word ⟨0, 0, 0, 0, 0⟩

/-- Every LDS store of the interval is a store of words by all lanes, stays below `words`, and is made by
the instruction that the table names for its word, in an owned round also by the wave. -/
def laidOk (round : Round) (G : Graph) (places : Places) (waves : Nat) (events : List Event) : Bool :=
  events.all fun
    | .access at_ op => bif at_.beq round.interval then
        match op with
        | .store low high (.lds offset) data => G.isOnes low && (G.isOnes high &&
          (List.range waves).all fun wave => (List.range 64).all fun lane =>
            force wave fun wave => force lane fun lane =>
              match places.at_ offset wave lane with
              | some start => force start fun start => data.all fun entry =>
                  force (start + entry.1) fun address => (address % 4).beq 0 &&
                    ((address / 4).blt round.words && match round.writer (address / 4) with
                      | ⟨wave', _, offset', delta, _⟩ => (!round.owned || wave'.beq wave) &&
                          (offset'.beq offset && delta.beq entry.1))
              | none => false)
        | op => op.sparesLds
      else true
    | _ => true

def ok (round : Round) (G : Graph) (places : Places) (waves : Nat) (events : List Event) : Bool :=
  round.laidOk G places waves events &&
    (Checked.onceOk (Checked.ldsStores round.interval events) &&
    (listedOk events (Checked.ldsStores round.interval events) round.interval &&
      writersOk places waves round.words (Checked.ldsStores round.interval events) round.writer))

/-- The words that several waves may store. -/
def Joint (rounds : List Round) (interval address : Nat) : Prop :=
  ∃ round ∈ rounds, round.owned = false ∧ round.interval = interval ∧ ∃ word < round.words, address = 4 * word

end Round

/-- The whole check. The other intervals only load from LDS. -/
def roundsOk (rounds : List Round) (G : Graph) (places : Places) (waves bytes : Nat) (events : List Event) : Bool :=
  let storing := rounds.map (·.interval)
  rounds.all (·.ok G places waves events) && (events.all (ldsEventSpares storing) &&
    events.all fun event => Checked.isGlobal event || ldsEventOk G places waves bytes storing event)

end AMDGPU.Symbolic
