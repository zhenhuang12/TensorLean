import AMDGPU.Symbolic.Rounds
import AMDGPU.Symbolic.Meaning.Checked

/-! What `roundsOk` is meant to establish. -/

namespace AMDGPU.Symbolic

/-- What the waves of a launch do with LDS, for every way in which the words of a store may land. It is the
part of `MixedFacts` that a check of the run decides. The values that waves store to one word are left. -/
structure LdsHistories {Group : Type} {waves : Nat} (joint : Nat → Nat → Prop) (places : Places) (G : Graph)
    (events : List Event) (launch : Launch Group waves) (access : Access) : Prop where
  words : ∀ g lds interval, Words (historyStores launch G events g lds interval)
  owner : ∀ g lds interval, (∀ address, ¬joint interval address) →
    OneOwner (historyStores launch G events g lds interval)
  listed : ∀ g lds interval address, joint interval address →
    ∀ i, ∀ entry ∈ historyStores launch G events g lds interval i, joint interval entry.address
  covered : ∀ g lds interval address, joint interval address →
    ∃ i, ∃ entry ∈ historyStores launch G events g lds interval i, entry.address = address
  once : ∀ g i lds, StoresOnce (operations (historyEnv launch g i lds) G events)
  safe : ∀ lds g i, ∀ event ∈ events, Checked.isGlobal event = false →
    event.Safe (storesUnder launch G events lds) access g (historyEnv launch g i (lds g)) G
  hold : ∀ g lds, places.Hold G fun i => historyEnv launch g i lds

/-- After a round each of its words holds what some lane stored to it. -/
def Round.Read {Group : Type} {waves : Nat} (round : Round) (places : Places) (G : Graph) (events : List Event)
    (launch : Launch Group waves) : Prop :=
  ∀ g lds, Lands launch G events g lds → ∀ word < round.words,
    ∃ (i : Fin waves) (lane : Fin 64), ∃ store ∈ Checked.ldsStores round.interval events, ∃ stored ∈ store.2,
      ∃ start, places.at_ store.1 i lane = some start ∧ start + stored.1 = 4 * word ∧
        (lds (round.interval + 1)).read (4 * word) = G.value (historyEnv launch g i lds) stored.2 lane

/-- Every store of a round is a word of a lane. -/
def Round.Lanes {Group : Type} {waves : Nat} (round : Round) (places : Places) (G : Graph) (events : List Event)
    (launch : Launch Group waves) : Prop :=
  ∀ g lds (i : Fin waves), ∀ entry ∈ historyStores launch G events g lds round.interval i,
    ∃ word < round.words, ∃ lane : Fin 64, ∃ store ∈ Checked.ldsStores round.interval events, ∃ stored ∈ store.2,
      ∃ start, places.at_ store.1 i lane = some start ∧ start + stored.1 = 4 * word ∧
        entry = ⟨4 * word, 4, G.value (historyEnv launch g i lds) stored.2 lane⟩

end AMDGPU.Symbolic
