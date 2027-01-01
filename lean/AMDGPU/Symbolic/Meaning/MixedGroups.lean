import AMDGPU.Symbolic.Meaning.MixedRuns

/-!
`Meaning.MixedRuns` for a grid in which every workgroup follows a run of its own. Lanes of one wave may store
different words to one LDS address. A history gives LDS of every workgroup at the start of every interval.
-/

namespace AMDGPU.Symbolic

variable {Group : Type} {waves : Nat}

section

variable (launch : Launch Group waves) (G : Group → Graph) (events : Group → List Event)

/-- A history of LDS that may come about in every workgroup. -/
abbrev GroupHistory : Type := { lds : Group → Nat → Memory // ∀ g, Lands launch (G g) (events g) g (lds g) }

/-- What the waves store under a history. -/
def groupStoresUnder (lds : Group → Nat → Memory) : Stores Group waves where
  global w := globalStoresIn (operations (historyEnv launch w.1 w.2 (lds w.1)) (G w.1) (events w.1))
  lds g := historyStores launch (G g) (events g) g (lds g)

/-- The plan of an execution with this history. -/
noncomputable def groupHistoryPlan (lds : Group → Nat → Memory) : Plan Group waves where
  globalStart := launch.global
  globalEnd := landed (groupStoresUnder launch G events lds).global launch.global
  ldsAt := lds
  globalOwner := writer (groupStoresUnder launch G events lds).global
  ldsOwner g interval := writer ((groupStoresUnder launch G events lds).lds g interval)

end

/-- What is left to prove of the operations of the runs. -/
structure MixedGroupFacts (launch : Launch Group waves) (access : Access) (G : Group → Graph)
    (events : Group → List Event) : Prop where
  words : ∀ g lds interval, Words (historyStores launch (G g) (events g) g lds interval)
  owner : ∀ g lds interval, OneOwner (historyStores launch (G g) (events g) g lds interval)
  once : ∀ g i lds, StoresOnce (operations (historyEnv launch g i lds) (G g) (events g))
  oneGlobal : ∀ c : GroupHistory launch G events, OneWriter (groupStoresUnder launch G events c.1).global
  safe : ∀ (c : GroupHistory launch G events) g i, ∀ event ∈ events g,
    event.Safe (groupStoresUnder launch G events c.1) access g (historyEnv launch g i (c.1 g)) (G g)
  /-- No LDS operation crosses a barrier. -/
  waited : ∀ g pc interval older ops, Event.unwaited pc interval older ops ∉ events g

/-- Every LDS store may meet lanes with other values. Only one wave stores to a word in an interval. -/
def mixedCells {Group : Type} {waves : Nat} : Cells Group waves := { mixed := fun _ _ _ => True }

end AMDGPU.Symbolic
