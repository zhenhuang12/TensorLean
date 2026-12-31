import AMDGPU.Symbolic.Checked
import AMDGPU.Symbolic.MetaTheory.MixedRuns

/-! What `checkWords` is meant to establish about the captured words of a kernel. -/

namespace AMDGPU.Symbolic.Checked

variable {Group : Type}

/-- The facts about one launch that do not depend on its arguments. -/
structure LdsFacts {waves : Nat} (layout : Layout) (G : Graph) (events : List Event)
    (launch : Launch Group waves) (access : Access) : Prop where
  /-- Every operation on LDS and every remaining check is safe. -/
  safe : ∀ g i, ∀ event ∈ events, isGlobal event = false →
    event.Safe (runStores launch G events) access g (storedEnv launch G events g i) G
  /-- If the lanes that share a word agree on it, a word has one writer. -/
  oneWriter : ∀ g, CanonHolds G events (canon layout.share) 0 (storedEnv launch G events g) →
    ∀ interval, OneWriter ((runStores launch G events).lds g interval)
  /-- After the barrier LDS holds in every word what the site of the word stores. -/
  stored : ∀ g, CanonHolds G events (canon layout.share) 0 (storedEnv launch G events g) →
    ∀ word < layout.bytes / 4, (ldsAt launch.global G events (launch.regs g) (launch.lds g) 1).read
      (4 * word) = (writerOf layout G events word).value G (storedEnv launch G events g)

/-- The same for every way in which the words of a mixed store may land. -/
structure HistoryFacts {waves : Nat} (layout : Layout) (G : Graph) (events : List Event)
    (launch : Launch Group waves) (access : Access) : Prop where
  words : ∀ g lds interval, Words (historyStores launch G events g lds interval)
  owner : ∀ g lds interval, OneOwner (historyStores launch G events g lds interval)
  once : ∀ g i lds, StoresOnce (operations (historyEnv launch g i lds) G events)
  safe : ∀ lds g i, ∀ event ∈ events, isGlobal event = false →
    event.Safe (storesUnder launch G events lds) access g (historyEnv launch g i (lds g)) G
  hold : ∀ g lds, (places G waves events).Hold G fun i => historyEnv launch g i lds
  /-- After the barrier every word of LDS holds what some lane stored to it. -/
  read : ∀ g lds, Lands launch G events g lds → ∀ word < layout.bytes / 4,
    ∃ (i : Fin waves) (lane : Fin 64), ∃ store ∈ ldsStores 0 events, ∃ stored ∈ store.2, ∃ start,
      (places G waves events).at_ store.1 i lane = some start ∧ start + stored.1 = 4 * word ∧
      (lds 1).read (4 * word) = G.value (historyEnv launch g i lds) stored.2 lane

/-- What the check says about the captured words. -/
structure Facts (target : AMDGPU.Target) (mode : Decode.Mode) (layout : Layout) (words : List Nat)
    (entries : List (Option (Instr × Nat))) (last : SymPoint)
    (events : List Event) : Prop where
  decoded : Decode.codeInMode target mode words = .ok entries
  ran : run (Code.ofEntries entries) [] (words.length + 1) [] (start layout.entry) = .ok (last, events)
  finished : last.finished = true
  barriers : last.interval = 1
  wf : last.regs.graph.Wf
  timely : ∃ bounds, timely last.regs.graph bounds events = true
  lds : ∀ {Group : Type} (launch : Launch Group layout.waves) (access : Access),
    access.ldsBytes = layout.bytes →
    (∀ g i, ∀ lane : Fin 64, ((launch.regs g i).vgpr 0)[lane] = BitVec.ofNat 32 (64 * i.val + lane)) →
    LdsFacts layout last.regs.graph events launch access
  histories : ∀ {Group : Type} (launch : Launch Group layout.waves) (access : Access),
    access.ldsBytes = layout.bytes →
    (∀ g i, ∀ lane : Fin 64, ((launch.regs g i).vgpr 0)[lane] = BitVec.ofNat 32 (64 * i.val + lane)) →
    HistoryFacts layout last.regs.graph events launch access

end AMDGPU.Symbolic.Checked
