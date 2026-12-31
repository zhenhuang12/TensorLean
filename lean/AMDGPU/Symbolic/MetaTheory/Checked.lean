import AMDGPU.Symbolic.Checked
import AMDGPU.Symbolic.MetaTheory.StoredWords

/-! What a successful `checkWords` proves about the program and about every launch with full waves. -/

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

/-- What the check says about the captured words. -/
structure Facts (target : AMDGPU.Target) (layout : Layout) (words : List Nat)
    (entries : List (Option (Instr × Nat))) (last : SymPoint)
    (events : List Event) : Prop where
  decoded : Decode.code target words = .ok entries
  ran : run (Code.ofEntries entries) [] (words.length + 1) [] (start layout.entry) = .ok (last, events)
  finished : last.finished = true
  barriers : last.interval = 1
  wf : last.regs.graph.Wf
  timely : ∃ bounds, timely last.regs.graph bounds events = true
  lds : ∀ {Group : Type} (launch : Launch Group layout.waves) (access : Access),
    access.ldsBytes = layout.bytes →
    (∀ g i, ∀ lane : Fin 64, ((launch.regs g i).vgpr 0)[lane] = BitVec.ofNat 32 (64 * i.val + lane)) →
    LdsFacts layout last.regs.graph events launch access

theorem wf_of_ordered {G : Graph} (ok : ordered G = true) : G.Wf := by
  intro id node found arg member
  have small : id < G.size := by
    unfold Graph.get at found
    rw [force_eq] at found
    cases below : id.blt G.size
    · rw [below] at found; cases found
    · exact blt_iff.mp below
  have := List.all_eq_true.mp ok id (List.mem_range.mpr small)
  rw [found] at this
  exact blt_iff.mp (List.all_eq_true.mp this arg member)

theorem trace_some {target : AMDGPU.Target} {words : List Nat} {entry : Nat}
    {result : SymPoint × List Event} (ran : trace target words entry = some result) :
    ∃ entries, Decode.code target words = .ok entries ∧
      run (Code.ofEntries entries) [] (words.length + 1) [] (start entry) = .ok result := by
  unfold trace at ran
  split at ran
  · cases ran
  · rename_i entries decoded
    split at ran
    · cases ran
    · rename_i found; cases ran; exact ⟨entries, decoded, found⟩

theorem known_holds {G : Graph} {events : List Event} {waves : Nat} (launch : Launch Group waves)
    (items : ∀ g i, ∀ lane : Fin 64,
      ((launch.regs g i).vgpr 0)[lane] = BitVec.ofNat 32 (64 * i.val + lane)) (g : Group)
    (i : Fin waves) : (known i).Holds (fun _ => 0) (storedEnv launch G events g i) where
  sgpr _ _ found := by cases found
  item := items g i
  argument _ _ found := by cases found
  product _ _ _ found := by cases found

/-- An interval other than the first one stores nothing in LDS. -/
theorem spared_oneWriter {G : Graph} {events : List Event} {bounds : List Nat} {waves : Nat}
    (launch : Launch Group waves) (time : Symbolic.timely G bounds events = true)
    (spares : events.all (ldsEventSpares [0]) = true) (g : Group) {interval : Nat}
    (later : interval ≠ 0) : OneWriter ((runStores launch G events).lds g interval) := by
  intro i _ entry member
  obtain ⟨op, listed, stored⟩ := (mem_ldsStoresIn rfl time).mp member
  have := List.all_eq_true.mp spares _ listed
  have free : [0].contains interval = false := by simpa using later
  simp only [ldsEventSpares, free, Bool.false_or] at this
  rw [sparesLds_entries this] at stored
  cases stored

theorem checkWords_sound {target : AMDGPU.Target} {layout : Layout} {words : List Nat}
    (ok : checkWords target layout words = true) :
    ∃ entries last events, Facts target layout words entries last events := by
  unfold checkWords at ok
  split at ok
  · cases ok
  rename_i last events traced
  obtain ⟨entries, decoded, ran⟩ := trace_some traced
  unfold checkTrace at ok
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨finished, one⟩, ordered⟩, time⟩, numbers⟩, sites⟩, listed⟩, written⟩, spares⟩, rest⟩ := ok
  have wf := wf_of_ordered ordered
  refine ⟨entries, last, events, decoded, ran, finished, Nat.eq_of_beq_eq_true one, wf, ⟨_, time⟩,
    fun launch access size items => ?_⟩
  have hold (g) := Places.hold wf numbers (known_holds (G := last.regs.graph) (events := events)
    launch items g)
  refine ⟨fun g i event member below => ?_, fun g canonical interval => ?_,
    fun g canonical word small => ?_⟩
  · refine lds_event_safe launch wf time spares size g i (hold g) ?_
    have := List.all_eq_true.mp rest event member
    rwa [below, Bool.false_or] at this
  · by_cases first : interval = 0
    · subst first
      exact stores_oneWriter wf time (fun _ => rfl) (hold g) sites canonical
    · exact spared_oneWriter launch time spares g first
  · rw [ldsAt_succ wf time]
    exact stored_word wf time (fun _ => rfl) (hold g) sites canonical listed written _ small

end AMDGPU.Symbolic.Checked
