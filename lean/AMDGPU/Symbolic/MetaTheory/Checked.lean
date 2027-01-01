import AMDGPU.Symbolic.Meaning.Checked
import AMDGPU.Symbolic.MetaTheory.MixedRuns
import AMDGPU.Symbolic.MetaTheory.StoredWords

/-! What a successful `checkWords` proves about the program and about every launch with full waves. -/

namespace AMDGPU.Symbolic.Checked

variable {Group : Type}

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

theorem trace_some {target : AMDGPU.Target} {mode : Decode.Mode} {words : List Nat} {entry : Nat}
    {result : SymPoint × List Event} (ran : trace target mode words entry = some result) :
    ∃ entries, Decode.codeInMode target mode words = .ok entries ∧
      run (Code.ofEntries entries) [] (words.length + 1) [] (start entry) = .ok result := by
  unfold trace at ran
  split at ran
  · cases ran
  · rename_i entries decoded
    split at ran
    · cases ran
    · rename_i found; cases ran; exact ⟨entries, decoded, found⟩

theorem known_holds {waves : Nat} (launch : Launch Group waves) (lds : Nat → Memory)
    (items : ∀ g i, ∀ lane : Fin 64,
      ((launch.regs g i).vgpr 0)[lane] = BitVec.ofNat 32 (64 * i.val + lane)) (g : Group)
    (i : Fin waves) : (known i).Holds (fun _ => 0) (waveEnv launch.global (launch.regs g i) lds) where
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

/-- An event that is no operation on the LDS of an interval with stores stores nothing there. -/
theorem spared_entries {events : List Event} (spares : events.all (ldsEventSpares [0]) = true)
    {G : Graph} {env : Env} {interval : Nat} {op : SymOp} (listed : .access interval op ∈ events)
    (later : interval ≠ 0) : entriesOf (op.denote env G) .lds = [] := by
  have := List.all_eq_true.mp spares _ listed
  have free : [0].contains interval = false := by simpa using later
  simp only [ldsEventSpares, free, Bool.false_or] at this
  exact sparesLds_entries this

theorem mem_ldsStores {interval : Nat} {low high offset : Id} {data : List (Nat × Id)} {words : Nat} :
    ∀ {events : List Event}, .access interval (.store low high (.lds offset) data words) ∈ events →
      (offset, data) ∈ ldsStores interval events
  | [], member => by cases member
  | event :: rest, member => by
    rcases List.mem_cons.mp member with rfl | member
    · simp [ldsStores]
    · have there := mem_ldsStores member
      cases event with
      | access at_ op =>
        cases op with
        | store _ _ address _ _ =>
          cases address with
          | lds =>
            simp only [ldsStores]
            cases at_.beq interval
            · exact there
            · exact List.mem_cons_of_mem _ there
          | _ => exact there
        | _ => exact there
      | _ => exact there

/-- A wave stores to each byte once. -/
theorem once_sound {G : Graph} {waves bytes : Nat} {bounds : List Nat} {places : Places}
    {writer : Nat → Site} {canon : Nat → Nat} {envs : Fin waves → Env} (start : ∀ i, (envs i).start = 0)
    (hold : places.Hold G envs) {all : List Event} (time : Symbolic.timely G bounds all = true)
    (spares : all.all (ldsEventSpares [0]) = true)
    (ok : storesOk G places waves bytes all writer canon 0 = true) (i : Fin waves) :
    ∀ {events : List Event}, events ⊆ all → onceOk (ldsStores 0 events) = true →
      StoresOnce (operations (envs i) G events)
  | [], _, _ => .nil
  | event :: rest, sub, once => by
    have here := sub List.mem_cons_self
    have tail : onceOk (ldsStores 0 rest) = true := by
      cases event with
      | access at_ op =>
        cases op with
        | store _ _ address _ _ =>
          cases address with
          | lds =>
            simp only [ldsStores] at once
            cases now : at_.beq 0 <;> rw [now] at once
            · exact once
            · exact (Bool.and_eq_true_iff.mp once).2
          | _ => exact once
        | _ => exact once
      | _ => exact once
    have others := once_sound start hold time spares ok i (fun _ m => sub (List.mem_cons_of_mem _ m)) tail
    rw [operations_cons]
    refine List.pairwise_append.mpr ⟨?_, others, ?_⟩
    · cases event <;> simp [operations]
    · intro a first b second same byte storesB storesA
      have plain := timely_plain time _ here
      cases event with
      | update | readback => exact plain.elim
      | check | decided | unwaited => cases first
      | access interval op =>
        obtain rfl := List.mem_singleton.mp first
        obtain ⟨other, listed, eq⟩ := List.mem_filterMap.mp second
        have there := sub (List.mem_cons_of_mem _ listed)
        have plain' := timely_plain time _ there
        cases other with
        | update | readback => exact plain'.elim
        | check | decided | unwaited => cases eq
        | access interval' op' =>
          obtain rfl := Option.some.inj eq
          dsimp only at same storesA storesB
          obtain rfl : interval = interval' := by omega
          obtain ⟨entryA, memberA, coversA⟩ := storesAt_denote.mp storesA
          obtain ⟨entryB, memberB, coversB⟩ := storesAt_denote.mp storesB
          by_cases zero : interval = 0
          swap
          · rw [spared_entries spares here zero] at memberA
            cases memberA
          subst zero
          obtain ⟨_, _, offset, data, _, rfl, word, lane, stored, inData, rfl, site, -⟩ :=
            op_lane hold ok here memberA
          obtain ⟨_, _, offset', data', _, rfl, word', lane', stored', inData', rfl, site', -⟩ :=
            op_lane hold ok there memberB
          obtain rfl : word = word' := by
            obtain ⟨h1, h2⟩ := coversA
            obtain ⟨h3, h4⟩ := coversB
            dsimp only at h1 h2 h3 h4
            omega
          have eq := site.symm.trans site'
          simp only [Site.mk.injEq] at eq
          obtain ⟨-, -, rfl, delta, -⟩ := eq
          simp only [ldsStores, Nat.beq_refl, Bool.cond_true, onceOk, Bool.and_eq_true] at once
          have apart := List.all_eq_true.mp once.1 _ (mem_ldsStores listed)
          simp only [Nat.beq_refl, Bool.not_true, Bool.false_or, List.all_eq_true] at apart
          have := apart stored inData stored' inData'
          rw [delta, Nat.beq_refl] at this
          cases this

theorem checkWords_sound {target : AMDGPU.Target} {mode : Decode.Mode} {layout : Layout} {words : List Nat}
    (ok : checkWords target mode layout words = true) :
    ∃ entries last events, Facts target mode layout words entries last events := by
  unfold checkWords at ok
  split at ok
  · cases ok
  rename_i last events traced
  obtain ⟨entries, decoded, ran⟩ := trace_some traced
  unfold checkTrace at ok
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨finished, one⟩, ordered⟩, time⟩, numbers⟩, sites⟩, once⟩, listed⟩, written⟩, spares⟩, rest⟩ := ok
  have wf := wf_of_ordered ordered
  refine ⟨entries, last, events, decoded, ran, finished, Nat.eq_of_beq_eq_true one, wf, ⟨_, time⟩,
    fun launch access size items => ?_, fun {Group} launch access size items => ?_⟩
  rotate_left
  · have hold (g) (lds : Nat → Memory) := Places.hold wf numbers (known_holds launch lds items g)
    have site {g : Group} {lds : Nat → Memory} {interval : Nat} {i : Fin layout.waves} {entry : Stored}
        (member : entry ∈ historyStores launch last.regs.graph events g lds interval i) :
        interval = 0 ∧ ∃ word, ∃ lane : Fin 64, (writerOf layout last.regs.graph events word).wave = i ∧
          ∃ store ∈ ldsStores 0 events, ∃ stored ∈ store.2, ∃ start,
            (places last.regs.graph layout.waves events).at_ store.1 i lane = some start ∧
            start + stored.1 = 4 * word ∧
            entry = ⟨4 * word, 4, last.regs.graph.value (historyEnv launch g i lds) stored.2 lane⟩ := by
      obtain ⟨op, event, inOp⟩ := (mem_ldsStoresIn rfl time).mp member
      by_cases first : interval = 0
      swap
      · rw [spared_entries spares event first] at inOp; cases inOp
      subst first
      obtain ⟨_, _, offset, data, _, rfl, word, lane, stored, inData, rfl, site, -, start, place, sum⟩ :=
        op_lane (hold g lds) sites event inOp
      have site : writerOf layout last.regs.graph events word = _ := site
      exact ⟨rfl, word, lane, by rw [site], (offset, data), mem_ldsStores event, stored, inData, start, place,
        sum, rfl⟩
    exact {
      words := fun g lds interval i entry member => by
        obtain ⟨-, word, lane, -, _, _, _, _, _, _, _, rfl⟩ := site member
        exact ⟨rfl, Nat.mul_mod_right 4 word⟩
      owner := fun g lds interval i j a memberA b memberB byte coversA coversB => by
        obtain ⟨-, word, _, waveA, _, _, _, _, _, _, _, rfl⟩ := site memberA
        obtain ⟨-, word', _, waveB, _, _, _, _, _, _, _, rfl⟩ := site memberB
        obtain rfl : word = word' := by
          obtain ⟨h1, h2⟩ := coversA
          obtain ⟨h3, h4⟩ := coversB
          dsimp only at h1 h2 h3 h4
          omega
        exact Fin.ext (waveA.symm.trans waveB)
      once := fun g i lds => once_sound (fun _ => rfl) (hold g lds) time spares sites i
        (List.Subset.refl _) once
      safe := fun lds g i event member below => by
        have here := List.all_eq_true.mp rest event member
        rw [below, Bool.false_or] at here
        refine lds_event_safe_of (envs := fun i => historyEnv launch g i (lds g)) size (fun interval free _ _ j entry stored => ?_) (hold g (lds g)) i here
        obtain ⟨rfl, -⟩ := site stored
        cases free
      hold := hold
      read := fun g lds lands word small => by
        obtain ⟨i, member⟩ := site_stores wf time (fun _ => rfl) (hold g lds) sites listed written small
        obtain ⟨j, entry, inside, same, bytes⟩ := (lands.settles 0).taken i _ member
        obtain ⟨-, word', lane, -, store, inStores, stored, inStore, start, place, sum, rfl⟩ := site inside
        obtain rfl : word' = word := by dsimp only at same; omega
        exact ⟨j, lane, store, inStores, stored, inStore, start, place, sum, Contracts.read_of_bytes bytes⟩ }
  have hold (g) := Places.hold wf numbers (known_holds launch
    (ldsAt launch.global last.regs.graph events (launch.regs g) (launch.lds g)) items g)
  refine ⟨fun g i event member below => ?_, fun g canonical interval => ?_,
    fun g canonical word small => ?_⟩
  · refine lds_event_safe launch time spares size g i (hold g) ?_
    have := List.all_eq_true.mp rest event member
    rwa [below, Bool.false_or] at this
  · by_cases first : interval = 0
    · subst first
      exact stores_oneWriter time (fun _ => rfl) (hold g) sites canonical
    · exact spared_oneWriter launch time spares g first
  · rw [ldsAt_succ wf time]
    exact stored_word wf time (fun _ => rfl) (hold g) sites canonical listed written _ small

end AMDGPU.Symbolic.Checked
