import AMDGPU.Symbolic.MetaTheory.LdsTables
import AMDGPU.Symbolic.MetaTheory.MixedGroups

/-!
What `LdsTables.check` proves whatever word remains where lanes of one wave store to the same LDS address. No fact
about the calculated values is used.
-/

namespace AMDGPU.Symbolic.LdsTables

variable {Group : Type} {tables : LdsTables} {G : Graph} {events : List Event} {bounds : List Nat}

/-- Two different stores of a wave in one interval have no byte in common. -/
theorem once_sound {envs : Fin tables.waves → Env} (start : ∀ i, (envs i).start = 0)
    (hold : tables.places.Hold G envs) {all : List Event} (time : timely G bounds all = true)
    (spares : all.all (ldsEventSpares tables.storing) = true)
    (sites : ∀ interval ∈ tables.storing, storesOk G tables.places tables.waves tables.bytes all
      (tables.writer interval) (tables.canon interval) interval = true) (i : Fin tables.waves) :
    ∀ {events : List Event}, events ⊆ all →
      (∀ interval ∈ tables.storing, onceOk.distinct (stores interval events) = true) →
      StoresOnce (operations (envs i) G events)
  | [], _, _ => .nil
  | event :: rest, sub, once => by
    have here := sub List.mem_cons_self
    have tail (interval) (listed : interval ∈ tables.storing) :
        onceOk.distinct (stores interval rest) = true := by
      have once := once interval listed
      unfold stores at once
      split at once
      · contradiction
      · rename_i equal
        cases equal
        cases now : Nat.beq _ interval <;> rw [now] at once
        · exact once
        · exact (Bool.and_eq_true_iff.mp once).2
      · rename_i equal
        cases equal
        exact once
    have others := once_sound start hold time spares sites i (fun _ m => sub (List.mem_cons_of_mem _ m)) tail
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
          by_cases storing : interval ∈ tables.storing
          swap
          · have := List.all_eq_true.mp spares _ here
            have free : tables.storing.contains interval = false := by simpa using storing
            simp only [ldsEventSpares, free, Bool.false_or] at this
            rw [sparesLds_entries this] at memberA
            cases memberA
          obtain ⟨_, _, offset, data, rfl, word, lane, stored, inData, rfl, site, -⟩ :=
            op_lane hold (sites interval storing) here memberA
          obtain ⟨_, _, offset', data', rfl, word', lane', stored', inData', rfl, site', -⟩ :=
            op_lane hold (sites interval storing) there memberB
          obtain rfl : word = word' := by
            obtain ⟨h1, h2⟩ := coversA
            obtain ⟨h3, h4⟩ := coversB
            dsimp only at h1 h2 h3 h4
            omega
          have eq := site.symm.trans site'
          simp only [Site.mk.injEq] at eq
          obtain ⟨-, -, rfl, delta, -⟩ := eq
          have once := once interval storing
          simp only [stores, Nat.beq_refl, Bool.cond_true, onceOk.distinct, Bool.and_eq_true] at once
          have apart := List.all_eq_true.mp once.1 _ (mem_stores listed)
          simp only [Nat.beq_refl, Bool.not_true, Bool.false_or, List.all_eq_true] at apart
          have := apart stored inData stored' inData'
          rw [delta, Nat.beq_refl] at this
          cases this

/-- The facts about LDS of one workgroup under every history. -/
structure Histories (tables : LdsTables) (G : Graph) (events : List Event) (launch : Launch Group tables.waves)
    (access : Access) (g : Group) : Prop where
  words : ∀ lds interval, Words (historyStores launch G events g lds interval)
  owner : ∀ lds interval, OneOwner (historyStores launch G events g lds interval)
  once : ∀ i lds, StoresOnce (operations (historyEnv launch g i lds) G events)
  safe : ∀ lds (stores : Stores Group tables.waves), stores.lds g = historyStores launch G events g lds →
    ∀ i, ∀ event ∈ events, covers event = true → event.Safe stores access g (historyEnv launch g i lds) G

theorem check_histories (wf : G.Wf) (time : timely G bounds events = true) (ok : tables.check G events = true)
    (once : tables.onceOk events = true) (launch : Launch Group tables.waves) {access : Access}
    (size : access.ldsBytes = tables.bytes) {g : Group} {atoms : Nat → Word}
    (known : ∀ lds, ∀ i : Fin tables.waves, (tables.known i).Holds atoms (historyEnv launch g i lds)) :
    Histories tables G events launch access g := by
  unfold check at ok
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨⟨numbers, spares⟩, rest⟩, intervals⟩ := ok
  have hold (lds) : tables.places.Hold G fun i => historyEnv launch g i lds := Places.hold wf numbers (known lds)
  have sites (interval) (listed : interval ∈ tables.storing) := by
    have each := List.all_eq_true.mp intervals interval listed
    unfold checkInterval writersListed at each
    simp only [Bool.and_eq_true] at each
    exact each.1.1.1
  have spared {interval : Nat} (free : interval ∉ tables.storing) {lds : Nat → Memory} {i : Fin tables.waves}
      {entry : Stored} (member : entry ∈ historyStores launch G events g lds interval i) : False := by
    obtain ⟨op, there, stored⟩ := (mem_ldsStoresIn rfl time).mp member
    have := List.all_eq_true.mp spares _ there
    have free : tables.storing.contains interval = false := by simpa using free
    simp only [ldsEventSpares, free, Bool.false_or] at this
    rw [sparesLds_entries this] at stored
    cases stored
  have site {interval : Nat} {lds : Nat → Memory} {i : Fin tables.waves} {entry : Stored}
      (member : entry ∈ historyStores launch G events g lds interval i) :
      ∃ word value, entry = ⟨4 * word, 4, value⟩ ∧ (tables.writer interval word).wave = i := by
    by_cases listed : interval ∈ tables.storing
    swap
    · exact (spared listed member).elim
    obtain ⟨op, event, inOp⟩ := (mem_ldsStoresIn rfl time).mp member
    obtain ⟨_, _, _, _, rfl, word, _, _, _, rfl, site, -⟩ := op_lane (hold lds) (sites interval listed) event inOp
    exact ⟨word, _, rfl, by rw [site]⟩
  refine ⟨fun lds interval i entry member => ?_, fun lds interval i j a memberA b memberB byte coversA coversB => ?_,
    fun i lds => once_sound (envs := fun i => historyEnv launch g i lds) (fun _ => rfl) (hold lds) time spares sites i
      (List.Subset.refl _) fun interval listed => List.all_eq_true.mp once interval listed,
    fun lds stores same i event member covered => ?_⟩
  · obtain ⟨word, _, rfl, -⟩ := site member
    exact ⟨rfl, Nat.mul_mod_right 4 word⟩
  · obtain ⟨word, _, rfl, waveA⟩ := site memberA
    obtain ⟨word', _, rfl, waveB⟩ := site memberB
    obtain rfl : word = word' := by
      obtain ⟨h1, h2⟩ := coversA
      obtain ⟨h3, h4⟩ := coversB
      dsimp only at h1 h2 h3 h4
      omega
    exact Fin.ext (waveA.symm.trans waveB)
  · have here := List.all_eq_true.mp rest event member
    rw [covered, Bool.not_true, Bool.false_or] at here
    refine lds_event_safe_of (envs := fun i => historyEnv launch g i lds) size
      (fun interval free _ _ j entry stored => ?_) (hold lds) i here
    rw [same] at stored
    exact (spared (by simpa using free) stored).elim

end AMDGPU.Symbolic.LdsTables
