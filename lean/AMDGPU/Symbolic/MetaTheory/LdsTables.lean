import AMDGPU.Symbolic.LdsTables
import AMDGPU.Symbolic.MetaTheory.LaneSymmetry
import AMDGPU.Symbolic.MetaTheory.StoredWords
import AMDGPU.Symbolic.MetaTheory.SwappedHalves

/-! What `LdsTables.check` proves for every launch. -/

namespace AMDGPU.Symbolic.LdsTables

variable {Group : Type} {tables : LdsTables} {G : Graph} {events : List Event} {bounds : List Nat}

theorem mem_stores {interval : Nat} {low high offset : Id} {data : List (Nat × Id)} {words : Nat}
    (member : Event.access interval (.store low high (.lds offset) data words) ∈ events) :
    (offset, data) ∈ stores interval events := by
  induction events with
  | nil => cases member
  | cons event rest ih =>
    rcases List.mem_cons.mp member with rfl | later
    · simp [stores]
    · have there := ih later
      unfold stores
      split
      · contradiction
      · rename_i equal
        cases equal
        cases Nat.beq _ interval
        · exact there
        · exact List.mem_cons_of_mem _ there
      · rename_i equal
        cases equal
        exact there

theorem canon_sound (wf : G.Wf) {interval : Nat} (ok : tables.canonOk G interval events = true) {waves : Nat}
    (envs : Fin waves → Env) : CanonHolds G events (tables.canon interval) interval envs := by
  intro i lane low high offset data words listed entry member
  have here := List.all_eq_true.mp ok lane.val (List.mem_range.mpr lane.isLt)
  simp only [force_eq, Bool.or_eq_true, Bool.and_eq_true] at here
  rcases here with same | ⟨-, agreed⟩
  · rw [Nat.eq_of_beq_eq_true same, show Fin.ofNat 64 lane.val = lane from Fin.ext (Nat.mod_eq_of_lt lane.isLt)]
  · have agree := List.all_eq_true.mp (List.all_eq_true.mp agreed _ (mem_stores listed)) entry member
    have equal := Graph.agree_sound wf (envs i) _ _ _ _ _ agree
    rwa [show Fin.ofNat 64 lane.val = lane from Fin.ext (Nat.mod_eq_of_lt lane.isLt)] at equal

theorem swapped_sound (wf : G.Wf) {interval : Nat} (ok : tables.swappedOk G interval events = true)
    {envs : Fin tables.waves → Env} {atoms : Nat → Word}
    (known : ∀ i : Fin tables.waves, (tables.known i).Holds atoms (envs i))
    (numbers : ∀ i, G.Numbers tables.numbers (envs i)) : CanonHolds G events (tables.canon interval) interval envs := by
  intro i lane low high offset data words listed entry member
  have wave := List.all_eq_true.mp ok i.val (List.mem_range.mpr i.isLt)
  have here := List.all_eq_true.mp wave lane.val (List.mem_range.mpr lane.isLt)
  simp only [force_eq, Bool.or_eq_true] at here
  have self : Fin.ofNat 64 lane.val = lane := Fin.ext (Nat.mod_eq_of_lt lane.isLt)
  rcases here with same | agreed
  · rw [Nat.eq_of_beq_eq_true same, self]
  · rw [Bool.and_eq_true] at agreed
    have links := Graph.agreeLinks_sound wf (known i) (numbers i) (by simp) agreed.1
    have agree := List.all_eq_true.mp (List.all_eq_true.mp agreed.2 _ (mem_stores listed)) entry member
    have equal := Graph.agreeNumbers_sound wf (known i) (numbers i) (isLink_sound links) _ _ _ _ _ agree
    rwa [self] at equal

/-- The covered operations read no global memory. -/
theorem covers_reads {env : Env} {interval : Nat} {op : SymOp} (covered : covers (.access interval op) = true) :
    ∀ entry ∈ (op.denote env G).reads, entry.1 = .lds := by
  intro entry member
  cases op with
  | sload => cases covered
  | vload _ _ _ address =>
    cases address with
    | lds =>
      simp only [SymOp.denote, Pending.reads, List.mem_flatMap, List.mem_filterMap] at member
      obtain ⟨_, _, _, _, found⟩ := member
      split at found
      · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp found
        rfl
      · cases found
    | _ => cases covered
  | nload _ _ _ _ address =>
    cases address with
    | lds =>
      simp only [SymOp.denote, Pending.reads, List.mem_filterMap] at member
      obtain ⟨_, _, found⟩ := member
      split at found
      · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp found
        rfl
      · cases found
    | _ => cases covered
  | tload | bload =>
    simp only [SymOp.denote, Pending.reads, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at member
    obtain ⟨_, _, rfl | rfl⟩ := member <;> rfl
  | rmw _ _ _ address => cases member
  | store => cases member
  | nstore => cases member
  | deliver => cases member

/-- Safety of a covered event only depends on what its workgroup stores in LDS. -/
theorem covers_safe {waves : Nat} {stores stores' : Stores Group waves} {access : Access} {g : Group} {env : Env}
    {event : Event} (same : stores.lds g = stores'.lds g) (covered : covers event = true)
    (safe : event.Safe stores access g env G) : event.Safe stores' access g env G := by
  cases event with
  | access interval op =>
    refine ⟨safe.1, fun entry member => ?_⟩
    have free := safe.2 entry member
    rw [covers_reads covered entry member] at free ⊢
    intro i
    rw [← same]
    exact free i
  | check => exact safe
  | _ => cases covered

/-- The facts about one workgroup of a launch. -/
structure Facts (tables : LdsTables) (G : Graph) (events : List Event) (launch : Launch Group tables.waves)
    (access : Access) (g : Group) : Prop where
  /-- Every operation on LDS and every check of an address is safe. -/
  safe : ∀ i, ∀ event ∈ events, covers event = true →
    event.Safe (runStores launch G events) access g (storedEnv launch G events g i) G
  /-- In every interval a word has one writer. -/
  oneWriter : ∀ interval, OneWriter ((runStores launch G events).lds g interval)
  /-- What LDS holds at the end of an interval that stores in it. -/
  stored : ∀ interval ∈ tables.storing, ∀ word < tables.words interval,
    (ldsAt launch.global G events (launch.regs g) (launch.lds g) (interval + 1)).read (4 * word) =
      (tables.writer interval word).value G (storedEnv launch G events g)
  places : tables.places.Hold G (storedEnv launch G events g)

/-- The facts that hold whatever the calculated values are. The intervals of `swapped` are left out of `stored`.
Bounds of the values that a later interval calculates can be derived from these. -/
structure Before (tables : LdsTables) (G : Graph) (events : List Event) (launch : Launch Group tables.waves)
    (access : Access) (g : Group) : Prop where
  safe : ∀ i, ∀ event ∈ events, covers event = true →
    event.Safe (runStores launch G events) access g (storedEnv launch G events g i) G
  oneWriter : ∀ interval, tables.swapped.contains interval = false →
    OneWriter ((runStores launch G events).lds g interval)
  stored : ∀ interval ∈ tables.storing, tables.swapped.contains interval = false → ∀ word < tables.words interval,
    (ldsAt launch.global G events (launch.regs g) (launch.lds g) (interval + 1)).read (4 * word) =
      (tables.writer interval word).value G (storedEnv launch G events g)
  places : tables.places.Hold G (storedEnv launch G events g)

theorem check_sound_before (wf : G.Wf) (time : timely G bounds events = true) (ok : tables.check G events = true)
    (launch : Launch Group tables.waves) {access : Access} (size : access.ldsBytes = tables.bytes) {g : Group}
    {atoms : Nat → Word}
    (known : ∀ i : Fin tables.waves, (tables.known i).Holds atoms (storedEnv launch G events g i)) :
    Before tables G events launch access g := by
  unfold check at ok
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨⟨numbers, spares⟩, rest⟩, intervals⟩ := ok
  have hold : tables.places.Hold G (storedEnv launch G events g) := Places.hold wf numbers known
  have each {interval} (listed : interval ∈ tables.storing) := List.all_eq_true.mp intervals interval listed
  unfold checkInterval writersListed at each
  simp only [Bool.and_eq_true] at each
  refine ⟨fun i event member covered => ?_, fun interval fixed => ?_, fun interval listed fixed word small => ?_, hold⟩
  · refine lds_event_safe launch time spares size g i hold ?_
    have := List.all_eq_true.mp rest event member
    rwa [covered, Bool.not_true, Bool.false_or] at this
  · by_cases listed : interval ∈ tables.storing
    · obtain ⟨⟨⟨sites, -⟩, -⟩, same⟩ := each listed
      rw [fixed, cond_false] at same
      exact stores_oneWriter time (fun _ => rfl) hold sites (canon_sound wf same _)
    · intro i _ entry member
      obtain ⟨op, there, stored⟩ := (mem_ldsStoresIn rfl time).mp member
      have := List.all_eq_true.mp spares _ there
      have free : tables.storing.contains interval = false := by simpa using listed
      simp only [ldsEventSpares, free, Bool.false_or] at this
      rw [sparesLds_entries this] at stored
      cases stored
  · obtain ⟨⟨⟨sites, written⟩, listed'⟩, same⟩ := each listed
    rw [fixed, cond_false] at same
    rw [ldsAt_succ wf time]
    exact stored_word wf time (fun _ => rfl) hold sites (canon_sound wf same _) listed' written _ small

/-- All facts, if the nodes whose order the lanes exchange are no NaN. -/
theorem check_sound_given (wf : G.Wf) (time : timely G bounds events = true) (ok : tables.check G events = true)
    (launch : Launch Group tables.waves) {access : Access} (size : access.ldsBytes = tables.bytes) {g : Group}
    {atoms : Nat → Word}
    (known : ∀ i : Fin tables.waves, (tables.known i).Holds atoms (storedEnv launch G events g i))
    (numbers : ∀ i, G.Numbers tables.numbers (storedEnv launch G events g i)) :
    Facts tables G events launch access g := by
  have before := check_sound_before wf time ok launch size known
  unfold check at ok
  simp only [Bool.and_eq_true] at ok
  have each {interval} (listed : interval ∈ tables.storing) := List.all_eq_true.mp ok.2 interval listed
  unfold checkInterval writersListed at each
  simp only [Bool.and_eq_true] at each
  refine ⟨before.safe, fun interval => ?_, fun interval listed word small => ?_, before.places⟩ <;>
    cases fixed : tables.swapped.contains interval
  · exact before.oneWriter interval fixed
  · by_cases listed : interval ∈ tables.storing
    · obtain ⟨⟨⟨sites, -⟩, -⟩, same⟩ := each listed
      rw [fixed, cond_true] at same
      exact stores_oneWriter time (fun _ => rfl) before.places sites (swapped_sound wf same known numbers)
    · intro i _ entry member
      obtain ⟨op, there, stored⟩ := (mem_ldsStoresIn rfl time).mp member
      have := List.all_eq_true.mp ok.1.1.2 _ there
      have free : tables.storing.contains interval = false := by simpa using listed
      simp only [ldsEventSpares, free, Bool.false_or] at this
      rw [sparesLds_entries this] at stored
      cases stored
  · exact before.stored interval listed fixed word small
  · obtain ⟨⟨⟨sites, written⟩, listed'⟩, same⟩ := each listed
    rw [fixed, cond_true] at same
    rw [ldsAt_succ wf time]
    exact stored_word wf time (fun _ => rfl) before.places sites (swapped_sound wf same known numbers) listed'
      written _ small

theorem check_sound (wf : G.Wf) (time : timely G bounds events = true) (ok : tables.check G events = true)
    (launch : Launch Group tables.waves) {access : Access} (size : access.ldsBytes = tables.bytes) {g : Group}
    {atoms : Nat → Word}
    (known : ∀ i : Fin tables.waves, (tables.known i).Holds atoms (storedEnv launch G events g i))
    (none : tables.numbers = [] := by rfl) :
    Facts tables G events launch access g :=
  check_sound_given wf time ok launch size known fun _ _ listed => by rw [none] at listed; cases listed

end AMDGPU.Symbolic.LdsTables
