import AMDGPU.Symbolic.MetaTheory.Affine
import AMDGPU.Symbolic.Contracts.GridSoundVal
import AMDGPU.Symbolic.MetaTheory.StoredRuns
import AMDGPU.Symbolic.Meaning.StoredWords

/-! What the evaluated tables of LDS words mean for the waves of a workgroup. -/

namespace AMDGPU.Symbolic

variable {G : Graph} {waves : Nat} {places : Places}

theorem isOnes_value (wf : G.Wf) (env : Env) {id : Id} (ones : G.isOnes id = true) (lane : Fin 64) :
    G.value env id lane = 0xffffffff := by
  unfold Graph.isOnes at ones
  split at ones
  · rename_i value found
    rw [(wf.consistent env).const found, Nat.eq_of_beq_eq_true ones]
    rfl
  · cases ones

theorem full_mask (wf : G.Wf) (env : Env) {low high : Id} (first : G.isOnes low = true)
    (second : G.isOnes high = true) (lane : Fin 64) : (laneMask env G low high)[lane] = true := by
  have all : ∀ lane : Fin 64, (pair 0xffffffff 0xffffffff).getLsbD lane = true := by decide
  simp only [laneMask, maskOf, isOnes_value wf env first, isOnes_value wf env second, Fin.getElem_fin,
    Vector.getElem_ofFn]
  exact all lane

theorem Places.hold {known : Nat → Known} {depth : Nat} (wf : G.Wf)
    (ok : placesOk G known depth waves places = true) {envs : Fin waves → Env} {atoms : Nat → Word}
    (holds : ∀ i : Fin waves, (known i).Holds atoms (envs i)) : places.Hold G envs := by
  intro i lane id address found
  unfold at_ at found
  split at found
  · rename_i entry listed
    cases found
    have same : entry.1 = id := Nat.eq_of_beq_eq_true (List.find?_some (p := fun e : Id × (Nat → Nat → Nat) => e.1.beq id) listed)
    have checked := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp ok entry
      (List.mem_of_find?_eq_some listed)) i (List.mem_range.mpr i.isLt)) lane (List.mem_range.mpr lane.isLt)
    rw [force_eq, force_eq] at checked
    split at checked
    · rename_i value form
      rw [Bool.and_eq_true] at checked
      have lanes : Fin.ofNat 64 lane = lane := Fin.ext (Nat.mod_eq_of_lt lane.isLt)
      rw [lanes, same] at form
      rw [Graph.affine_sound wf (holds i) depth lane id _ form, ← Nat.eq_of_beq_eq_true checked.1]
      exact BitVec.toNat_ofNat _ _ |>.trans (Nat.mod_eq_of_lt (blt_iff.mp checked.2))
    · cases checked
  · cases found

theorem Affine.eq_of_sameTerms : ∀ {x y : List (Nat × Nat)}, sameTerms x y = true → x = y
  | [], [], _ => rfl
  | (a, c) :: rest, (b, d) :: rest', same => by
    simp only [sameTerms, Bool.and_eq_true] at same
    rw [Nat.eq_of_beq_eq_true same.1, Nat.eq_of_beq_eq_true same.2.1, eq_of_sameTerms same.2.2]
  | [], _ :: _, same => by cases same
  | _ :: _, [], same => by cases same

theorem Affine.eq_of_same {x y : Affine} (same : x.same y = true) : x = y := by
  simp only [Affine.same, Bool.and_eq_true] at same
  cases x; cases y
  rw [Affine.mk.injEq]
  exact ⟨Nat.eq_of_beq_eq_true same.1, eq_of_sameTerms same.2⟩

/-- A node with a checked form has its value. -/
theorem Forms.value {known : Nat → Known} {depth : Nat} {forms : Forms} (wf : G.Wf)
    (ok : formsOk G known depth waves forms = true) {env : Env} {atoms : Nat → Word} {i : Fin waves}
    (holds : (known i).Holds atoms env) {id : Id} {form : Nat → Nat → Affine} (listed : (id, form) ∈ forms)
    (lane : Fin 64) : G.value env id lane = (form i lane).value atoms := by
  have checked := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp ok _ listed) i
    (List.mem_range.mpr i.isLt)) lane (List.mem_range.mpr lane.isLt)
  rw [force_eq, force_eq] at checked
  split at checked
  · rename_i found
    rw [show Fin.ofNat 64 lane = lane from Fin.ext (Nat.mod_eq_of_lt lane.isLt)] at found
    rw [Graph.affine_sound wf holds depth lane id _ found, Affine.eq_of_same checked]
  · cases checked

theorem Site.eq_of_same {a b : Site} (same : a.same b = true) : a = b := by
  simp only [Site.same, Bool.and_eq_true, Nat.beq_eq] at same
  obtain ⟨h1, h2, h3, h4, h5⟩ := same
  cases a; cases b
  simp_all

/-- Words of an address in LDS. -/
theorem lds_byte (env : Env) (offset : Id) (delta : Nat) (lane : Fin 64) :
    (Address.lds offset).byte? env G delta lane = some ((G.value env offset lane).toNat + delta) := rfl

theorem mem_ldsStoresIn {env : Env} {bounds : List Nat} {events : List Event} (start : env.start = 0)
    (time : timely G bounds events = true) {interval : Nat} {entry : Stored} :
    entry ∈ ldsStoresIn (operations env G events) interval ↔
      ∃ op, .access interval op ∈ events ∧ entry ∈ entriesOf (op.denote env G) .lds := by
  unfold ldsStoresIn
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨pending, listed, stored⟩
    obtain ⟨at_, op, member, rfl⟩ := (mem_operations time).mp listed
    rw [start, Nat.zero_add] at stored
    split at stored
    · rename_i now
      dsimp only at now
      exact ⟨op, now ▸ member, stored⟩
    · cases stored
  · rintro ⟨op, member, stored⟩
    refine ⟨_, (mem_operations time).mpr ⟨interval, op, member, rfl⟩, ?_⟩
    rw [start, Nat.zero_add, ite_eq_left rfl]
    exact stored

theorem mem_storeEntries {env : Env} {low high : Id} {address : Address} {data : List (Nat × Id)} {words : Nat}
    {entry : Stored} :
    entry ∈ entriesOf ((SymOp.store low high address data words).denote env G) address.space ↔
      ∃ lane, (laneMask env G low high)[lane] = true ∧ ∃ word ∈ data, ∃ byte,
        address.byte? env G word.1 lane = some byte ∧ entry = ⟨byte, 4, G.value env word.2 lane⟩ := by
  simp only [entriesOf, SymOp.denote, Pending.stores, ite_true, Pending.size, List.mem_map, List.mem_flatMap,
    List.mem_finRange, true_and]
  constructor
  · rintro ⟨pair, ⟨lane, member⟩, rfl⟩
    split at member
    · rename_i enabled
      obtain ⟨word, listed, eq⟩ := List.mem_filterMap.mp member
      obtain ⟨byte, found, rfl⟩ := Option.map_eq_some_iff.mp eq
      exact ⟨lane, enabled, word, listed, byte, found, rfl⟩
    · cases member
  · rintro ⟨lane, enabled, word, listed, byte, found, rfl⟩
    refine ⟨(byte, G.value env word.2 lane), ⟨lane, ?_⟩, rfl⟩
    rw [ite_eq_left enabled]
    exact List.mem_filterMap.mpr ⟨word, listed, by rw [found]; rfl⟩

theorem sparesLds_entries {env : Env} {op : SymOp} (spares : op.sparesLds = true) :
    entriesOf (op.denote env G) .lds = [] := by
  cases op with
  | store low high address data words =>
    cases address with
    | lds => cases spares
    | _ => rfl
  | nstore short low high address delta data =>
    cases address with
    | lds => cases spares
    | _ => rfl
  | rmw => cases spares
  | _ => rfl

section

variable {envs : Fin waves → Env} {bounds : List Nat} {events : List Event} {bytes interval : Nat}
  {writer : Nat → Site} {canon : Nat → Nat}

/-- An LDS store of a lane is a word whose site has the lane's address node, distance and data node. -/
theorem op_lane (hold : places.Hold G envs)
    (ok : storesOk G places waves bytes events writer canon interval = true) {i : Fin waves}
    {entry : Stored} {op : SymOp} (listed : .access interval op ∈ events)
    (stored : entry ∈ entriesOf (op.denote (envs i) G) .lds) :
    ∃ low high offset data words, op = .store low high (.lds offset) data words ∧ ∃ word lane, ∃ stored ∈ data,
      entry = ⟨4 * word, 4, G.value (envs i) stored.2 lane⟩ ∧
      writer word = ⟨i, canon lane, offset, stored.1, stored.2⟩ ∧ 4 * word + 4 ≤ bytes ∧
      ∃ base, places.at_ offset i lane = some base ∧ base + stored.1 = 4 * word := by
  have checked := List.all_eq_true.mp ok _ listed
  dsimp only at checked
  rw [Nat.beq_refl, Bool.cond_true] at checked
  have other (spares : op.sparesLds = true) : False := by
    rw [sparesLds_entries spares] at stored
    cases stored
  cases op with
  | store low high address data words =>
    cases address with
    | lds offset =>
      simp only [Bool.and_eq_true] at checked
      obtain ⟨-, -, all⟩ := checked
      obtain ⟨lane, -, word, inData, byte, found, rfl⟩ := mem_storeEntries.mp stored
      have here := List.all_eq_true.mp (List.all_eq_true.mp all i (List.mem_range.mpr i.isLt)) lane
        (List.mem_range.mpr lane.isLt)
      rw [force_eq, force_eq] at here
      split at here
      · rename_i base place
        rw [force_eq] at here
        have this := List.all_eq_true.mp here word inData
        rw [force_eq, Bool.and_eq_true, Bool.and_eq_true] at this
        obtain ⟨aligned, below, same⟩ := this
        have aligned := Nat.eq_of_beq_eq_true aligned
        have below := Nat.ble_eq.mp below
        rw [lds_byte, hold i lane offset base place] at found
        cases found
        have four : 4 * ((base + word.1) / 4) = base + word.1 := by omega
        exact ⟨low, high, offset, data, words, rfl, (base + word.1) / 4, lane, word, inData, by rw [four],
          Site.eq_of_same same, by omega, base, place, four.symm⟩
      · cases here
    | _ => exact (other rfl).elim
  | _ => exact (other checked).elim

/-- Every LDS store of the interval is the word its site stores. -/
theorem stores_site (time : timely G bounds events = true)
    (start : ∀ i, (envs i).start = 0) (hold : places.Hold G envs)
    (ok : storesOk G places waves bytes events writer canon interval = true)
    (canonical : CanonHolds G events canon interval envs) {i : Fin waves} {entry : Stored}
    (member : entry ∈ ldsStoresIn (operations (envs i) G events) interval) :
    ∃ word, entry = ⟨4 * word, 4, (writer word).value G envs⟩ ∧ (writer word).wave = i ∧
      4 * word + 4 ≤ bytes := by
  obtain ⟨op, listed, stored⟩ := (mem_ldsStoresIn (start i) time).mp member
  obtain ⟨low, high, offset, data, words, rfl, word, lane, data_, inData, rfl, site, inside⟩ :=
    op_lane hold ok listed stored
  refine ⟨word, ?_, by rw [site], inside.1⟩
  rw [site]
  simp only [Site.value, Fin.is_lt, dite_true, Fin.eta]
  rw [canonical i lane low high offset data words listed data_ inData]

theorem stores_oneWriter (time : timely G bounds events = true)
    (start : ∀ i, (envs i).start = 0) (hold : places.Hold G envs)
    (ok : storesOk G places waves bytes events writer canon interval = true)
    (canonical : CanonHolds G events canon interval envs) :
    OneWriter fun i => ldsStoresIn (operations (envs i) G events) interval := by
  intro i j a memberA b memberB byte coversA coversB
  obtain ⟨word, rfl, waveA, -⟩ := stores_site time start hold ok canonical memberA
  obtain ⟨word', rfl, waveB, -⟩ := stores_site time start hold ok canonical memberB
  have same : word = word' := by
    obtain ⟨h1, h2⟩ := coversA
    obtain ⟨h3, h4⟩ := coversB
    dsimp only at h1 h2 h3 h4
    omega
  subst same
  exact ⟨Fin.ext (waveA.symm.trans waveB), rfl⟩

theorem landed_word {ι : Type} {stores : ι → List Stored} (one : OneWriter stores) (memory : Memory)
    {i : ι} {address : Nat} {value : Word} (member : ⟨address, 4, value⟩ ∈ stores i) :
    (landed stores memory).read address = value := by
  have byte (k : Nat) (small : k < 4) : landed stores memory (address + k) = wordByte value k := by
    rw [landed_written one memory member ⟨Nat.le_add_right _ _, by dsimp only; omega⟩]
    simp only [byteOf, Nat.add_sub_cancel_left]
  exact Contracts.read_of_bytes byte

/-- Every word is stored by its site. -/
theorem site_stores (wf : G.Wf) (time : timely G bounds events = true)
    (start : ∀ i, (envs i).start = 0) (hold : places.Hold G envs)
    (ok : storesOk G places waves bytes events writer canon interval = true) {words : Nat}
    {stores : List (Id × List (Nat × Id))} (listed : listedOk events stores interval = true)
    (written : writersOk places waves words stores writer = true) {word : Nat} (small : word < words) :
    ∃ i, ⟨4 * word, 4, (writer word).value G envs⟩ ∈ ldsStoresIn (operations (envs i) G events) interval := by
  have here := List.all_eq_true.mp written word (List.mem_range.mpr small)
  simp only [force_eq, Bool.and_eq_true, List.any_eq_true, Nat.beq_eq] at here
  obtain ⟨wave, lane, ⟨store, inStores, sameOffset, stored, inStore, sameDelta, sameId⟩, place⟩ := here
  have wave := blt_iff.mp wave
  have lane := blt_iff.mp lane
  obtain ⟨event, inEvents, found⟩ := List.any_eq_true.mp (List.all_eq_true.mp listed store inStores)
  split at found
  · rename_i at_ low high offset data
    simp only [Bool.and_eq_true, Nat.beq_eq, List.all_eq_true, List.any_eq_true] at found
    obtain ⟨rfl, rfl, data_⟩ := found
    obtain ⟨entry, inData, first, second⟩ := data_ stored inStore
    split at place
    · rename_i base at_
      have place := Nat.eq_of_beq_eq_true place
      refine ⟨⟨(writer word).wave, wave⟩, ?_⟩
      refine (mem_ldsStoresIn (start _) time).mpr ⟨_, inEvents, ?_⟩
      have checked := List.all_eq_true.mp ok _ inEvents
      dsimp only at checked
      rw [Nat.beq_refl, Bool.cond_true, Bool.and_eq_true, Bool.and_eq_true] at checked
      have lanes : (Fin.ofNat 64 (writer word).lane).val = (writer word).lane := Nat.mod_eq_of_lt lane
      refine mem_storeEntries.mpr ⟨Fin.ofNat 64 (writer word).lane,
        full_mask wf _ checked.1 checked.2.1 _, entry, inData, 4 * word, ?_, ?_⟩
      · rw [lds_byte, hold ⟨_, wave⟩ (Fin.ofNat 64 (writer word).lane) _ base (by
          rw [lanes, sameOffset]; exact at_)]
        rw [first, sameDelta, place]
      · simp only [Site.value, wave, dite_true, second, sameId]
    · cases place
  · cases found

/-- After the interval every word holds what its site stores. -/
theorem stored_word (wf : G.Wf) (time : timely G bounds events = true)
    (start : ∀ i, (envs i).start = 0) (hold : places.Hold G envs)
    (ok : storesOk G places waves bytes events writer canon interval = true)
    (canonical : CanonHolds G events canon interval envs) {words : Nat}
    {stores : List (Id × List (Nat × Id))} (listed : listedOk events stores interval = true)
    (written : writersOk places waves words stores writer = true) (memory : Memory) {word : Nat}
    (small : word < words) :
    (landed (fun i => ldsStoresIn (operations (envs i) G events) interval) memory).read (4 * word) =
      (writer word).value G envs := by
  obtain ⟨i, member⟩ := site_stores wf time start hold ok listed written small
  exact landed_word (stores_oneWriter time start hold ok canonical) memory member

theorem unwritten_lds {Group : Type} (launch : Launch Group waves) (time : timely G bounds events = true)
    {storing : List Nat} (ok : events.all (ldsEventSpares storing) = true) (g : Group)
    (free : storing.contains interval = false) (address size : Nat) :
    (runStores launch G events).Unwritten g interval address size .lds := by
  intro i entry member
  obtain ⟨op, listed, stored⟩ := (mem_ldsStoresIn rfl time).mp member
  have := List.all_eq_true.mp ok _ listed
  simp only [ldsEventSpares, free, Bool.false_or] at this
  rw [sparesLds_entries this] at stored
  cases stored

end

/-! ### Safety of the events -/

section

variable {Group : Type} {stores : Stores Group waves} {access : Access} {g : Group} {env : Env}
  {interval : Nat}

/-- A word that may be read, by address space. -/
def Access.Reads (access : Access) (byte : Nat) : Space → Prop
  | .global => ∀ k < 4, access.readable (byte + k)
  | .lds => byte + 4 ≤ access.ldsBytes

def Access.Stores (access : Access) (byte : Nat) : Space → Prop
  | .global => ∀ k < 4, access.writable (byte + k)
  | .lds => byte + 4 ≤ access.ldsBytes

/-- A load is safe if each enabled lane reads an aligned word that it may read and that nobody stores. -/
theorem vload_safe {dst : VReg} {low high : Id} {address : Address} {deltas : List Nat}
    (each : ∀ lane, ∀ delta ∈ deltas, ∀ byte, address.byte? env G delta lane = some byte →
      byte % 4 = 0 ∧ Access.Reads access byte address.space ∧
        stores.Unwritten g interval byte 4 address.space) :
    Event.Safe stores access g env G (.access interval (.vload dst low high address deltas)) := by
  have all : ∀ entry ∈ ((SymOp.vload dst low high address deltas).denote env G).reads,
      entry.1 = address.space ∧ entry.2 % 4 = 0 ∧ Access.Reads access entry.2 address.space ∧
        stores.Unwritten g interval entry.2 4 address.space := by
    intro entry member
    simp only [SymOp.denote, Pending.reads, List.mem_flatMap, List.mem_map, List.mem_filterMap,
      List.mem_finRange, true_and] at member
    obtain ⟨_, ⟨delta, listed, rfl⟩, lane, found⟩ := member
    split at found
    · simp only [Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta] at found
      obtain ⟨byte, here, rfl⟩ := Option.map_eq_some_iff.mp found
      exact ⟨rfl, each lane delta listed byte here⟩
    · cases found
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro entry member
    obtain ⟨space, aligned, reads, -⟩ := all entry member
    refine ⟨aligned, ?_⟩
    rw [space]
    revert reads
    cases address.space <;> exact id
  · intro entry member
    cases member
  · intro entry member
    cases member
  · intro entry member
    obtain ⟨space, -, -, free⟩ := all entry member
    rw [space]
    exact free

/-- A store is safe if each enabled lane stores aligned words where it may. -/
theorem store_safe {low high : Id} {address : Address} {data : List (Nat × Id)} {words : Nat}
    (each : ∀ lane, ∀ entry ∈ data, ∀ byte, address.byte? env G entry.1 lane = some byte →
      byte % 4 = 0 ∧ Access.Stores access byte address.space) :
    Event.Safe stores access g env G (.access interval (.store low high address data words)) := by
  have all : ∀ space, ∀ entry ∈ ((SymOp.store low high address data words).denote env G).written space,
      space = address.space ∧ entry.1 % 4 = 0 ∧ Access.Stores access entry.1 address.space := by
    intro space entry member
    simp only [SymOp.denote, Pending.written, Pending.stores] at member
    split at member
    · rename_i same
      simp only [List.mem_flatMap, List.mem_finRange, true_and] at member
      obtain ⟨lane, member⟩ := member
      split at member
      · obtain ⟨word, listed, found⟩ := List.mem_filterMap.mp member
        obtain ⟨byte, here, rfl⟩ := Option.map_eq_some_iff.mp found
        exact ⟨same.symm, each lane word listed byte here⟩
      · cases member
    · cases member
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro entry member
    cases member
  · intro entry member
    obtain ⟨space, aligned, may⟩ := all _ entry member
    rw [← space] at may
    exact ⟨aligned, may⟩
  · intro entry member
    obtain ⟨space, aligned, may⟩ := all _ entry member
    rw [← space] at may
    exact ⟨aligned, may⟩
  · intro entry member
    cases member

theorem tload_safe {target : AMDGPU.Target} {dst : VReg} {offset : Id} {delta : Nat}
    (each : ∀ lane, ((G.value env offset lane).toNat + delta) % 8 = 0 ∧
      (G.value env offset lane).toNat + delta + 8 ≤ access.ldsBytes)
    (free : ∀ address size, stores.Unwritten g interval address size .lds) :
    Event.Safe stores access g env G (.access interval (.tload target dst offset delta)) := by
  have all : ∀ entry ∈ ((SymOp.tload target dst offset delta).denote env G).reads,
      entry.1 = .lds ∧ entry.2 % 4 = 0 ∧ entry.2 + 4 ≤ access.ldsBytes := by
    intro entry member
    simp only [SymOp.denote, Pending.reads, List.mem_flatMap, List.mem_finRange, true_and,
      Fin.getElem_fin, Vector.getElem_ofFn, List.mem_cons, List.not_mem_nil, or_false] at member
    obtain ⟨lane, rfl | rfl⟩ := member
    · exact ⟨rfl, by have := (each lane).1; dsimp only [Fin.eta]; omega,
        by have := (each lane).2; dsimp only [Fin.eta]; omega⟩
    · exact ⟨rfl, by have := (each lane).1; dsimp only [Fin.eta]; omega,
        by have := (each lane).2; dsimp only [Fin.eta]; omega⟩
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro entry member
    obtain ⟨space, aligned, reads⟩ := all entry member
    refine ⟨aligned, ?_⟩
    rw [space]
    exact reads
  · intro entry member
    cases member
  · intro entry member
    cases member
  · intro entry member
    rw [(all entry member).1]
    exact free _ _

theorem bload_safe {target : AMDGPU.Target} {dst : VReg} {offset : Id} {delta : Nat}
    (each : ∀ lane, ((G.value env offset lane).toNat + delta) % 8 = 0 ∧
      (G.value env offset lane).toNat + delta + 8 ≤ access.ldsBytes)
    (free : ∀ address size, stores.Unwritten g interval address size .lds) :
    Event.Safe stores access g env G (.access interval (.bload target dst offset delta)) := by
  have all : ∀ entry ∈ ((SymOp.bload target dst offset delta).denote env G).reads,
      entry.1 = .lds ∧ entry.2 % 4 = 0 ∧ entry.2 + 4 ≤ access.ldsBytes := by
    intro entry member
    simp only [SymOp.denote, Pending.reads, List.mem_flatMap, List.mem_finRange, true_and,
      Fin.getElem_fin, Vector.getElem_ofFn, List.mem_cons, List.not_mem_nil, or_false] at member
    obtain ⟨lane, rfl | rfl⟩ := member
    · exact ⟨rfl, by have := (each lane).1; dsimp only [Fin.eta]; omega,
        by have := (each lane).2; dsimp only [Fin.eta]; omega⟩
    · exact ⟨rfl, by have := (each lane).1; dsimp only [Fin.eta]; omega,
        by have := (each lane).2; dsimp only [Fin.eta]; omega⟩
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro entry member
    obtain ⟨space, aligned, reads⟩ := all entry member
    refine ⟨aligned, ?_⟩
    rw [space]
    exact reads
  · intro entry member
    cases member
  · intro entry member
    cases member
  · intro entry member
    rw [(all entry member).1]
    exact free _ _

end

/-- The checked LDS events are safe in every wave, if nobody stores in the other intervals. -/
theorem lds_event_safe_of {Group : Type} {stores : Stores Group waves} {bytes : Nat} {storing : List Nat}
    {access : Access} (size : access.ldsBytes = bytes) {g : Group}
    (unwritten : ∀ interval, storing.contains interval = false → ∀ address size,
      stores.Unwritten g interval address size .lds)
    {envs : Fin waves → Env} (hold : places.Hold G envs) (i : Fin waves) {event : Event}
    (ok : ldsEventOk G places waves bytes storing event = true) :
    Event.Safe stores access g (envs i) G event := by
  subst size
  have lanes {f : Nat → Nat → Bool}
      (all : ((List.range waves).all fun wave => (List.range 64).all fun lane => f wave lane) = true)
      (lane : Fin 64) : f i lane = true :=
    List.all_eq_true.mp (List.all_eq_true.mp all i (List.mem_range.mpr i.isLt)) lane
      (List.mem_range.mpr lane.isLt)
  unfold ldsEventOk at ok
  split at ok
  · rename_i interval _ _ _ offset deltas
    rw [Bool.and_eq_true, Bool.not_eq_true'] at ok
    refine vload_safe fun lane delta listed byte found => ?_
    have here := lanes ok.2 lane
    split at here
    · rename_i start place
      rw [lds_byte, hold i lane offset start place] at found
      cases found
      have this := List.all_eq_true.mp here delta listed
      rw [Bool.and_eq_true] at this
      exact ⟨Nat.eq_of_beq_eq_true this.1, Nat.ble_eq.mp this.2,
        unwritten _ ok.1 _ _⟩
    · cases here
  · rename_i interval _ _ offset delta
    rw [Bool.and_eq_true, Bool.not_eq_true'] at ok
    refine tload_safe (fun lane => ?_) fun address size => unwritten _ ok.1 _ _
    have here := lanes ok.2 lane
    split at here
    · rename_i start place
      rw [hold i lane offset start place]
      rw [Bool.and_eq_true] at here
      exact ⟨Nat.eq_of_beq_eq_true here.1, Nat.ble_eq.mp here.2⟩
    · cases here
  · rename_i interval _ _ offset delta
    rw [Bool.and_eq_true, Bool.not_eq_true'] at ok
    refine bload_safe (fun lane => ?_) fun address size => unwritten _ ok.1 _ _
    have here := lanes ok.2 lane
    split at here
    · rename_i start place
      rw [hold i lane offset start place]
      rw [Bool.and_eq_true] at here
      exact ⟨Nat.eq_of_beq_eq_true here.1, Nat.ble_eq.mp here.2⟩
    · cases here
  · refine ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;> intro entry member <;> cases member
  · rename_i interval low high offset data words
    simp only [Bool.and_eq_true] at ok
    refine store_safe fun lane entry listed byte found => ?_
    have here := lanes ok.2.2.2 lane
    split at here
    · rename_i start place
      rw [lds_byte, hold i lane offset start place] at found
      cases found
      have this := List.all_eq_true.mp here entry listed
      rw [Bool.and_eq_true] at this
      exact ⟨Nat.eq_of_beq_eq_true this.1, Nat.ble_eq.mp this.2⟩
    · cases here
  · rename_i offset delta align
    intro lane _
    have here := lanes ok lane
    split at here
    · rename_i start place
      rw [hold i lane offset start place]
      exact Nat.eq_of_beq_eq_true here
    · cases here
  · cases ok

/-- The checked LDS events are safe in every wave. -/
theorem lds_event_safe {Group : Type} (launch : Launch Group waves) {bounds : List Nat}
    {events : List Event} (time : timely G bounds events = true) {bytes : Nat} {storing : List Nat}
    (spares : events.all (ldsEventSpares storing) = true) {access : Access}
    (size : access.ldsBytes = bytes) (g : Group) (i : Fin waves)
    (hold : places.Hold G (storedEnv launch G events g)) {event : Event}
    (ok : ldsEventOk G places waves bytes storing event = true) :
    Event.Safe (runStores launch G events) access g (storedEnv launch G events g i) G event :=
  lds_event_safe_of size (fun _ free => unwritten_lds launch time spares g free) hold i ok

end AMDGPU.Symbolic
