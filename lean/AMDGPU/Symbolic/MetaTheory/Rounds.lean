import AMDGPU.Symbolic.Meaning.Rounds
import AMDGPU.Symbolic.MetaTheory.Checked

/-! What a successful `roundsOk` proves about every launch with full waves. -/

namespace AMDGPU.Symbolic

open Checked

variable {G : Graph} {waves : Nat} {places : Places} {envs : Fin waves → Env} {bounds : List Nat}
  {events : List Event} {round : Round}

/-- An LDS store of a lane is a word that the table names. -/
theorem Round.op_lane (hold : places.Hold G envs) (ok : round.laidOk G places waves events = true) {i : Fin waves}
    {entry : Stored} {op : SymOp} (listed : .access round.interval op ∈ events)
    (stored : entry ∈ entriesOf (op.denote (envs i) G) .lds) :
    ∃ low high offset data words, op = .store low high (.lds offset) data words ∧
      ∃ word < round.words, ∃ lane, ∃ stored ∈ data,
      entry = ⟨4 * word, 4, G.value (envs i) stored.2 lane⟩ ∧
      (round.owned = true → (round.writer word).wave = i) ∧ (round.writer word).offset = offset ∧
      (round.writer word).delta = stored.1 ∧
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
        have below := blt_iff.mp below
        rw [lds_byte, hold i lane offset base place] at found
        cases found
        have four : 4 * ((base + word.1) / 4) = base + word.1 := by omega
        rw [Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at same
        obtain ⟨wave, first, second⟩ := same
        refine ⟨low, high, offset, data, words, rfl, (base + word.1) / 4, below, lane, word, inData,
          by rw [four],
          fun owned => ?_, Nat.eq_of_beq_eq_true first, Nat.eq_of_beq_eq_true second, base, place, four.symm⟩
        rw [owned] at wave
        exact Nat.eq_of_beq_eq_true (wave.resolve_left (by simp))
      · cases here
    | _ => exact (other rfl).elim
  | _ => exact (other checked).elim

/-- Every word of the round is stored by some lane. -/
theorem Round.stores (wf : G.Wf) (time : timely G bounds events = true) (start : ∀ i, (envs i).start = 0)
    (hold : places.Hold G envs) (ok : round.ok G places waves events = true) {word : Nat}
    (small : word < round.words) :
    ∃ i, ∃ entry ∈ ldsStoresIn (operations (envs i) G events) round.interval, entry.address = 4 * word := by
  unfold Round.ok at ok
  simp only [Bool.and_eq_true] at ok
  obtain ⟨laid, -, listed, written⟩ := ok
  have here := List.all_eq_true.mp written word (List.mem_range.mpr small)
  simp only [force_eq, Bool.and_eq_true, List.any_eq_true, Nat.beq_eq] at here
  obtain ⟨wave, lane, ⟨store, inStores, sameOffset, stored, inStore, sameDelta, -⟩, place⟩ := here
  have wave := blt_iff.mp wave
  have lane := blt_iff.mp lane
  obtain ⟨event, inEvents, found⟩ := List.any_eq_true.mp (List.all_eq_true.mp listed store inStores)
  split at found
  · rename_i at_ low high offset data
    simp only [Bool.and_eq_true, Nat.beq_eq, List.all_eq_true, List.any_eq_true] at found
    obtain ⟨rfl, rfl, data_⟩ := found
    obtain ⟨entry, inData, first, -⟩ := data_ stored inStore
    split at place
    · rename_i base at_
      have place := Nat.eq_of_beq_eq_true place
      let i : Fin waves := ⟨(round.writer word).wave, wave⟩
      have checked := List.all_eq_true.mp laid.1 _ inEvents
      dsimp only at checked
      rw [Nat.beq_refl, Bool.cond_true, Bool.and_eq_true, Bool.and_eq_true] at checked
      have lanes : (Fin.ofNat 64 (round.writer word).lane).val = (round.writer word).lane := Nat.mod_eq_of_lt lane
      refine ⟨i, _, (mem_ldsStoresIn (start _) time).mpr ⟨_, inEvents, mem_storeEntries.mpr
        ⟨Fin.ofNat 64 (round.writer word).lane, full_mask wf _ checked.1 checked.2.1 _, entry, inData, 4 * word, ?_,
          rfl⟩⟩, rfl⟩
      rw [lds_byte, hold i (Fin.ofNat 64 (round.writer word).lane) _ base (by rw [lanes, sameOffset]; exact at_)]
      rw [first, sameDelta, place]
    · cases place
  · cases found

theorem Round.lanes_sound {Group : Type} (launch : Launch Group waves) (time : timely G bounds events = true)
    (hold : ∀ g lds, places.Hold G fun i => historyEnv launch g i lds) (ok : round.laidOk G places waves events = true) :
    round.Lanes places G events launch := by
  intro g lds i entry member
  obtain ⟨op, event, inOp⟩ := (mem_ldsStoresIn rfl time).mp member
  obtain ⟨_, _, offset, data, _, rfl, word, small, lane, stored, inData, rfl, -, -, -, start, place, sum⟩ :=
    round.op_lane (hold g lds) ok event inOp
  exact ⟨word, small, lane, (offset, data), mem_ldsStores event, stored, inData, start, place, sum, rfl⟩

theorem Round.read_sound {Group : Type} (launch : Launch Group waves) (wf : G.Wf)
    (time : timely G bounds events = true) (hold : ∀ g lds, places.Hold G fun i => historyEnv launch g i lds)
    (ok : round.ok G places waves events = true) : round.Read places G events launch := by
  intro g lds lands word small
  obtain ⟨i, first, member, address⟩ := round.stores wf time (fun _ => rfl) (hold g lds) ok small
  obtain ⟨j, entry, inside, same, bytes⟩ := (lands.settles round.interval).taken i _ member
  unfold Round.ok at ok
  rw [Bool.and_eq_true, Bool.and_eq_true] at ok
  obtain ⟨word', -, lane, store, inStores, stored, inStore, start, place, sum, rfl⟩ :=
    round.lanes_sound launch time hold ok.1.1 g lds j entry inside
  rw [address] at same bytes
  obtain rfl : word' = word := by dsimp only at same; omega
  exact ⟨j, lane, store, inStores, stored, inStore, start, place, sum, Contracts.read_of_bytes bytes⟩

/-- An event outside the rounds stores nothing in LDS. -/
theorem spares_entries {storing : List Nat} (spares : events.all (ldsEventSpares storing) = true) {env : Env}
    {interval : Nat} {op : SymOp} (listed : .access interval op ∈ events) (free : storing.contains interval = false) :
    entriesOf (op.denote env G) .lds = [] := by
  have := List.all_eq_true.mp spares _ listed
  simp only [ldsEventSpares, free, Bool.false_or] at this
  exact sparesLds_entries this

theorem ldsStores_of_mem {interval : Nat} {event : Event} {rest : List Event}
    (once : onceOk (ldsStores interval (event :: rest)) = true) : onceOk (ldsStores interval rest) = true := by
  cases event with
  | access at_ op =>
    cases op with
    | store _ _ address _ =>
      cases address with
      | lds =>
        simp only [ldsStores] at once
        cases now : at_.beq interval <;> rw [now] at once
        · exact once
        · exact (Bool.and_eq_true_iff.mp once).2
      | _ => exact once
    | _ => exact once
  | _ => exact once

/-- A wave stores to each byte once in an interval. -/
theorem rounds_once {rounds : List Round} (start : ∀ i, (envs i).start = 0) (hold : places.Hold G envs)
    {all : List Event} (time : Symbolic.timely G bounds all = true)
    (spares : all.all (ldsEventSpares (rounds.map (·.interval))) = true)
    (ok : ∀ round ∈ rounds, round.laidOk G places waves all = true) (i : Fin waves) :
    ∀ {events : List Event}, events ⊆ all → (∀ round ∈ rounds, onceOk (ldsStores round.interval events) = true) →
      StoresOnce (operations (envs i) G events)
  | [], _, _ => .nil
  | event :: rest, sub, once => by
    have here := sub List.mem_cons_self
    have others := rounds_once start hold time spares ok i (fun _ m => sub (List.mem_cons_of_mem _ m))
      fun round member => ldsStores_of_mem (once round member)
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
          by_cases inside : (rounds.map (·.interval)).contains interval = true
          swap
          · rw [spares_entries spares here (by simpa using inside)] at memberA
            cases memberA
          simp only [List.contains_eq_mem, List.mem_map, decide_eq_true_eq] at inside
          obtain ⟨round, member, rfl⟩ := inside
          obtain ⟨_, _, offset, data, _, rfl, word, -, lane, stored, inData, rfl, -, offsetA, deltaA, -⟩ :=
            round.op_lane hold (ok round member) here memberA
          obtain ⟨_, _, offset', data', _, rfl, word', -, lane', stored', inData', rfl, -, offsetB, deltaB, -⟩ :=
            round.op_lane hold (ok round member) there memberB
          obtain rfl : word = word' := by
            obtain ⟨h1, h2⟩ := coversA
            obtain ⟨h3, h4⟩ := coversB
            dsimp only at h1 h2 h3 h4
            omega
          obtain rfl := offsetA.symm.trans offsetB
          have once := once round member
          simp only [ldsStores, Nat.beq_refl, Bool.cond_true, onceOk, Bool.and_eq_true] at once
          have apart := List.all_eq_true.mp once.1 _ (mem_ldsStores listed)
          simp only [Nat.beq_refl, Bool.not_true, Bool.false_or, List.all_eq_true] at apart
          have := apart stored inData stored' inData'
          rw [← deltaA, ← deltaB, Nat.beq_refl] at this
          cases this

/-- Blocks of one length, or empty. An entry is in the block of an element, and its neighbours too. -/
theorem flatMap_block {α β : Type} {f : α → List β} {width : Nat} (positive : 0 < width) (list : List α)
    (each : ∀ x ∈ list, (f x).length = width ∨ f x = []) : ∀ {index : Nat} {entry : β},
    (list.flatMap f)[index]? = some entry → ∃ x ∈ list, (f x).length = width ∧
      (f x)[index % width]? = some entry ∧ ∀ k < width, (list.flatMap f)[index / width * width + k]? = (f x)[k]? := by
  induction list with
  | nil => intro _ _ found; simp at found
  | cons x rest ih =>
    intro index entry found
    have ih := @ih fun y member => each y (List.mem_cons_of_mem _ member)
    rw [List.flatMap_cons] at found ⊢
    rcases each x List.mem_cons_self with full | empty
    · by_cases first : index < width
      · rw [List.getElem?_append_left (by omega)] at found
        refine ⟨x, List.mem_cons_self, full, by rwa [Nat.mod_eq_of_lt first], fun k small => ?_⟩
        rw [Nat.div_eq_of_lt first, Nat.zero_mul, Nat.zero_add, List.getElem?_append_left (by omega)]
      · obtain ⟨later, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt first)
        rw [List.getElem?_append_right (by omega), full, Nat.add_sub_cancel_left] at found
        obtain ⟨y, member, length, here, all⟩ := ih found
        refine ⟨y, List.mem_cons_of_mem _ member, length, by rwa [Nat.add_mod_left], fun k small => ?_⟩
        rw [Nat.add_div_left _ positive, Nat.succ_mul, List.getElem?_append_right (by omega), full,
          show later / width * width + width + k - width = later / width * width + k by omega]
        exact all k small
    · rw [empty, List.nil_append] at found ⊢
      obtain ⟨y, member, rest⟩ := ih found
      exact ⟨y, List.mem_cons_of_mem _ member, rest⟩

theorem Round.cells_whole (round : Round) (ok : round.cellsOk places waves events = true)
    (shared : round.owned = false) : 0 < round.width ∧ round.width ∣ round.words ∧ round.width ∈ [1, 2, 4] := by
  unfold Round.cellsOk at ok
  rw [shared, Bool.false_or, Bool.and_eq_true, Bool.and_eq_true] at ok
  have width : round.width ∈ [1, 2, 4] := by simpa using ok.1
  refine ⟨?_, Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true ok.2.1), width⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at width
  omega

/-- Each access of a round that is not owned writes one aligned cell. -/
theorem Round.accesses_sound (round : Round) (hold : places.Hold G envs)
    (laid : round.laidOk G places waves events = true) (ok : round.cellsOk places waves events = true)
    (shared : round.owned = false) {i : Fin waves} {op : SymOp} (listed : .access round.interval op ∈ events)
    {index : Nat} {entry : Nat × Word} (found : ((op.denote (envs i) G).stores .lds)[index]? = some entry) :
    (op.denote (envs i) G).width = 4 * round.width ∧ ∃ value, (op.denote (envs i) G).access? index =
      some (4 * (entry.1 / 4 / round.width * round.width), value) := by
  obtain ⟨low, high, offset, data, words, rfl, -⟩ :=
    round.op_lane hold laid listed (List.mem_map_of_mem (List.mem_of_getElem? found))
  obtain ⟨positive, -, known⟩ := round.cells_whole ok shared
  unfold Round.cellsOk at ok
  rw [shared, Bool.false_or, Bool.and_eq_true, Bool.and_eq_true] at ok
  have here := List.all_eq_true.mp ok.2.2 _ listed
  dsimp only at here
  rw [Nat.beq_refl, Bool.cond_true, Bool.and_eq_true, Bool.and_eq_true, force_eq, Bool.and_eq_true] at here
  obtain ⟨sameWords, length, follow, aligned⟩ := here
  obtain rfl := Nat.eq_of_beq_eq_true sameWords
  have length := Nat.eq_of_beq_eq_true length
  generalize (data.headD (0, 0)).1 = first at follow aligned
  generalize round.width = words at *
  refine ⟨rfl, ?_⟩
  simp only [SymOp.denote, Address.space, Pending.stores, ite_true, lds_byte, Option.map_some,
    List.filterMap_eq_map'] at found
  obtain ⟨lane, -, full, entryAt, all⟩ := flatMap_block positive _ (fun lane _ => by
    split
    · exact .inl (by simp [length])
    · exact .inr rfl) found
  have enabled : (laneMask (envs i) G low high)[lane] = true := by
    by_contra off
    rw [ite_eq_right off] at full
    exact absurd full.symm (Nat.ne_of_gt positive)
  simp only [enabled, ite_true] at entryAt all
  have start := List.all_eq_true.mp (List.all_eq_true.mp aligned i (List.mem_range.mpr i.isLt)) lane
    (List.mem_range.mpr lane.isLt)
  split at start
  swap
  · cases start
  rename_i base place
  have start := Nat.eq_of_beq_eq_true start
  rw [hold i lane offset base place] at entryAt all
  have parts (k : Nat) (small : k < words) : ∃ value, (data.map fun stored =>
      (base + stored.1, G.value (envs i) stored.2 lane))[k]? = some (base + first + 4 * k, value) := by
    have inside : k < data.length := by omega
    have follows := Nat.eq_of_beq_eq_true (List.all_eq_true.mp follow k (List.mem_range.mpr small))
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inside, Option.getD_some] at follows
    refine ⟨G.value (envs i) data[k].2 lane, ?_⟩
    rw [List.getElem?_map, List.getElem?_eq_getElem inside, Option.map_some, follows, Nat.add_assoc]
  have address : 4 * (entry.1 / 4 / words * words) = base + first := by
    obtain ⟨value, here⟩ := parts (index % words) (Nat.mod_lt _ positive)
    cases here.symm.trans entryAt
    have small := Nat.mod_lt index positive
    simp only [List.mem_cons, List.not_mem_nil, or_false] at known
    rcases known with rfl | rfl | rfl <;> dsimp only <;> omega
  rw [address]
  simp only [SymOp.denote, Address.space, lds_byte, Option.map_some, List.filterMap_eq_map']
  rw [hold i lane offset base place] at *
  simp only [List.mem_cons, List.not_mem_nil, or_false] at known
  rcases known with rfl | rfl | rfl
  · obtain ⟨a, atA⟩ := parts 0 (by decide)
    have atA := (all 0 (by decide)).trans atA
    simp only [Nat.div_one, Nat.mul_one, Nat.add_zero, Nat.mul_zero] at atA
    exact ⟨_, by simp only [Pending.access?, atA, Option.map_some]; rfl⟩
  · obtain ⟨a, atA⟩ := parts 0 (by decide)
    obtain ⟨b, atB⟩ := parts 1 (by decide)
    have atA := (all 0 (by decide)).trans atA
    have atB := (all 1 (by decide)).trans atB
    simp only [Nat.add_zero, Nat.mul_zero, Nat.mul_one] at atA atB
    exact ⟨_, by simp only [Pending.access?, atA, atB, Option.bind_eq_bind, Option.bind_some, ite_true]; rfl⟩
  · obtain ⟨a, atA⟩ := parts 0 (by decide)
    obtain ⟨b, atB⟩ := parts 1 (by decide)
    obtain ⟨c, atC⟩ := parts 2 (by decide)
    obtain ⟨d, atD⟩ := parts 3 (by decide)
    have atA := (all 0 (by decide)).trans atA
    have atB := (all 1 (by decide)).trans atB
    have atC := (all 2 (by decide)).trans atC
    have atD := (all 3 (by decide)).trans atD
    simp only [Nat.add_zero, Nat.mul_zero, Nat.mul_one, Nat.reduceMul] at atA atB atC atD
    exact ⟨_, by simp only [Pending.access?, atA, atB, atC, atD, Option.bind_eq_bind, Option.bind_some, and_self,
      ite_true]; rfl⟩

/-- **Rounds.** -/
theorem rounds_sound {rounds : List Round} {bytes : Nat} (wf : G.Wf) (time : timely G bounds events = true)
    (numbers : placesOk G known depth waves places = true)
    (ok : roundsOk rounds G places waves bytes events = true) {Group : Type} (launch : Launch Group waves)
    (access : Access) (size : access.ldsBytes = bytes)
    (items : ∀ g i, ∀ lane : Fin 64, ((launch.regs g i).vgpr 0)[lane] = BitVec.ofNat 32 (64 * i.val + lane)) :
    LdsHistories (Round.shares rounds) places G events launch access ∧
      ∀ round ∈ rounds, round.Read places G events launch ∧ round.Lanes places G events launch := by
  unfold roundsOk at ok
  simp only [Bool.and_eq_true] at ok
  obtain ⟨each, spares, rest⟩ := ok
  have both := List.all_eq_true.mp each
  have each (round) (member : round ∈ rounds) : round.ok G places waves events = true :=
    (Bool.and_eq_true_iff.mp (both round member)).1
  have widths (round) (member : round ∈ rounds) : Round.widthAt rounds round.interval = round.width :=
    Nat.eq_of_beq_eq_true (Bool.and_eq_true_iff.mp (both round member)).2
  have laid (round) (member : round ∈ rounds) : round.laidOk G places waves events = true := by
    have := each round member
    unfold Round.ok at this
    exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp this).1).1
  have celled (round) (member : round ∈ rounds) : round.cellsOk places waves events = true := by
    have := each round member
    unfold Round.ok at this
    exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp this).1).2
  have cells (round) (member : round ∈ rounds) (shared : round.owned = false) :=
    round.cells_whole (celled round member) shared
  have hold (g) (lds : Nat → Memory) : places.Hold G fun i => historyEnv launch g i lds :=
    Places.hold wf numbers (known_holds launch lds items g)
  have lanes (round) (member : round ∈ rounds) := round.lanes_sound launch time hold (laid round member)
  have outside {g : Group} {lds : Nat → Memory} {interval : Nat} {i : Fin waves} {entry : Stored}
      (member : entry ∈ historyStores launch G events g lds interval i) :
      ∃ round ∈ rounds, round.interval = interval := by
    obtain ⟨op, event, inOp⟩ := (mem_ldsStoresIn rfl time).mp member
    by_contra none
    rw [spares_entries spares event (by simpa using none)] at inOp
    cases inOp
  refine ⟨{
    words := fun g lds interval i entry member => ?_
    owner := fun g lds interval free i j a memberA b memberB byte coversA coversB => ?_
    listed := fun g lds interval address joint i entry member => ?_
    covered := fun g lds interval address joint => ?_
    whole := fun interval address joint k small => ?_
    positive := fun interval address joint => ?_
    accesses := fun g i lds interval address joint op event index entry found => ?_
    once := fun g i lds => rounds_once (fun _ => rfl) (hold g lds) time spares laid i (List.Subset.refl _)
      fun round member => ?_
    safe := fun lds g i event member below => ?_
    hold }, fun round member => ⟨round.read_sound launch wf time hold (each round member), lanes round member⟩⟩
  · obtain ⟨round, listed, rfl⟩ := outside member
    obtain ⟨word, -, _, _, _, _, _, _, _, _, rfl⟩ := lanes round listed g lds i entry member
    exact ⟨rfl, Nat.mul_mod_right 4 word⟩
  · obtain ⟨round, listed, rfl⟩ := outside memberA
    obtain ⟨opA, eventA, inA⟩ := (mem_ldsStoresIn rfl time).mp memberA
    obtain ⟨opB, eventB, inB⟩ := (mem_ldsStoresIn rfl time).mp memberB
    obtain ⟨_, _, _, _, _, rfl, word, small, _, _, _, rfl, waveA, -⟩ :=
      round.op_lane (hold g lds) (laid round listed) eventA inA
    obtain ⟨_, _, _, _, _, rfl, word', _, _, _, _, rfl, waveB, -⟩ :=
      round.op_lane (hold g lds) (laid round listed) eventB inB
    obtain rfl : word = word' := by
      obtain ⟨h1, h2⟩ := coversA
      obtain ⟨h3, h4⟩ := coversB
      dsimp only at h1 h2 h3 h4
      omega
    have owned : round.owned = true := by
      by_contra not
      exact free (4 * word) ⟨round, listed, by simpa using not, rfl, word, small, rfl⟩
    exact Fin.ext ((waveA owned).symm.trans (waveB owned))
  · obtain ⟨round, inside, joint, rfl, -⟩ := joint
    obtain ⟨word, small, _, _, _, _, _, _, _, _, rfl⟩ := lanes round inside g lds i entry member
    exact ⟨round, inside, joint, rfl, word, small, rfl⟩
  · obtain ⟨round, inside, -, rfl, word, small, rfl⟩ := joint
    exact round.stores wf time (fun _ => rfl) (hold g lds) (each round inside) small
  · obtain ⟨round, inside, shared, rfl, word, less, rfl⟩ := joint
    obtain ⟨positive, ⟨count, whole⟩, -⟩ := cells round inside shared
    change k < Round.widthAt rounds round.interval at small
    change Round.Joint rounds round.interval (4 * (4 * word / 4 / Round.widthAt rounds round.interval *
      Round.widthAt rounds round.interval + k))
    rw [widths round inside] at small ⊢
    refine ⟨round, inside, shared, rfl, _, ?_, rfl⟩
    rw [Nat.mul_div_cancel_left _ (by decide : 0 < 4)]
    have : word / round.width < count := Nat.div_lt_of_lt_mul (by rwa [← whole])
    calc _ < word / round.width * round.width + round.width := Nat.add_lt_add_left small _
      _ = (word / round.width + 1) * round.width := (Nat.succ_mul _ _).symm
      _ ≤ count * round.width := Nat.mul_le_mul_right _ this
      _ = round.words := by rw [whole, Nat.mul_comm]
  · obtain ⟨round, inside, shared, rfl, -⟩ := joint
    change 0 < Round.widthAt rounds round.interval
    rw [widths round inside]
    exact (cells round inside shared).1
  · obtain ⟨round, inside, shared, rfl, -⟩ := joint
    change _ = 4 * Round.widthAt rounds round.interval ∧ ∃ value, _ = some
      (4 * (entry.1 / 4 / Round.widthAt rounds round.interval * Round.widthAt rounds round.interval), value)
    rw [widths round inside]
    exact round.accesses_sound (hold g lds) (laid round inside) (celled round inside) shared event found
  · have := each round member
    unfold Round.ok at this
    simp only [Bool.and_eq_true] at this
    exact this.2.1
  · have here := List.all_eq_true.mp rest event member
    rw [below, Bool.false_or] at here
    refine lds_event_safe_of (envs := fun i => historyEnv launch g i (lds g)) size
      (fun interval free _ _ j entry stored => ?_) (hold g (lds g)) i here
    obtain ⟨round, inside, rfl⟩ := outside stored
    simp only [List.contains_eq_mem, decide_eq_false_iff_not] at free
    exact (free (List.mem_map_of_mem inside)).elim

/-- One interval that stores every word, as `Checked` describes it. -/
theorem Checked.HistoryFacts.ldsHistories {Group : Type} {layout : Layout} {launch : Launch Group waves} {access : Access}
    (facts : HistoryFacts layout G events launch access) :
    LdsHistories ⟨fun _ _ => False, fun _ => 1⟩ (Checked.places G waves events) G events launch access where
  words := facts.words
  owner g lds interval _ := facts.owner g lds interval
  listed _ _ _ _ joint := joint.elim
  covered _ _ _ _ joint := joint.elim
  whole _ _ joint := joint.elim
  positive _ _ joint := joint.elim
  accesses _ _ _ _ _ joint := joint.elim
  once := facts.once
  safe := facts.safe
  hold := facts.hold

end AMDGPU.Symbolic
