import AMDGPU.Lowering.Instr.MemorySpec
import AMDGPU.Lowering.Instr.Sync

namespace AMDGPU.Lowering

variable {Group : Type} [DecidableEq Group] {waves : Nat}

/-! ### Loads -/

/-- Writing one value per register, from register `dst + start` on. -/
theorem setAll_words (dst : Nat) (mask : Lanes Bool) (values : List (Lanes Word)) :
    ∀ (start : Nat) (r : Regs),
      let r' := r.setAll ((values.zipIdx start).map fun entry => .v (dst + entry.2) mask entry.1)
      (∀ word (bound : word < values.length), r'.vgpr (dst + start + word) =
        mergeLanes mask values[word] (r.vgpr (dst + start + word))) ∧
      (∀ index : Nat, index < dst + start ∨ dst + start + values.length ≤ index →
        r'.vgpr index = r.vgpr index) ∧
      r'.sgpr = r.sgpr := by
  induction values with
  | nil => exact fun _ _ => ⟨fun _ bound => absurd bound (Nat.not_lt_zero _), fun _ _ => rfl, rfl⟩
  | cons value values ih =>
    intro start r
    obtain ⟨inside, outside, sgpr⟩ := ih (start + 1) (r.set (.v (dst + start) mask value))
    simp only [List.zipIdx_cons, List.map_cons, setAll_cons]
    refine ⟨fun word bound => ?_, fun index away => ?_, sgpr⟩
    · cases word with
      | zero =>
        have kept := outside (dst + start) (by omega)
        exact kept.trans (by simp)
      | succ word =>
        have position : dst + start + (word + 1) = dst + (start + 1) + word := by omega
        have fresh : dst + (start + 1) + word ≠ dst + start := by omega
        rw [position, inside word (by simpa using bound), vgpr_set_v, ite_eq_right fresh]
        rfl
    · simp only [List.length_cons] at away
      have fresh : index ≠ dst + start := by omega
      rw [outside index (by omega), vgpr_set_v, ite_eq_right fresh]

theorem writes_nil (memory : Memory) : memory.writes [] = memory := rfl

theorem complete_no_stores (m : Machine Group waves) (g : Group) (i : Fin waves) (op : Pending)
    (rest : Wave) (none : ∀ space, op.stores space = []) :
    (m.complete g i op rest).global = m.global ∧ (m.complete g i op rest).lds = m.lds := by
  simp [Machine.complete, Machine.setWave, none, writes_nil]

theorem vload_lands (m : Machine Group waves) (g : Group) (i : Fin waves) (rest : Wave)
    (space : Space) (dst : Nat) (mask : Lanes Bool) (addresses : List (Lanes (Option Nat))) :
    LoadLands m g i (.vload space dst mask addresses) rest space dst addresses.length
      (fun lane => mask[lane]) fun word lane => (addresses[word]?.map (·[lane])).join := by
  let values := addresses.map fun lanes =>
    lanes.map fun address => (address.map (m.memory g space).read).getD 0
  have writes : (Pending.vload space dst mask addresses).regWrites (m.memory g) =
      (values.zipIdx 0).map fun entry => .v (dst + entry.2) mask entry.1 := by
    simp only [Pending.regWrites, values, List.zipIdx_map, List.map_map]
    rfl
  obtain ⟨inside, outside, sgpr⟩ := setAll_words dst mask values 0 rest.regs
  have length : values.length = addresses.length := by simp [values]
  refine ⟨fun word bound lane => ?_, ⟨fun index away => ?_, fun index _ => ?_⟩,
    complete_no_stores m g i _ rest fun _ => rfl⟩
  · rw [complete_wave, writes]
    have value := inside word (by omega)
    simp only [Nat.add_zero] at value
    simp only [value]
    simp [values, List.getElem?_eq_getElem bound]
  · rw [complete_wave, writes]
    refine outside index ?_
    simp only [List.mem_map, List.mem_range, not_exists, not_and] at away
    have := away (index - dst)
    omega
  · rw [complete_wave, writes]
    exact congrFun sgpr index

theorem load_global_expected : LoadGlobalExpected Group waves := by
  intro r buffer count dst addr resource offset next valid
  refine ⟨_, by simp only [Instr.effect, valid]; rfl, fun m g i rest => ?_⟩
  obtain ⟨values, keeps, memory⟩ := vload_lands m g i rest .global dst r.exec
    ((List.range count).map fun k =>
      Vector.ofFn fun lane => buffer.address? ((r.vgpr addr)[lane].toNat + offset + 4 * k))
  simp only [List.length_map, List.length_range] at values keeps
  refine ⟨fun word bound lane => ?_, keeps, memory⟩
  rw [values word bound lane]
  simp [bound]

theorem load_shared_expected : LoadSharedExpected Group waves := by
  intro r dst addr offset next
  refine ⟨_, rfl, fun m g i rest => ?_⟩
  obtain ⟨values, keeps, memory⟩ := vload_lands m g i rest .lds dst r.exec
    [Vector.ofFn fun lane => some ((r.vgpr addr)[lane].toNat + offset)]
  refine ⟨fun word bound lane => ?_, keeps, memory⟩
  rw [values word bound lane]
  obtain rfl : word = 0 := by omega
  simp

/-- Writing one word per SGPR, from register `dst + start` on. -/
theorem setAll_scalars (dst : Nat) (values : List Word) :
    ∀ (start : Nat) (r : Regs),
      let r' := r.setAll ((values.zipIdx start).map fun entry => .s (dst + entry.2) entry.1)
      (∀ word (bound : word < values.length), r'.sgpr (dst + start + word) = values[word]) ∧
      (∀ index : Nat, index < dst + start ∨ dst + start + values.length ≤ index →
        r'.sgpr index = r.sgpr index) ∧
      r'.vgpr = r.vgpr := by
  induction values with
  | nil => exact fun _ _ => ⟨fun _ bound => absurd bound (Nat.not_lt_zero _), fun _ _ => rfl, rfl⟩
  | cons value values ih =>
    intro start r
    obtain ⟨inside, outside, vgpr⟩ := ih (start + 1) (r.set (.s (dst + start) value))
    simp only [List.zipIdx_cons, List.map_cons, setAll_cons]
    refine ⟨fun word bound => ?_, fun index away => ?_, vgpr⟩
    · cases word with
      | zero =>
        have kept := outside (dst + start) (by omega)
        exact kept.trans (by simp)
      | succ word =>
        have position : dst + start + (word + 1) = dst + (start + 1) + word := by omega
        rw [position, inside word (by simpa using bound)]
        rfl
    · simp only [List.length_cons] at away
      have fresh : index ≠ dst + start := by omega
      rw [outside index (by omega), sgpr_set_s, ite_eq_right fresh]

theorem load_param_expected : LoadParamExpected Group waves := by
  intro r count dst base offset next
  refine ⟨_, rfl, fun m g i rest => ?_⟩
  let values := (List.range count).map fun word =>
    m.global.read ((r.pair base).toNat + offset + 4 * word)
  obtain ⟨inside, outside, vgpr⟩ := setAll_scalars dst values 0 rest.regs
  have length : values.length = count := by simp [values]
  have writes : (Pending.sload dst ((List.range count).map fun k =>
        (r.pair base).toNat + offset + 4 * k)).regWrites (m.memory g) =
      (values.zipIdx 0).map fun entry => .s (dst + entry.2) entry.1 := by
    simp only [Pending.regWrites, values, List.zipIdx_map, List.map_map]
    rfl
  refine ⟨fun word bound => ?_, ⟨fun index _ => ?_, fun index away => ?_⟩,
    complete_no_stores m g i _ rest fun _ => rfl⟩
  · rw [complete_wave, writes]
    have value := inside word (by omega)
    simp only [Nat.add_zero] at value
    simp only [value]
    simp [values]
  · rw [complete_wave, writes]
    exact congrFun vgpr index
  · rw [complete_wave, writes]
    refine outside index ?_
    simp only [List.mem_map, List.mem_range, not_exists, not_and] at away
    have := away (index - dst)
    omega

/-! ### Stores -/

def Covers (entry : Nat × Word) (byte : Nat) : Prop := entry.1 ≤ byte ∧ byte < entry.1 + 4

theorem writes_outside (list : List (Nat × Word)) (byte : Nat) :
    ∀ memory : Memory, (∀ entry ∈ list, ¬Covers entry byte) →
      memory.writes list byte = memory byte := by
  induction list with
  | nil => exact fun _ _ => rfl
  | cons entry list ih =>
    intro memory away
    have first : ¬(entry.1 ≤ byte ∧ byte < entry.1 + 4) := away entry (by simp)
    exact (ih (memory.write entry.1 entry.2) fun other member =>
      away other (List.mem_cons_of_mem _ member)).trans (ite_eq_right first)

/-- A byte that only one entry covers gets that entry's byte. -/
theorem writes_inside (list : List (Nat × Word)) (entry : Nat × Word) (byte : Nat)
    (covers : Covers entry byte) :
    ∀ memory : Memory, entry ∈ list → (∀ other ∈ list, Covers other byte → other = entry) →
      memory.writes list byte = wordByte entry.2 (byte - entry.1) := by
  induction list with
  | nil => exact fun _ member => absurd member (by simp)
  | cons first list ih =>
    intro memory member unique
    have tail : ∀ other ∈ list, Covers other byte → other = entry := fun other inside =>
      unique other (List.mem_cons_of_mem _ inside)
    by_cases later : entry ∈ list
    · exact ih (memory.write first.1 first.2) later tail
    · obtain rfl : entry = first := by simpa [later] using member
      have away : ∀ other ∈ list, ¬Covers other byte := fun other inside covered =>
        later (tail other inside covered ▸ inside)
      exact (writes_outside list byte _ away).trans (ite_eq_left covers)

theorem read_bytes (memory : Memory) (address : Nat) (value : Word)
    (bytes : ∀ k < 4, memory (address + k) = wordByte value k) : memory.read address = value := by
  have zero := bytes 0 (by omega)
  rw [Nat.add_zero] at zero
  rw [Memory.read, bytes 3 (by omega), bytes 2 (by omega), bytes 1 (by omega), zero]
  apply BitVec.eq_of_getLsbD_eq
  intro bit bound
  simp only [wordByte, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  split
  · simp_all
  · split
    · rename_i low high
      simp only [high, decide_true, Bool.true_and]
      congr 1
      omega
    · split
      · rename_i high
        simp only [high, decide_true, Bool.true_and]
        congr 1
        omega
      · have : bit - 8 - 8 - 8 < 8 := by omega
        simp only [this, decide_true, Bool.true_and]
        congr 1
        omega

/-- Stores of separate words land. -/
theorem stores_land {Index : Type} (memory : Memory) (list : List (Nat × Word))
    (stores : Index → Prop) (address : Index → Nat) (value : Index → Word)
    (entries : ∀ entry, entry ∈ list ↔ ∃ index, stores index ∧ (address index, value index) = entry)
    (apart : WordsApart stores address) :
    StoreLands memory (memory.writes list) stores address value := by
  refine ⟨fun index stored => read_bytes _ _ _ fun k bound => ?_, fun byte away => ?_⟩
  · have covers : Covers (address index, value index) (address index + k) := by
      constructor <;> simp only <;> omega
    rw [writes_inside list _ _ covers memory ((entries _).mpr ⟨index, stored, rfl⟩)]
    · simp
    · intro other member covered
      obtain ⟨index', stored', rfl⟩ := (entries other).mp member
      by_cases same : index = index'
      · rw [same]
      · have := apart index index' stored stored' same
        simp only [Covers] at covered
        omega
  · refine writes_outside list byte memory fun entry member covered => ?_
    obtain ⟨index, stored, rfl⟩ := (entries entry).mp member
    have := away index stored
    simp only [Covers] at covered
    omega

theorem complete_global (m : Machine Group waves) (g : Group) (i : Fin waves) (op : Pending)
    (rest : Wave) : (m.complete g i op rest).global = m.global.writes (op.stores .global) := rfl

theorem complete_lds (m : Machine Group waves) (g : Group) (i : Fin waves) (op : Pending)
    (rest : Wave) : (m.complete g i op rest).lds =
      Function.update m.lds g ((m.lds g).writes (op.stores .lds)) := rfl

theorem store_global_expected : StoreGlobalExpected Group waves := by
  intro r buffer src addr resource offset next valid distance stores address apart
  let list := (List.finRange 64).filterMap fun lane =>
    if r.exec[lane] then
      (buffer.address? ((r.vgpr addr)[lane].toNat + offset)).map (·, (r.vgpr src)[lane])
    else none
  have entries : ∀ entry, entry ∈ list ↔
      ∃ lane, stores lane ∧ (address lane, (r.vgpr src)[lane]) = entry := by
    intro entry
    simp only [list, List.mem_filterMap, List.mem_finRange, true_and]
    refine exists_congr fun lane => ?_
    simp only [stores, address, distance, Buffer.address?]
    generalize (r.vgpr addr)[lane].toNat + offset = place
    generalize (r.vgpr src)[lane] = word
    cases r.exec[lane] <;> by_cases inside : place < buffer.records <;> simp [inside]
  refine ⟨.store .global list, by simp only [Instr.effect, valid]; rfl,
    fun m g i rest => ⟨?_, ?_, ?_⟩⟩
  · rw [complete_global]
    exact stores_land m.global list stores address _ entries apart
  · rw [complete_lds]
    exact Function.update_eq_self g m.lds
  · rw [complete_wave]
    rfl

theorem store_shared_expected : StoreSharedExpected Group waves := by
  intro r addr data offset next stores address apart
  let list := (List.finRange 64).flatMap fun lane =>
    let place := (r.vgpr addr)[lane].toNat + offset
    if r.exec[lane] then
      [(place, (r.vgpr data)[lane]), (place + 4, (r.vgpr (data + 1))[lane])]
    else []
  let value (word : Fin 64 × Fin 2) := (r.vgpr (data + word.2.val))[word.1]
  have entries : ∀ entry, entry ∈ list ↔ ∃ word, stores word ∧ (address word, value word) = entry := by
    intro entry
    simp only [list, List.mem_flatMap, List.mem_finRange, true_and, Prod.exists]
    refine exists_congr fun lane => ?_
    simp only [stores, address, value, Fin.exists_fin_two, Fin.val_zero, Fin.val_one, Nat.mul_zero,
      Nat.mul_one, Nat.add_zero]
    generalize (r.vgpr addr)[lane].toNat + offset = place
    generalize (r.vgpr data)[lane] = low
    generalize (r.vgpr (data + 1))[lane] = high
    cases r.exec[lane] <;> simp [eq_comm]
  refine ⟨.store .lds list, rfl, fun m g i rest => ⟨?_, fun h other => ?_, ?_, ?_⟩⟩
  · rw [complete_lds, Function.update_self]
    exact stores_land (m.lds g) list stores address value entries apart
  · rw [complete_lds, Function.update_of_ne other]
  · rw [complete_global]
    rfl
  · rw [complete_wave]
    rfl

end AMDGPU.Lowering
