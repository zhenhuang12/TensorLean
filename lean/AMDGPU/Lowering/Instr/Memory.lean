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
    (rest : Wave) (none : ∀ space, op.stores space = []) {result : Completion}
    (allowed : m.Allows g op result) :
    (m.complete g i op rest result).global = m.global ∧
      (m.complete g i op rest result).lds = m.lds := by
  have order space : result.order space = [] :=
    List.perm_nil.mp ((allowed.order space).trans (.of_eq (none space)))
  simp [Machine.complete, Machine.setWave, order, writes_nil]

theorem append_byte (three two one zero : BitVec 8) (k bit : Nat) (bound : k < 4) (inside : bit < 8) :
    (three ++ two ++ one ++ zero).getLsbD (8 * k + bit) =
      (if k = 0 then zero else if k = 1 then one else if k = 2 then two else three).getLsbD bit := by
  rw [BitVec.getLsbD_append, BitVec.getLsbD_append, BitVec.getLsbD_append]
  obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  · simp [inside]
  · simp [inside]
  · have : 16 + bit - 8 = 8 + bit := by omega
    simp [inside, this, show ¬16 + bit < 8 by omega]
  · have first : 24 + bit - 8 = 16 + bit := by omega
    have second : 16 + bit - 8 = 8 + bit := by omega
    simp [first, second, show ¬24 + bit < 8 by omega, show ¬16 + bit < 8 by omega]

theorem wordByte_read (memory : Memory) (address k : Nat) (bound : k < 4) :
    wordByte (memory.read address) k = memory (address + k) := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit inside
  simp only [wordByte, BitVec.getLsbD_extractLsb', inside, decide_true, Bool.true_and]
  refine (append_byte _ _ _ _ k bit bound inside).trans ?_
  obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  all_goals rfl

omit [DecidableEq Group] in
/-- A word read from allowed views is a loaded word. -/
theorem loadedWord_read (m : Machine Group waves) (g : Group) (cache : Cache) (space : Space)
    (view : Memory) (visible : ∀ byte, m.Visible g cache space byte (view byte)) (address : Nat) :
    LoadedWord m g cache space address (view.read address) := by
  refine ⟨fun k bound => ?_, fun only => ?_⟩
  · rw [wordByte_read _ _ _ bound]
    exact visible _
  · have byte k (bound : k < 4) := only k bound _ (visible (address + k))
    simp only [Memory.read, byte 3 (by omega), byte 2 (by omega), byte 1 (by omega)]
    rw [show view address = _ from byte 0 (by omega)]
    rfl

/-- Pairing the results of an indexed map with their index again. -/
theorem zipIdx_map_zipIdx {α β γ : Type} (list : List α) (f : α × Nat → β) (h : β × Nat → γ) :
    ((list.zipIdx.map f).zipIdx.map h) = list.zipIdx.map fun entry => h (f entry, entry.2) := by
  apply List.ext_getElem <;> simp

theorem vload_lands (m : Machine Group waves) (g : Group) (i : Fin waves) (rest : Wave)
    (space : Space) (dst : Nat) (mask : Lanes Bool) (addresses : List (Lanes (Option Nat)))
    (address : Nat → Fin 64 → Option Nat)
    (same : ∀ word (bound : word < addresses.length) lane, addresses[word][lane] = address word lane) :
    LoadLands m g i (.vload space dst mask addresses) rest space dst addresses.length
      (fun lane => mask[lane]) address := by
  intro result allowed
  let values := addresses.zipIdx.map fun entry =>
    Vector.ofFn fun lane => (entry.1[lane].map (result.views entry.2 lane).read).getD 0
  have writes : (Pending.vload space dst mask addresses).loaded result.views =
      (values.zipIdx 0).map fun entry => .v (dst + entry.2) mask entry.1 :=
    (zipIdx_map_zipIdx addresses _ fun entry => RegWrite.v (dst + entry.2) mask entry.1).symm
  obtain ⟨inside, outside, sgpr⟩ := setAll_words dst mask values 0 rest.regs
  have length : values.length = addresses.length := by simp [values]
  refine ⟨fun word bound lane => ?_, ⟨fun index away => ?_, fun index _ => ?_⟩,
    complete_no_stores m g i _ rest (fun _ => rfl) allowed⟩
  · have value := inside word (by omega)
    have entry : values[word]'(by omega) = Vector.ofFn fun lane =>
        (addresses[word][lane].map (result.views word lane).read).getD 0 := by simp [values]
    have wave := complete_wave m g i (.vload space dst mask addresses) rest result
    simp only [Nat.add_zero, entry] at value
    simp only [wave, writes, value, mergeLanes, Fin.getElem_fin, Vector.getElem_ofFn]
    have place := same word bound lane
    simp only [Fin.getElem_fin] at place
    rw [place]
    split
    · cases address word lane with
      | none => rfl
      | some place => exact loadedWord_read m g .vector space _ (allowed.views word lane) place
    · rfl
  · rw [complete_wave, writes]
    refine outside index ?_
    simp only [List.mem_map, List.mem_range, not_exists, not_and] at away
    have := away (index - dst)
    omega
  · rw [complete_wave, writes]
    exact congrFun sgpr index

theorem load_global_expected : LoadGlobalExpected Group waves := by
  intro r buffer count dst addr resource offset next valid
  let address (word : Nat) (lane : Fin 64) :=
    buffer.address? ((r.vgpr addr)[lane].toNat + offset + 4 * word)
  let addresses := (List.range count).map fun word => Vector.ofFn (address word)
  refine ⟨.vload .global dst r.exec addresses, by simp only [Instr.effect, valid]; rfl,
    fun m g i rest => ?_⟩
  have lands := vload_lands m g i rest .global dst r.exec addresses address
    (fun word bound lane => by simp [addresses])
  rwa [show addresses.length = count by simp [addresses]] at lands

theorem load_shared_expected : LoadSharedExpected Group waves := by
  intro r dst addr offset next
  exact ⟨_, rfl, fun m g i rest => vload_lands m g i rest .lds dst r.exec [_] _
    fun word bound lane => by
      obtain rfl : word = 0 := by simpa using bound
      simp⟩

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
  refine ⟨_, rfl, fun m g i rest result allowed => ?_⟩
  let addresses := (List.range count).map fun k => (r.pair base).toNat + offset + 4 * k
  let values := addresses.zipIdx.map fun entry => (result.views entry.2 0).read entry.1
  obtain ⟨inside, outside, vgpr⟩ := setAll_scalars dst values 0 rest.regs
  have length : values.length = count := by simp [values, addresses]
  have writes : (Pending.sload dst addresses).loaded result.views =
      (values.zipIdx 0).map fun entry => .s (dst + entry.2) entry.1 :=
    (zipIdx_map_zipIdx addresses _ fun entry => RegWrite.s (dst + entry.2) entry.1).symm
  refine ⟨fun word bound => ?_, ⟨fun index _ => ?_, fun index away => ?_⟩,
    complete_no_stores m g i _ rest (fun _ => rfl) allowed⟩
  · rw [complete_wave, writes]
    have value := inside word (by omega)
    simp only [Nat.add_zero] at value
    simp only [value]
    simpa [values, addresses] using loadedWord_read m g .scalar .global _ (allowed.views word 0) _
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
    (rest : Wave) (result : Completion) :
    (m.complete g i op rest result).global = m.global.writes (result.order .global) := rfl

theorem complete_lds (m : Machine Group waves) (g : Group) (i : Fin waves) (op : Pending)
    (rest : Wave) (result : Completion) : (m.complete g i op rest result).lds =
      Function.update m.lds g ((m.lds g).writes (result.order .lds)) := rfl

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
    fun m g i rest result allowed => ⟨?_, ?_, ?_⟩⟩
  · rw [complete_global]
    exact stores_land m.global _ stores address _
      (fun entry => (allowed.order .global).mem_iff.trans (entries entry)) apart
  · rw [complete_lds, List.perm_nil.mp (allowed.order .lds)]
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
  refine ⟨.store .lds list, rfl, fun m g i rest result allowed => ⟨?_, fun h other => ?_, ?_, ?_⟩⟩
  · rw [complete_lds, Function.update_self]
    exact stores_land (m.lds g) _ stores address value
      (fun entry => (allowed.order .lds).mem_iff.trans (entries entry)) apart
  · rw [complete_lds, Function.update_of_ne other]
  · rw [complete_global, List.perm_nil.mp (allowed.order .global)]
    rfl
  · rw [complete_wave]
    rfl

end AMDGPU.Lowering
