import AMDGPU.Lowering.Instr.MemoryRowsSpec
import AMDGPU.Lowering.Instr.Memory
import AMDGPU.Reconstruct.Coherence
import AMDGPU.Lowering.Instr.Move
import AMDGPU.Lowering.Instr.WarpWords
import AMDGPU.Lowering.Instr.ArithmeticRows

/-! Proofs for the PTX memory rows. -/

namespace AMDGPU.Lowering.Rows

variable {Group : Type} [DecidableEq Group] {waves : Nat}

theorem locate_expected : LocateExpected := by
  intro r addr base offset distance extra lane
  refine ⟨⟨_, rfl, rfl, rfl, ?_⟩, ⟨_, rfl, rfl, rfl, ?_⟩, ⟨_, rfl, rfl, rfl, ?_⟩, fun resource buffer valid => ?_⟩
  · simp [Location.address]
  · simp only [Location.address, Fin.getElem_fin, Vector.getElem_map, Vector.getElem_ofFn, Option.all_none,
      ite_true, Nat.zero_add, Option.some.injEq, Nat.add_right_cancel_iff, BitVec.toNat_add, BitVec.toNat_ofInt]
    omega
  · simp only [Location.address, Fin.getElem_fin, Vector.getElem_map, Vector.getElem_ofFn, Option.all_none,
      ite_true, Nat.zero_add, Option.some.injEq, Nat.add_right_cancel_iff, BitVec.toNat_add, BitVec.toNat_ofInt,
      BitVec.toNat_setWidth]
    omega
  · simp only [Regs.locate, valid, Option.map_some, Option.some.injEq, exists_eq_left']
    refine ⟨trivial, trivial, ?_⟩
    simp [Location.address]

theorem load_words_expected : LoadWordsExpected Group waves := by
  intro r address location queue count dst next located queued
  let addresses := (List.range count).map fun word => location.address (4 * word)
  refine ⟨.vload location.space dst r.exec addresses,
    by simp only [Instr.effect, located, Location.issue, queued]; rfl, fun m g i rest => ?_⟩
  have lands := vload_lands m g i rest location.space dst r.exec addresses
    (fun word lane => (location.address (4 * word))[lane]) (fun word bound lane => by simp [addresses])
  rwa [show addresses.length = count by simp [addresses]] at lands

theorem narrow_value (short signed : Bool) (bits old : Word) :
    (if signed then ((NarrowLoad.mk short signed .word).value bits old).toInt
      else ((NarrowLoad.mk short signed .word).value bits old).toNat) =
      lowInteger signed (if short then 2 else 1) bits := by
  have byte := BitVec.toInt_signExtend_of_le (show 8 ≤ 32 by omega) (x := bits.extractLsb' 0 8)
  have half := BitVec.toInt_signExtend_of_le (show 16 ≤ 32 by omega) (x := bits.extractLsb' 0 16)
  rw [BitVec.toInt_eq_toNat_cond (bits.extractLsb' 0 8)] at byte
  rw [BitVec.toInt_eq_toNat_cond (bits.extractLsb' 0 16)] at half
  cases short <;> cases signed <;>
    simp only [NarrowLoad.value, lowInteger, Bool.false_eq_true, ite_true, ite_false, false_and, true_and,
      byte, half, BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
  · omega
  · split_ifs <;> omega
  · omega
  · split_ifs <;> omega

theorem load_narrow_expected : LoadNarrowExpected Group waves := by
  intro r address location queue short signed dst next located queued size
  let form : NarrowLoad := ⟨short, signed, .word⟩
  let op : Pending := .nload location.space form dst r.exec (location.address 0) (Vector.replicate 64 0)
  refine ⟨op, by simp only [Instr.effect, located, Location.issue, queued]; rfl,
    fun m g i rest result allowed => ⟨fun lane => ?_, ⟨fun index outside => ?_, fun _ _ => ?_⟩,
      complete_no_stores m g i op rest (fun _ => rfl) allowed⟩⟩
  · have value : (((m.complete g i op rest result).wave g i).regs.vgpr dst)[lane] =
        if r.exec[lane] then form.value (((location.address 0)[lane].map (result.views 0 lane).read).getD 0) 0
        else (rest.regs.vgpr dst)[lane] := by
      rw [complete_wave]
      change ((rest.regs.set (.v dst r.exec (Vector.ofFn fun lane =>
        form.value (((location.address 0)[lane].map (result.views 0 lane).read).getD 0)
          (Vector.replicate 64 (0 : Word))[lane]))).vgpr dst)[lane] = _
      simp
    simp only [value]
    cases r.exec[lane] with
    | false => simp only [Bool.false_eq_true, ite_false]
    | true =>
      simp only [ite_true]
      cases (location.address 0)[lane] with
      | none => cases short <;> cases signed <;> rfl
      | some place =>
        refine ⟨(result.views 0 lane).read place, narrow_value short signed _ _, fun k small => ?_⟩
        have bound : k < 4 := by
          simp only [size] at small
          split_ifs at small <;> omega
        rw [Memory.wordByte_read _ _ _ bound]
        have visible := allowed.views nofun 0 lane (place + k)
        exact ⟨visible, fun only => only _ visible⟩
  · rw [complete_wave]
    change (rest.regs.set (.v dst r.exec _)).vgpr index = _
    rw [vgpr_set_v, ite_eq_right (by simpa using outside)]
  · rw [complete_wave]
    rfl

/-! ### Stores -/

theorem put_outside (size : Nat) (list : List (Nat × Word)) (byte : Nat) (memory : Memory)
    (away : ∀ entry ∈ list, ¬(entry.1 ≤ byte ∧ byte < entry.1 + size)) :
    memory.put size list byte = memory byte := by
  induction list generalizing memory with
  | nil => rfl
  | cons entry list step =>
    exact (step _ fun other member => away other (List.mem_cons_of_mem _ member)).trans
      (ite_eq_right (away entry List.mem_cons_self))

theorem put_inside (size : Nat) (list : List (Nat × Word)) (entry : Nat × Word) (byte : Nat)
    (covers : entry.1 ≤ byte ∧ byte < entry.1 + size) (memory : Memory) (member : entry ∈ list)
    (unique : ∀ other ∈ list, (other.1 ≤ byte ∧ byte < other.1 + size) → other = entry) :
    memory.put size list byte = wordByte entry.2 (byte - entry.1) := by
  induction list generalizing memory with
  | nil => cases member
  | cons first list step =>
    have tail : ∀ other ∈ list, (other.1 ≤ byte ∧ byte < other.1 + size) → other = entry :=
      fun other inside => unique other (List.mem_cons_of_mem _ inside)
    by_cases later : entry ∈ list
    · exact step _ later tail
    · obtain rfl : entry = first := by simpa [later] using member
      have away : ∀ other ∈ list, ¬(other.1 ≤ byte ∧ byte < other.1 + size) := fun other inside covered =>
        later (tail other inside covered ▸ inside)
      exact (put_outside size list byte _ away).trans (ite_eq_left covers)

theorem bytes_land {Index : Type} (size : Nat) (memory : Memory) (list : List (Nat × Word))
    (stores : Index → Prop) (address : Index → Nat) (value : Index → Word)
    (entries : ∀ entry, entry ∈ list ↔ ∃ index, stores index ∧ (address index, value index) = entry)
    (apart : BytesApart size stores address) :
    BytesLand size memory (memory.put size list) stores address value := by
  refine ⟨fun index stored k small => ?_, fun byte away => ?_⟩
  · rw [put_inside size list (address index, value index) _ ⟨by simp, by simp [small]⟩ memory
      ((entries _).mpr ⟨index, stored, rfl⟩)]
    · simp
    · intro other member covered
      obtain ⟨index', stored', rfl⟩ := (entries other).mp member
      by_cases same : index = index'
      · rw [same]
      · have := apart index index' stored stored' same
        simp only at covered
        omega
  · refine put_outside size list byte memory fun entry member covered => ?_
    obtain ⟨index, stored, rfl⟩ := (entries entry).mp member
    have := away index stored
    simp only at covered
    omega

theorem complete_memory (m : Machine Group waves) (g : Group) (i : Fin waves) (op : Pending) (rest : Wave)
    (result : Completion) (plain : op.isAtomic = false) (space : Space) :
    (m.complete g i op rest result).memory g space = op.land (m.memory g space) (result.order space) := by
  cases space with
  | global => simp only [Machine.complete, Machine.memory, Machine.setWave, Machine.found, plain, Bool.cond_false]
  | lds => exact Function.update_self ..

/-- The same for every operation, on the memory that it finds. -/
theorem complete_found (m : Machine Group waves) (g : Group) (i : Fin waves) (op : Pending) (rest : Wave)
    (result : Completion) (space : Space) :
    (m.complete g i op rest result).memory g space = op.land (m.found g op result space) (result.order space) := by
  cases space with
  | global => rfl
  | lds => exact Function.update_self ..

theorem complete_only (m : Machine Group waves) (g : Group) (i : Fin waves) (op : Pending) (rest : Wave)
    (result : Completion) (allowed : m.Allows g op result) (space : Space)
    (none : ∀ other, other ≠ space → op.written other = []) (same : ∀ memory, op.land memory [] = memory) :
    (∀ other, other ≠ space → (m.complete g i op rest result).memory g other = m.memory g other) ∧
      ∀ h, h ≠ g → (m.complete g i op rest result).lds h = m.lds h := by
  refine ⟨fun other apart => ?_, fun h other => Function.update_of_ne other ..⟩
  cases other with
  | lds =>
    rw [complete_found, List.perm_nil.mp ((allowed.order .lds).trans (.of_eq (Pending.arrived_nil (none .lds apart) _))), same]
    rfl
  | global =>
    exact funext fun byte => allowed.kept fun ⟨_, member, _⟩ => by simp [none .global apart] at member

/-- The words that a store has, by lane and position. -/
theorem store_words_entries {r : Regs} {address : Address} {location : Location} {queue : Queue} (count src next : Nat)
    (located : r.locate address = some location) (queued : location.queue = some queue) :
    ∃ list, (Instr.store count src address).effect r next = .memory queue (.store location.space list count) ∧
      ∀ entry, entry ∈ list ↔ ∃ index : Fin 64 × Fin count,
        (r.exec[index.1] = true ∧ ((location.address (4 * index.2.val))[index.1]).isSome) ∧
        (((location.address (4 * index.2.val))[index.1]).getD 0, (r.vgpr (src + index.2.val))[index.1]) = entry := by
  let list := (List.finRange 64).flatMap fun lane =>
    if r.exec[lane] then (List.range count).filterMap fun k =>
      (location.address (4 * k))[lane].map (·, (r.block src count k)[lane])
    else []
  refine ⟨list, by simp only [Instr.effect, located, Location.issue, queued]; rfl, fun entry => ?_⟩
  simp only [list, List.mem_flatMap, List.mem_finRange, true_and, Prod.exists]
  refine exists_congr fun lane => ?_
  cases active : r.exec[lane] with
  | false =>
    simp only [Bool.false_eq_true, ite_false, List.not_mem_nil, false_iff]
    rintro ⟨k, ⟨on, _⟩, _⟩
    exact Bool.false_ne_true (active.symm.trans on)
  | true =>
    simp only [ite_true, List.mem_filterMap, List.mem_range, active, true_and]
    constructor
    · rintro ⟨k, small, value⟩
      obtain ⟨found, here, same⟩ := Option.map_eq_some_iff.mp value
      refine ⟨⟨k, small⟩, by simp only [here, Option.isSome_some], ?_⟩
      rw [← same]
      simp only [here, Option.getD_some, Regs.block, small, ite_true]
    · rintro ⟨k, some_, same⟩
      obtain ⟨found, here⟩ := Option.isSome_iff_exists.mp some_
      refine ⟨k, k.isLt, ?_⟩
      rw [← same]
      simp only [here, Option.getD_some, Option.map_some, Regs.block, k.isLt, ite_true]

theorem store_words_expected : StoreWordsExpected Group waves := by
  intro r address location queue count src next located queued place stores target apart
  obtain ⟨list, effect, entries⟩ := store_words_entries count src next located queued
  let op : Pending := .store location.space list count
  refine ⟨op, effect, fun m g i rest result allowed => ?_⟩
  have written : op.written location.space = list := ite_eq_left rfl
  obtain ⟨others, groups⟩ := complete_only m g i op rest result allowed location.space
    (fun other apart => ite_eq_right (Ne.symm apart)) fun _ => rfl
  refine ⟨?_, others, groups, by rw [complete_wave]; rfl⟩
  rw [complete_memory _ _ _ _ _ _ rfl]
  exact bytes_land 4 _ (result.order location.space) stores target _ (fun entry =>
    ((allowed.order location.space).mem_iff.trans (by change _ ∈ op.written _ ↔ _; rw [written])).trans (entries entry)) apart

theorem store_narrow_entries {r : Regs} {address : Address} {location : Location} {queue : Queue} (short : Bool) (src next : Nat)
    (located : r.locate address = some location) (queued : location.queue = some queue) :
    ∃ list, (Instr.narrowStore short false src address).effect r next = .memory queue (.nstore location.space short list) ∧
      ∀ entry, entry ∈ list ↔ ∃ lane : Fin 64, (r.exec[lane] = true ∧ (location.address 0)[lane].isSome) ∧
        ((location.address 0)[lane].getD 0, (r.vgpr src)[lane]) = entry := by
  let list := (List.finRange 64).filterMap fun lane =>
    if r.exec[lane] then (location.address 0)[lane].map (·, (r.vgpr src)[lane] >>> 0) else none
  refine ⟨list, by simp only [Instr.effect, located, Location.issue, queued]; rfl, fun entry => ?_⟩
  simp only [list, List.mem_filterMap, List.mem_finRange, true_and]
  refine exists_congr fun lane => ?_
  simp only [BitVec.ushiftRight_zero]
  cases r.exec[lane] <;> cases (location.address 0)[lane] <;> simp

theorem store_narrow_expected : StoreNarrowExpected Group waves := by
  intro r address location queue short src next located queued size stores target apart
  obtain ⟨list, effect, entries⟩ := store_narrow_entries short src next located queued
  let op : Pending := .nstore location.space short list
  refine ⟨op, effect, fun m g i rest result allowed => ?_⟩
  have written : op.written location.space = list := ite_eq_left rfl
  obtain ⟨others, groups⟩ := complete_only m g i op rest result allowed location.space
    (fun other apart => ite_eq_right (Ne.symm apart)) fun _ => rfl
  refine ⟨?_, others, groups, by rw [complete_wave]; rfl⟩
  rw [complete_memory _ _ _ _ _ _ rfl]
  exact bytes_land size _ (result.order location.space) stores target _ (fun entry =>
    ((allowed.order location.space).mem_iff.trans (by change _ ∈ op.written _ ↔ _; rw [written])).trans (entries entry)) apart

/-! ### Atomics -/

theorem atom_value_expected : AtomValueExpected := by
  intro op signed old b c
  have ext : ∀ a : Word, IntType.read ⟨signed, .w32⟩ a.toNat = reading signed a := reading_word signed
  have equal : ∀ x y : Word, x = y ↔ x.toNat = y.toNat := fun x y => BitVec.toNat_inj.symm
  cases op with
  | add => exact BitVec.toNat_add old b
  | and => exact BitVec.toNat_and old b
  | or => exact BitVec.toNat_or old b
  | xor => exact BitVec.toNat_xor old b
  | exch => rfl
  | cas =>
    simp only [Atom.opcode, AtomicOp.eval, Atom.result, ite_true, equal]
    split_ifs <;> rfl
  | inc =>
    simp only [Atom.opcode, AtomicOp.eval, Atom.result, reduceCtorEq, ite_false, BitVec.ule, decide_eq_true_eq]
    have := b.isLt
    split_ifs
    · rfl
    · rw [BitVec.toNat_add]
      exact Nat.mod_eq_of_lt (by change old.toNat + 1 < _; omega)
  | dec =>
    have zero : (0 : Word).toNat = 0 := rfl
    simp only [Atom.opcode, AtomicOp.eval, Atom.result, reduceCtorEq, ite_false, BitVec.ult, decide_eq_true_eq,
      equal, zero]
    have := old.isLt
    split_ifs
    · rfl
    · rw [BitVec.toNat_sub, show (1 : Word).toNat = 1 from rfl]
      omega
  | min =>
    simp only [Atom.opcode, Atom.result, reduceCtorEq, ite_false, ext]
    cases signed <;>
      simp only [AtomicOp.eval, reading, BitVec.slt, BitVec.ult, decide_eq_true_eq, Bool.false_eq_true,
        ite_true, ite_false, Nat.cast_le] <;>
      split_ifs <;> first | rfl | (have := toInt_cases old; have := toInt_cases b; split_ifs at * <;> omega)
  | max =>
    simp only [Atom.opcode, Atom.result, reduceCtorEq, ite_false, ext]
    cases signed <;>
      simp only [AtomicOp.eval, reading, BitVec.sle, BitVec.ule, decide_eq_true_eq, Bool.false_eq_true,
        ite_true, ite_false, Nat.cast_le] <;>
      split_ifs <;> rfl

/-- An order of the images comes from an order of the elements. -/
theorem perm_of_map {α β : Type} (f : α → β) (source : List α) (image : List β)
    (perm : image.Perm (source.map f)) : ∃ order : List α, order.Perm source ∧ image = order.map f := by
  induction source generalizing image with
  | nil => exact ⟨[], .refl _, List.perm_nil.mp perm⟩
  | cons first rest step =>
    have member : f first ∈ image := perm.mem_iff.mpr List.mem_cons_self
    obtain ⟨before, after, rfl⟩ := List.append_of_mem member
    have tail : (before ++ after).Perm (rest.map f) :=
      List.Perm.cons_inv (List.perm_middle.symm.trans perm)
    obtain ⟨order, same, split⟩ := step _ tail
    obtain ⟨left, right, rfl, rfl, rfl⟩ := List.map_eq_append_iff.mp split.symm
    exact ⟨left ++ first :: right, List.perm_middle.trans (same.cons first), by simp⟩

theorem filterMap_lanes {β : Type} (active : Fin 64 → Bool) (address : Fin 64 → Option Nat)
    (f : Nat → Fin 64 → β) (lanes : List (Fin 64)) :
    lanes.filterMap (fun lane => (if active lane then address lane else none).map (f · lane)) =
      (lanes.filter fun lane => active lane && (address lane).isSome).map
        fun lane => f ((address lane).getD 0) lane := by
  induction lanes with
  | nil => rfl
  | cons lane lanes step =>
    cases on : active lane <;> cases found : address lane <;>
      simp [on, found, step]

theorem rmw_eval {op : AtomicOp} {kind : Rmw} {operand : Word → Word} (found : op.rmw? = some (kind, operand))
    (old data compare : Word) : kind.eval old (operand data) = op.eval old data compare := by
  cases op <;> simp only [AtomicOp.rmw?, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at found <;>
    obtain ⟨rfl, rfl⟩ := found <;> simp only [Rmw.eval, AtomicOp.eval, id]
  case sub => exact (BitVec.sub_eq_add_neg old data).symm
  all_goals
    simp only [BitVec.slt, BitVec.sle, BitVec.ult, BitVec.ule, BitVec.le_def, decide_eq_true_eq]
    split_ifs <;> first | rfl | (first
      | exact BitVec.eq_of_toNat_eq (by omega)
      | exact BitVec.eq_of_toInt_eq (by omega))

theorem lanesOf_numbers (lanes : List (Fin 64)) (f : Fin 64 → Nat) :
    lanesOf (lanes.map fun lane => (f lane, BitVec.ofNat 32 lane.val)) = lanes := by
  rw [lanesOf, List.map_map]
  refine (List.map_congr_left fun lane _ => ?_).trans (List.map_id _)
  apply Fin.ext
  simp only [Function.comp, Fin.ofNat, BitVec.toNat_ofNat, id]
  omega

/-- The atomic operation that an instruction issues. -/
def atomicOf (r : Regs) (location : Location) (op : AtomicOp) (dst : Option Nat) (data compare : Nat) : Atomic :=
  { space := location.space, addresses := location.address 0, mask := r.exec, result := dst
    action := .word op (r.vgpr data) (if op = .cmpswap then r.vgpr compare else Vector.replicate 64 0) }

/-- The lanes that take a turn. Irreducible, because unfolding lists of 64 lanes is slow. -/
@[irreducible] def atomLanes (r : Regs) (addresses : Lanes (Option Nat)) : List (Fin 64) :=
  (List.finRange 64).filter fun lane => r.exec[lane] && addresses[lane].isSome

theorem atomLanes_eq (r : Regs) (addresses : Lanes (Option Nat)) : atomLanes r addresses =
    (List.finRange 64).filter fun lane => r.exec[lane] && addresses[lane].isSome := by
  unfold atomLanes
  rfl

theorem atomLanes_mem (r : Regs) (addresses : Lanes (Option Nat)) (lane : Fin 64)
    (member : lane ∈ atomLanes r addresses) :
    r.exec[lane] = true ∧ ∃ place, addresses[lane] = some place := by
  rw [atomLanes_eq] at member
  have both := (List.mem_filter.mp member).2
  rw [Bool.and_eq_true, Option.isSome_iff_exists] at both
  exact both

theorem atomic_step (r : Regs) (location : Location) (op : AtomicOp) (dst : Option Nat) (data compare : Nat)
    (lane : Fin 64) (on : r.exec[lane] = true) (memory : Memory) :
    (atomicOf r location op dst data compare).step memory lane =
      (atomTurn r op (location.address 0) data compare memory lane, match (location.address 0)[lane] with
        | some place => memory.read place
        | none => 0) := by
  have here : (atomicOf r location op dst data compare).address? lane = (location.address 0)[lane] := ite_eq_left on
  have compared : (if op = .cmpswap then r.vgpr compare else Vector.replicate 64 0)[lane] =
      if op = .cmpswap then (r.vgpr compare)[lane] else 0 := by
    split_ifs <;> simp
  simp only [Atomic.step, here, atomTurn, ← compared]
  cases (location.address 0)[lane] <;> rfl

theorem atomic_run (r : Regs) (location : Location) (op : AtomicOp) (dst : Option Nat) (data compare : Nat)
    (order : List (Fin 64)) (on : ∀ lane ∈ order, r.exec[lane] = true) (memory : Memory) :
    (atomicOf r location op dst data compare).run memory order =
      order.foldl (atomTurn r op (location.address 0) data compare) memory := by
  induction order generalizing memory with
  | nil => simp only [Atomic.run, List.foldl_nil]
  | cons lane order more =>
    have first := atomic_step r location op dst data compare lane (on lane List.mem_cons_self) memory
    have later := more (fun lane member => on lane (List.mem_cons_of_mem _ member))
      (atomTurn r op (location.address 0) data compare memory lane)
    rw [Atomic.run] at later ⊢
    rw [List.foldl_cons, List.foldl_cons, first, later]

/-- What completing the operation does. -/
def AtomLands (pending : Pending) (m m' : Machine Group waves) (g : Group) (i : Fin waves) (rest : Wave) (r : Regs)
    (location : Location) (op : AtomicOp) (dst : Option Nat) (data compare : Nat) : Prop :=
  let turn := atomTurn r op (location.address 0) data compare
  ∃ (memory : Memory) (order : List (Fin 64)), m.Finds g pending memory ∧
    ((∀ byte, pending.WritesAt .global byte → m.Current g byte) → memory = m.memory g location.space) ∧ order.Perm (atomLanes r (location.address 0)) ∧
    m'.memory g location.space = order.foldl turn memory ∧
    (∀ other, other ≠ location.space → m'.memory g other = m.memory g other) ∧
    (∀ h, h ≠ g → m'.lds h = m.lds h) ∧
    (∀ register, dst = some register → ∀ lane : Fin 64,
      ((m'.wave g i).regs.vgpr register)[lane] =
        if r.exec[lane] then
          match (location.address 0)[lane] with
          | some place => ((order.takeWhile (· ≠ lane)).foldl turn memory).read place
          | none => 0
        else (rest.regs.vgpr register)[lane]) ∧
    Keeps rest.regs (m'.wave g i).regs dst.toList []

def rmwEntry (r : Regs) (addresses : Lanes (Option Nat)) (operand : Word → Word) (data : Nat) (lane : Fin 64) :
    Nat × Word := (addresses[lane].getD 0, operand (r.vgpr data)[lane])

def rmwPending (r : Regs) (location : Location) (kind : Rmw) (operand : Word → Word) (data : Nat) : Pending :=
  .rmw location.space kind
    ((atomLanes r (location.address 0)).map (rmwEntry r (location.address 0) operand data))

theorem rmw_run (r : Regs) (addresses : Lanes (Option Nat)) (op : AtomicOp) (kind : Rmw)
    (operand : Word → Word) (found : op.rmw? = some (kind, operand)) (data compare : Nat)
    (order : List (Fin 64)) (on : ∀ lane ∈ order, lane ∈ atomLanes r addresses) (memory : Memory) :
    memory.updates kind (order.map (rmwEntry r addresses operand data)) =
      order.foldl (atomTurn r op addresses data compare) memory := by
  induction order generalizing memory with
  | nil => rfl
  | cons lane order more =>
    obtain ⟨_, place, here⟩ := atomLanes_mem r addresses lane (on lane List.mem_cons_self)
    have now : memory.write (rmwEntry r addresses operand data lane).1 (kind.eval
        (memory.read (rmwEntry r addresses operand data lane).1) (rmwEntry r addresses operand data lane).2) =
        atomTurn r op addresses data compare memory lane := by
      simp only [rmwEntry, atomTurn, here, Option.getD_some]
      rw [rmw_eval found]
    rw [List.foldl_cons, ← now]
    exact more (fun lane member => on lane (List.mem_cons_of_mem _ member)) _

theorem rmw_lands (m : Machine Group waves) (g : Group) (i : Fin waves) (rest : Wave) (r : Regs)
    (location : Location) (op : AtomicOp) (data compare : Nat) (kind : Rmw) (operand : Word → Word)
    (found : op.rmw? = some (kind, operand)) (result : Completion)
    (allowed : m.Allows g (rmwPending r location kind operand data) result) :
    AtomLands (rmwPending r location kind operand data) m (m.complete g i (rmwPending r location kind operand data) rest result) g i rest r location op
      none data compare := by
  obtain ⟨order, perm, same⟩ := perm_of_map (rmwEntry r (location.address 0) operand data)
    (atomLanes r (location.address 0)) (result.order location.space)
    ((allowed.order location.space).trans (.of_eq (ite_eq_left rfl)))
  obtain ⟨others, groups⟩ := complete_only m g i _ rest result allowed location.space
    (fun other apart => ite_eq_right (Ne.symm apart)) fun _ => rfl
  refine ⟨_, order, allowed.finds, allowed.finds.eq, perm, ?_, others, groups, nofun, ?_⟩
  · rw [complete_found, same]
    exact rmw_run r (location.address 0) op kind operand found data compare order
      (fun lane member => perm.mem_iff.mp member) _
  · rw [complete_wave]
    exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem lanewise_lands (m : Machine Group waves) (g : Group) (i : Fin waves) (rest : Wave) (r : Regs)
    (location : Location) (op : AtomicOp) (dst : Option Nat) (data compare : Nat) (result : Completion)
    (allowed : m.Allows g (.lanewise (atomicOf r location op dst data compare)) result) :
    AtomLands (.lanewise (atomicOf r location op dst data compare)) m (m.complete g i (.lanewise (atomicOf r location op dst data compare)) rest result) g i rest r
      location op dst data compare := by
  let entry (lane : Fin 64) : Nat × Word := (((location.address 0)[lane]).getD 0, BitVec.ofNat 32 lane.val)
  have written : (Pending.lanewise (atomicOf r location op dst data compare)).written location.space =
      (atomLanes r (location.address 0)).map entry := by
    rw [atomLanes_eq]
    exact (ite_eq_left rfl).trans (filterMap_lanes (fun lane => r.exec[lane])
      (fun lane => (location.address 0)[lane]) (fun place lane => (place, BitVec.ofNat 32 lane.val)) _)
  obtain ⟨order, perm, same⟩ := perm_of_map entry (atomLanes r (location.address 0))
    (result.order location.space) ((allowed.order location.space).trans (.of_eq written))
  have numbers : lanesOf (result.order location.space) = order := by
    rw [same]
    exact lanesOf_numbers order _
  have on : ∀ lane ∈ order, r.exec[lane] = true := fun lane member =>
    (atomLanes_mem r _ lane (perm.mem_iff.mp member)).1
  obtain ⟨others, groups⟩ := complete_only m g i _ rest result allowed location.space
    (fun other apart => ite_eq_right (Ne.symm apart)) fun _ => rfl
  refine ⟨_, order, allowed.finds, allowed.finds.eq, perm, ?_, others, groups, fun register some_ lane => ?_, ?_⟩
  · rw [complete_found]
    change (atomicOf r location op dst data compare).run _ (lanesOf (result.order location.space)) = _
    rw [numbers, atomic_run r location op dst data compare order on]
    rfl
  · subst some_
    have value : (((m.complete g i (.lanewise (atomicOf r location op (some register) data compare)) rest
        result).wave g i).regs.vgpr register)[lane] = if r.exec[lane] then
          ((atomicOf r location op (some register) data compare).step (result.views 0 lane) lane).2
        else (rest.regs.vgpr register)[lane] := by
      rw [complete_wave]
      change ((rest.regs.set (.v register r.exec (Vector.ofFn fun lane =>
        ((atomicOf r location op (some register) data compare).step (result.views 0 lane) lane).2))).vgpr
          register)[lane] = _
      simp
    rw [value]
    cases active : r.exec[lane] with
    | false => simp only [Bool.false_eq_true, ite_false]
    | true =>
      have views : result.views 0 lane = (atomicOf r location op (some register) data compare).run
          (m.found g (.lanewise (atomicOf r location op (some register) data compare)) result location.space) ((lanesOf (result.order location.space)).takeWhile (· ≠ lane)) :=
        allowed.turns _ rfl 0 lane
      rw [numbers, atomic_run r location op (some register) data compare _
        fun other member => on other (List.takeWhile_subset _ member)] at views
      rw [atomic_step r location op (some register) data compare lane active, views]
      rfl
  · rw [complete_wave]
    cases dst with
    | none => exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    | some register =>
      refine ⟨fun index outside => ?_, fun _ _ => rfl⟩
      change (rest.regs.set (.v register r.exec _)).vgpr index = _
      rw [vgpr_set_v, ite_eq_right (by simpa using outside)]

theorem atomic_forms (r : Regs) (location : Location) (op : AtomicOp) (dst : Option Nat) (data compare : Nat) :
    (dst = none ∧ ∃ kind operand, op.rmw? = some (kind, operand) ∧
      (atomicOf r location op dst data compare).pending = rmwPending r location kind operand data) ∨
    (atomicOf r location op dst data compare).pending = .lanewise (atomicOf r location op dst data compare) := by
  unfold Atomic.pending
  split
  rotate_left
  · exact .inr rfl
  rename_i action words _ none_ acts
  cases acts
  split
  · rename_i kind operand found
    refine .inl ⟨none_, kind, operand, found, ?_⟩
    rw [rmwPending, atomLanes_eq]
    exact congrArg (Pending.rmw location.space kind) (filterMap_lanes (fun lane => r.exec[lane])
      (fun lane => (location.address 0)[lane]) (fun place lane => (place, operand (r.vgpr data)[lane])) _)
  · exact .inr rfl

theorem atom_row_expected : AtomRowExpected Group waves := by
  intro r address location queue op dst data compare next located queued turn
  refine ⟨(atomicOf r location op dst data compare).pending,
    by simp only [Instr.effect, located, Location.issue, queued]; rfl, fun m g i rest result allowed => ?_⟩
  rcases atomic_forms r location op dst data compare with ⟨rfl, kind, operand, found, form⟩ | form
  · rw [form] at allowed ⊢
    have lands := rmw_lands m g i rest r location op data compare kind operand found result allowed
    rwa [AtomLands, atomLanes_eq] at lands
  · rw [form] at allowed ⊢
    have lands := lanewise_lands m g i rest r location op dst data compare result allowed
    rwa [AtomLands, atomLanes_eq] at lands

/-- What an atomic operation does to the current memory. -/
def AtomCurrent (m m' : Machine Group waves) (g : Group) (i : Fin waves) (rest : Wave) (r : Regs)
    (location : Location) (op : AtomicOp) (dst : Option Nat) (data compare : Nat) : Prop :=
  let turn := atomTurn r op (location.address 0) data compare
  ∃ order : List (Fin 64),
    order.Perm ((List.finRange 64).filter fun lane => r.exec[lane] && (location.address 0)[lane].isSome) ∧
    m'.memory g location.space = order.foldl turn (m.memory g location.space) ∧
    (∀ other, other ≠ location.space → m'.memory g other = m.memory g other) ∧
    (∀ h, h ≠ g → m'.lds h = m.lds h) ∧
    (∀ register, dst = some register → ∀ lane : Fin 64,
      ((m'.wave g i).regs.vgpr register)[lane] =
        if r.exec[lane] then
          match (location.address 0)[lane] with
          | some place => ((order.takeWhile (· ≠ lane)).foldl turn (m.memory g location.space)).read place
          | none => 0
        else (rest.regs.vgpr register)[lane]) ∧
    Keeps rest.regs (m'.wave g i).regs dst.toList []

/-- The bytes that an atomic operation writes. -/
theorem atomic_writes {r : Regs} {location : Location} {op : AtomicOp} {dst : Option Nat} {data compare : Nat} {space : Space}
    {byte : Nat} (writes : (atomicOf r location op dst data compare).pending.WritesAt space byte) :
    space = location.space ∧ ∃ lane : Fin 64, r.exec[lane] = true ∧ ∃ place, (location.address 0)[lane] = some place ∧
      place ≤ byte ∧ byte < place + 4 := by
  have of_lane (lane : Fin 64) (member : lane ∈ atomLanes r (location.address 0))
      (near : ((location.address 0)[lane]).getD 0 ≤ byte ∧ byte < ((location.address 0)[lane]).getD 0 + 4) :
      ∃ lane : Fin 64, r.exec[lane] = true ∧ ∃ place, (location.address 0)[lane] = some place ∧ place ≤ byte ∧ byte < place + 4 := by
    obtain ⟨on, place, found⟩ := atomLanes_mem r _ lane member
    rw [found] at near
    exact ⟨lane, on, place, found, near⟩
  obtain ⟨entry, member, near⟩ := writes
  rcases atomic_forms r location op dst data compare with ⟨rfl, kind, operand, -, form⟩ | form
  · rw [form] at member near
    by_cases same : space = location.space
    · have member : entry ∈ (atomLanes r (location.address 0)).map (rmwEntry r (location.address 0) operand data) := by
        have written : (rmwPending r location kind operand data).written location.space = _ := ite_eq_left rfl
        rwa [same, written] at member
      obtain ⟨lane, inside, rfl⟩ := List.mem_map.mp member
      exact ⟨same, of_lane lane inside near⟩
    · have none : (rmwPending r location kind operand data).written space = [] := ite_eq_right (Ne.symm same)
      rw [none] at member
      cases member
  · rw [form] at member near
    by_cases same : space = location.space
    · subst same
      have written : (Pending.lanewise (atomicOf r location op dst data compare)).written location.space =
          (atomLanes r (location.address 0)).map fun lane => (((location.address 0)[lane]).getD 0, BitVec.ofNat 32 lane.val) := by
        rw [atomLanes_eq]
        exact (ite_eq_left rfl).trans (filterMap_lanes (fun lane => r.exec[lane])
          (fun lane => (location.address 0)[lane]) (fun place lane => (place, BitVec.ofNat 32 lane.val)) _)
      rw [written] at member
      obtain ⟨lane, inside, same⟩ := List.mem_map.mp member
      rw [← same] at near
      exact ⟨rfl, of_lane lane inside near⟩
    · have none : (Pending.lanewise (atomicOf r location op dst data compare)).written space = [] := ite_eq_right (Ne.symm same)
      rw [none] at member
      cases member

/-- Where no workgroup has a store that is not written back, an atomic operation changes the current memory. -/
theorem atom_row_settled (r : Regs) (address : Address) (location : Location) (queue : Queue) (op : AtomicOp)
    (dst : Option Nat) (data compare next : Nat) (located : r.locate address = some location) (queued : location.queue = some queue) :
    ∃ pending, (Instr.atomic op dst address data compare).effect r next = .memory queue pending ∧
      (∀ space byte, pending.WritesAt space byte → space = location.space ∧ ∃ lane : Fin 64, r.exec[lane] = true ∧
        ∃ place, (location.address 0)[lane] = some place ∧ place ≤ byte ∧ byte < place + 4) ∧
      ∀ (m : Machine Group waves) (g : Group) (i : Fin waves) (rest : Wave) (result : Completion), m.Allows g pending result →
        (∀ byte, pending.WritesAt .global byte → m.Current g byte) →
        AtomCurrent m (m.complete g i pending rest result) g i rest r location op dst data compare := by
  obtain ⟨pending, effect, lands⟩ := atom_row_expected (Group := Group) (waves := waves) r address location queue op dst data compare
    next located queued
  have form : pending = (atomicOf r location op dst data compare).pending := by
    simp only [Instr.effect, located, Location.issue, queued] at effect
    exact (Effect.memory.inj effect).2.symm
  refine ⟨pending, effect, fun _ _ writes => atomic_writes (form ▸ writes), fun m g i rest result allowed settled => ?_⟩
  obtain ⟨memory, order, -, same, perm, rows⟩ := lands m g i rest result allowed
  obtain rfl := same settled
  exact ⟨order, perm, rows⟩

/-- Shared memory has no cache, so there an atomic operation always changes the current memory. -/
theorem atom_row_lds (r : Regs) (address : Address) (location : Location) (queue : Queue) (op : AtomicOp)
    (dst : Option Nat) (data compare next : Nat) (located : r.locate address = some location) (queued : location.queue = some queue)
    (space : location.space = .lds) :
    ∃ pending, (Instr.atomic op dst address data compare).effect r next = .memory queue pending ∧
      ∀ (m : Machine Group waves) (g : Group) (i : Fin waves) (rest : Wave) (result : Completion), m.Allows g pending result →
        AtomCurrent m (m.complete g i pending rest result) g i rest r location op dst data compare := by
  obtain ⟨pending, effect, writes, lands⟩ := atom_row_settled (Group := Group) (waves := waves) r address location queue op dst data
    compare next located queued
  refine ⟨pending, effect, fun m g i rest result allowed => lands m g i rest result allowed fun byte write => ?_⟩
  have := (writes .global byte write).1
  rw [space] at this
  cases this

/-! ### `cvta.shared` -/

theorem shared_base (r : Regs) (target : Target) (dst : Nat) :
    ∃ r', Run [.smovSharedBase target dst] r r' ∧ r'.sgpr (dst + 1) = (device target).sharedBase ∧
      Keeps r r' [] [dst, dst + 1] := by
  refine ⟨_, run_single fun _ => rfl, ?_, fun _ _ => rfl, fun index outside => ?_⟩
  · simp [writeS64, append_high]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at outside
    exact sgpr_writeS64 _ _ _ _ outside.1 outside.2

theorem cvta_shared_expected : CvtaSharedExpected := by
  intro target dst temp base low high r free tempLow tempHigh lowSafe scalars
  obtain ⟨r₁, run₁, base₁, keeps₁⟩ := shared_base r target base
  obtain ⟨r₂, run₂, writes₂, keeps₂⟩ := vector_step (r := r₁)
    (instr := .vop2 .addU32 temp (.scalar (.reg (base + 1))) high)
    (value := fun lane => r₁.sgpr (base + 1) + r₁.vsrc lane high) fun _ => rfl
  obtain ⟨r₃, run₃, writes₃, keeps₃⟩ := vector_step (r := r₂) (instr := .vop1 .mov dst low)
    (value := fun lane => r₂.vsrc lane low) fun _ => rfl
  obtain ⟨r₄, run₄, writes₄, keeps₄⟩ := vector_step (r := r₃) (instr := .vop1 .mov (dst + 1) (.vgpr temp))
    (value := fun lane => (r₃.vgpr temp)[lane]) fun _ => rfl
  have e₁ : r₁.exec = r.exec := keeps₁.sameExec (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  have e₂ : r₂.exec = r.exec := (keeps₂.sameExec (by simp)).trans e₁
  have e₃ : r₃.exec = r.exec := (keeps₃.sameExec (by simp)).trans e₂
  have e₄ : r₄.exec = r.exec := (keeps₄.sameExec (by simp)).trans e₃
  have scalar : ∀ source ∈ [low, high], ∀ lane : Fin 64, r₁.vsrc lane source = r.vsrc lane source := by
    intro source member lane
    refine keeps₁.sameSource source (by simp) (fun index here outside => ?_) lane
    simp only [List.mem_cons, List.not_mem_nil, or_false] at outside
    rcases outside with same | same
    · exact (scalars source member).1 (by rw [here, same])
    · exact (scalars source member).2 (by rw [here, same])
  have lowWord : ∀ lane : Fin 64, r₂.vsrc lane low = r.vsrc lane low := by
    intro lane
    refine (keeps₂.sameSource low (fun index here outside => ?_) (by simp) lane).trans (scalar low (by simp) lane)
    exact lowSafe (by rw [here, List.mem_singleton.mp outside])
  let value (lane : Fin 64) : BitVec 64 :=
    ((device target).sharedBase + r.vsrc lane high) ++ r.vsrc lane low
  have first : Writes r r₄ dst fun lane => r.vsrc lane low := by
    intro lane
    rw [keeps₄.1 dst (by simp), writes₃ lane, e₂]
    beta_reduce
    rw [lowWord, keeps₂.1 dst (by simpa using tempLow.symm),
      keeps₁.1 dst (by simp)]
  have second : Writes r r₄ (dst + 1) fun lane => (device target).sharedBase + r.vsrc lane high := by
    intro lane
    rw [writes₄ lane, e₃]
    beta_reduce
    rw [keeps₃.1 temp (by simpa using tempLow), writes₂ lane, e₁]
    beta_reduce
    rw [base₁,
      scalar high (by simp) lane, keeps₃.1 (dst + 1) (by simp), keeps₂.1 (dst + 1) (by simpa using tempHigh.symm),
      keeps₁.1 (dst + 1) (by simp)]
    cases r.exec[lane] <;> rfl
  refine ⟨r₄, value, ((run₁.append run₂).append run₃).append run₄, fun lane => ?_, fun lane => ?_,
    fun lane => ?_, ?_, fun small => ?_⟩
  · rw [first lane]
    simp only [value, append_low]
  · rw [second lane]
    simp only [value, append_high]
  · have := (r.vsrc lane low).isLt
    simp only [value, append_toNat, BitVec.toNat_add]
    omega
  · refine (((keeps₁.append keeps₂).append keeps₃).append keeps₄).mono ?_ ?_ <;>
      · intro index member
        simp only [List.nil_append, List.append_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member ⊢
        omega
  · have words : ∀ lane : Fin 64, r.exec[lane] = true →
        (r₄.vgpr (dst + 1))[lane] ++ (r₄.vgpr dst)[lane] = (device target).sharedBase ++ r.vsrc lane low := by
      intro lane active
      rw [second.active lane active, first.active lane active, small lane active]
      exact congrArg (· ++ r.vsrc lane low) (BitVec.add_zero _)
    have aperture : ∀ lane : Fin 64, r₄.exec[lane] = true →
        (((r₄.vgpr (dst + 1))[lane] ++ (r₄.vgpr dst)[lane]) + BitVec.ofNat 64 0).extractLsb' 32 32 =
          (device target).sharedBase := by
      intro lane active
      rw [e₄] at active
      rw [words lane active, BitVec.add_zero, append_high]
    refine ⟨{ space := .lds, queue := some .flat, offsets := Vector.ofFn fun lane =>
      ((((r₄.vgpr (dst + 1))[lane] ++ (r₄.vgpr dst)[lane]) + BitVec.ofNat 64 0).extractLsb' 0 32).toNat }, ?_, rfl,
      fun lane active => ?_⟩
    · simp only [Regs.locate]
      exact ite_eq_left aperture
    simp only [Location.address, Fin.getElem_fin, Vector.getElem_map, Vector.getElem_ofFn, Option.all_none,
      ite_true, Nat.zero_add, Nat.add_zero, Option.some.injEq]
    have pair := words lane active
    simp only [Fin.getElem_fin] at pair
    rw [pair, BitVec.add_zero, append_low]

end AMDGPU.Lowering.Rows
