import AMDGPU.Semantics.MachineTransferSpec
import AMDGPU.Semantics.MemoryBytes

/-! Proofs about loads into LDS and transposed byte loads. -/

namespace AMDGPU.Machine

theorem wordByte_append (three two one zero : BitVec 8) {k : Nat} (bound : k < 4) :
    wordByte (three ++ two ++ one ++ zero) k =
      if k = 0 then zero else if k = 1 then one else if k = 2 then two else three := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit inside
  simp only [wordByte, BitVec.getLsbD_extractLsb', inside, decide_true, Bool.true_and]
  exact Memory.append_byte _ _ _ _ k bit bound inside

theorem eq_of_wordByte {a b : Word} (same : ∀ k < 4, wordByte a k = wordByte b k) : a = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit inside
  have := congrArg (·.getLsbD (bit % 8)) (same (bit / 8) (by omega))
  simpa [wordByte, BitVec.getLsbD_extractLsb', Nat.mod_lt, Nat.div_add_mod] using this

section fill

variable (transfer : Transfer)

theorem fill_reads (entry : Space × Nat) : entry ∈ (Pending.fill transfer).reads ↔
    ∃ word ∈ transfer.words, ∃ lane : Fin 64, transfer.mask[lane] = true ∧
      entry.1 = .global ∧ word.1[lane] = some entry.2 := by
  simp only [Pending.reads, List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and]
  refine exists_congr fun word => and_congr_right fun _ => exists_congr fun lane => ?_
  obtain ⟨space, address⟩ := entry
  cases transfer.mask[lane] <;> cases word.1[lane] <;> simp [eq_comm]

theorem fill_written (entry : Nat × Word) : entry ∈ (Pending.fill transfer).written .lds ↔
    ∃ word ∈ transfer.words, ∃ lane : Fin 64, transfer.mask[lane] = true ∧
      entry = (word.2[lane], 0) := by
  simp only [Pending.written, ite_true, List.mem_flatMap, List.mem_filterMap, List.mem_finRange,
    true_and]
  refine exists_congr fun word => and_congr_right fun _ => exists_congr fun lane => ?_
  cases transfer.mask[lane] <;> simp [eq_comm]

theorem fill_arrived (views : Nat → Fin 64 → Memory) (entry : Nat × Word) :
    entry ∈ (Pending.fill transfer).arrived views .lds ↔
      ∃ (k : Nat) (word : Lanes (Option Nat) × Lanes Nat), transfer.words[k]? = some word ∧
        ∃ lane : Fin 64, transfer.mask[lane] = true ∧
        entry = (word.2[lane], (word.1[lane].map (views k lane).read).getD 0) := by
  simp only [Pending.arrived, ite_true, List.mem_flatMap, List.mem_filterMap, List.mem_finRange,
    true_and]
  constructor
  · rintro ⟨⟨word, k⟩, member, lane, found⟩
    refine ⟨k, word, List.mk_mem_zipIdx_iff_getElem?.mp member, lane, ?_⟩
    revert found
    cases transfer.mask[lane] <;> simp [eq_comm]
  · rintro ⟨k, word, member, lane, active, rfl⟩
    refine ⟨(word, k), List.mk_mem_zipIdx_iff_getElem?.mpr member, lane, ?_⟩
    simp only [active, ite_true]

end fill

/-- The operation of a buffer load into LDS. -/
def ldsTransfer (r : Regs) (buffer : Buffer) (target : Target) (count : Nat) (addr : VReg) :
    Transfer where
  mask := r.exec
  words := (List.range count).map fun k =>
    (Vector.ofFn fun lane => buffer.address? ((r.vgpr addr)[lane].toNat + 4 * k),
      Vector.ofFn fun lane : Fin 64 => ldsPlace target r count lane k)

theorem transfer_word {r : Regs} {buffer : Buffer} {target : Target} {count : Nat} {addr : VReg}
    {k : Nat} {word : Lanes (Option Nat) × Lanes Nat} :
    (ldsTransfer r buffer target count addr).words[k]? = some word ↔ k < count ∧
      ∀ lane : Fin 64, word.1[lane] = buffer.address? ((r.vgpr addr)[lane].toNat + 4 * k) ∧
        word.2[lane] = ldsPlace target r count lane k := by
  simp only [ldsTransfer, List.getElem?_map, Option.map_eq_some_iff]
  constructor
  · rintro ⟨_, found, rfl⟩
    obtain ⟨small, rfl⟩ := List.getElem?_eq_some_iff.mp found
    exact ⟨by simpa using small, fun lane => by simp⟩
  · rintro ⟨small, same⟩
    refine ⟨k, by simp [small], Prod.ext ?_ ?_⟩
    · apply Vector.ext
      intro lane inside
      simpa using (same ⟨lane, inside⟩).1.symm
    · apply Vector.ext
      intro lane inside
      simpa using (same ⟨lane, inside⟩).2.symm

theorem transfer_has (r : Regs) (buffer : Buffer) (target : Target) {count : Nat} (addr : VReg)
    {k : Nat} (small : k < count) :
    ∃ word, (ldsTransfer r buffer target count addr).words[k]? = some word :=
  ⟨_, List.getElem?_eq_getElem (by simpa [ldsTransfer] using small)⟩

/-- Without a scalar offset the range check is the same on every device. -/
theorem locate_unshifted (r : Regs) (target : Target) (addr : VReg) (resource : SReg) (offset : Nat) :
    r.locate (.bufferBase target addr resource (.lit 0) offset) = r.locate (.buffer addr resource offset) := by
  simp [Regs.locate, Regs.ssrc]

theorem lds_load_effect (r : Regs) (target : Target) (count : Nat) (addr : VReg)
    (resource : SReg) (base : SSrc) (next : Nat) :
    (Instr.ldsLoad target count addr resource base).effect r next = match r.buffer? resource with
      | none => .fault
      | some buffer => .memory .vm (.fill (ldsTransfer r (shifted target buffer (r.ssrc base).toNat) target count addr)) := by
  simp only [Instr.effect, Instr.transfer?, Regs.locate]
  cases r.buffer? resource with
  | none => rfl
  | some buffer =>
    refine congrArg (fun words => Effect.memory .vm (.fill ⟨r.exec, words⟩))
      (List.map_congr_left fun k _ => Prod.ext ?_ ?_)
    · apply Vector.ext
      intro lane inside
      simp [Location.address, Buffer.address?, shifted, Nat.add_assoc]
    · apply Vector.ext
      intro lane inside
      cases target <;> simp only [Vector.getElem_ofFn, ldsPlace]

theorem lds_load_effect_expected : LdsLoadEffectExpected := by
  intro r target count addr resource base next
  simp only [lds_load_effect]
  refine ⟨fun none => by rw [none], fun buffer found =>
    ⟨.fill (ldsTransfer r (shifted target buffer (r.ssrc base).toNat) target count addr), by rw [found], rfl, rfl, rfl, fun entry => ?_,
      rfl, fun byte => ?_⟩⟩
  · rw [fill_reads]
    constructor
    · rintro ⟨word, member, lane, active, global, here⟩
      obtain ⟨k, inside⟩ := List.mem_iff_getElem?.mp member
      obtain ⟨small, same⟩ := transfer_word.mp inside
      exact ⟨lane, k, active, small, global, (same lane).1.symm.trans here⟩
    · rintro ⟨lane, k, active, small, global, here⟩
      obtain ⟨word, inside⟩ := transfer_has r (shifted target buffer (r.ssrc base).toNat) target addr small
      exact ⟨word, List.mem_of_getElem? inside, lane, active, global,
        ((transfer_word.mp inside).2 lane).1.trans here⟩
  · constructor
    · rintro ⟨entry, member, low, high⟩
      obtain ⟨word, listed, lane, active, rfl⟩ := (fill_written _ _).mp member
      obtain ⟨k, inside⟩ := List.mem_iff_getElem?.mp listed
      obtain ⟨small, same⟩ := transfer_word.mp inside
      rw [(same lane).2] at low high
      exact ⟨lane, k, active, small, low, high⟩
    · rintro ⟨lane, k, active, small, low, high⟩
      obtain ⟨word, inside⟩ := transfer_has r (shifted target buffer (r.ssrc base).toNat) target addr small
      exact ⟨(ldsPlace target r count lane k, 0), (fill_written _ _).mpr ⟨word,
        List.mem_of_getElem? inside, lane, active,
        by rw [((transfer_word.mp inside).2 lane).2]⟩, low, high⟩

/-- Words that land apart from each other are all in memory. -/
theorem put_lands (list : List (Nat × Word)) (byte k : Nat) (entry : Nat × Word)
    (member : entry ∈ list) (small : k < 4) (here : byte = entry.1 + k)
    (apart : ∀ other ∈ list, other.1 ≤ byte → byte < other.1 + 4 → other = entry) :
    ∀ memory : Memory, memory.put 4 list byte = wordByte entry.2 k := by
  have stays : ∀ (list : List (Nat × Word)) (memory : Memory),
      (∀ other ∈ list, other.1 ≤ byte → byte < other.1 + 4 → other = entry) →
      memory byte = wordByte entry.2 k → memory.put 4 list byte = wordByte entry.2 k := by
    intro list
    induction list with
    | nil => exact fun _ _ same => same
    | cons first list ih =>
      intro memory apart same
      refine ih _ (fun other inside => apart other (List.mem_cons_of_mem _ inside)) ?_
      by_cases inside : first.1 ≤ byte ∧ byte < first.1 + 4
      · obtain rfl := apart first List.mem_cons_self inside.1 inside.2
        exact (ite_eq_left inside).trans (by rw [here, Nat.add_sub_cancel_left])
      · simp only [inside, ite_false, same]
  induction list with
  | nil => cases member
  | cons first list ih =>
    intro memory
    have later := fun other inside => apart other (List.mem_cons_of_mem _ inside)
    rcases List.mem_cons.mp member with rfl | inside
    · refine stays list _ later ?_
      have : entry.1 ≤ byte ∧ byte < entry.1 + 4 := by omega
      exact (ite_eq_left this).trans (by rw [here, Nat.add_sub_cancel_left])
    · exact ih inside later _

theorem put_outside (list : List (Nat × Word)) (byte : Nat) :
    ∀ memory : Memory, (∀ entry ∈ list, ¬(entry.1 ≤ byte ∧ byte < entry.1 + 4)) →
      memory.put 4 list byte = memory byte := by
  induction list with
  | nil => exact fun _ _ => rfl
  | cons entry list ih =>
    intro memory apart
    exact (ih _ fun other member => apart other (List.mem_cons_of_mem _ member)).trans
      (ite_eq_right (apart entry List.mem_cons_self))

/-- Two dwords of a load into LDS share no byte. -/
theorem lds_place_unique {target : Target} {r : Regs} {count : Nat} {lane lane' : Fin 64}
    {k k' byte : Nat} (small : k < count) (small' : k' < count)
    (low : ldsPlace target r count lane k ≤ byte) (high : byte < ldsPlace target r count lane k + 4)
    (low' : ldsPlace target r count lane' k' ≤ byte)
    (high' : byte < ldsPlace target r count lane' k' + 4) : lane = lane' ∧ k = k' := by
  simp only [ldsPlace, Nat.mul_assoc] at *
  generalize (r.sgpr m0Reg).toNat % _ / 4 * 4 = start at *
  have same : count * lane.val + k = count * lane'.val + k' := by omega
  have positive : 0 < count := by omega
  have lanes : lane.val = lane'.val := by
    have := congrArg (· / count) same
    simpa [Nat.mul_add_div positive, Nat.div_eq_of_lt small, Nat.div_eq_of_lt small'] using this
  refine ⟨Fin.ext lanes, ?_⟩
  rw [lanes] at same
  omega

theorem lds_load_lands_expected : LdsLoadLandsExpected := by
  intro Group _ waves m g i rest r target count addr resource base next buffer op result found effect
    allowed settled after
  rw [lds_load_effect, found] at effect
  cases effect
  have lds : after.lds g = (m.lds g).put 4 (result.order .lds) := Function.update_self ..
  have global : after.global = m.global := by
    have : result.order .global = [] := List.perm_nil.mp (allowed.order .global)
    show Memory.put m.global 4 (result.order .global) = m.global
    rw [this]; rfl
  have entries : ∀ entry, entry ∈ result.order .lds ↔ ∃ (lane : Fin 64) (k : Nat),
      r.exec[lane] = true ∧ k < count ∧ entry = (ldsPlace target r count lane k,
        (((shifted target buffer (r.ssrc base).toNat).address? ((r.vgpr addr)[lane].toNat + 4 * k)).map
          (result.views k lane).read).getD 0) := by
    intro entry
    rw [(allowed.order .lds).mem_iff, fill_arrived]
    constructor
    · rintro ⟨k, word, inside, lane, active, rfl⟩
      obtain ⟨small, same⟩ := transfer_word.mp inside
      exact ⟨lane, k, active, small, by rw [(same lane).1, (same lane).2]⟩
    · rintro ⟨lane, k, active, small, rfl⟩
      obtain ⟨word, inside⟩ := transfer_has r (shifted target buffer (r.ssrc base).toNat) target addr small
      have same := (transfer_word.mp inside).2 lane
      exact ⟨k, word, inside, lane, active, by rw [same.1, same.2]⟩
  refine ⟨fun lane active k small => ?_, fun byte outside => ?_, global,
    fun h other => Function.update_of_ne other .., ?_⟩
  · have value : (((shifted target buffer (r.ssrc base).toNat).address? ((r.vgpr addr)[lane].toNat + 4 * k)).map
        (result.views k lane).read).getD 0 = bufferWord m.global r (shifted target buffer (r.ssrc base).toNat) addr lane k := by
      unfold bufferWord
      cases here : (shifted target buffer (r.ssrc base).toNat).address? ((r.vgpr addr)[lane].toNat + 4 * k) with
      | none => rfl
      | some address =>
        have read : (Space.global, address) ∈
            (Pending.fill (ldsTransfer r (shifted target buffer (r.ssrc base).toNat) target count addr)).reads := by
          obtain ⟨word, inside⟩ := transfer_has r (shifted target buffer (r.ssrc base).toNat) target addr small
          exact (fill_reads _ _).mpr ⟨word, List.mem_of_getElem? inside, lane, active, rfl,
            ((transfer_word.mp inside).2 lane).1.trans here⟩
        have same : ∀ j < 4, result.views k lane (address + j) = m.global (address + j) :=
          fun j bound => settled _ read j bound _ (allowed.views nofun k lane _)
        simp only [Option.map_some, Option.getD_some, Memory.read, same 3 (by omega),
          same 2 (by omega), same 1 (by omega), show result.views k lane address = m.global address
            from same 0 (by omega)]
    have bytes : ∀ j < 4, after.lds g (ldsPlace target r count lane k + j) =
        wordByte (bufferWord m.global r (shifted target buffer (r.ssrc base).toNat) addr lane k) j := by
      intro j bound
      rw [lds, ← value]
      refine put_lands _ _ j _ ((entries _).mpr ⟨lane, k, active, small, rfl⟩) bound rfl ?_ _
      intro other member low high
      obtain ⟨lane', k', -, small', rfl⟩ := (entries other).mp member
      obtain ⟨rfl, rfl⟩ := lds_place_unique small small' (Nat.le_add_right _ _)
        (Nat.add_lt_add_left bound _) low high
      rfl
    apply eq_of_wordByte
    intro j bound
    rw [Memory.wordByte_read _ _ _ bound, bytes j bound]
  · rw [lds]
    refine put_outside _ _ _ fun entry member inside => outside ?_
    obtain ⟨lane, k, active, small, rfl⟩ := (entries entry).mp member
    exact ((lds_load_effect_expected r target count addr resource base 0).2 buffer found).elim
      fun op holds => by
        have same : op = .fill (ldsTransfer r (shifted target buffer (r.ssrc base).toNat) target count addr) := by
          have := holds.1
          rw [lds_load_effect, found] at this
          cases this; rfl
        rw [← same]
        exact (holds.2.2.2.2.2.2 byte).mpr ⟨lane, k, active, small, inside.1, inside.2⟩
  · show (Function.update m.wave g _ g i).regs = rest.regs
    rw [Function.update_self, Function.update_self]
    rfl

theorem lds_load_early_expected : LdsLoadEarlyExpected := by
  intro Group _ waves m g i transfer byte member writes
  refine ⟨fun value => .inr (.inr ⟨g, i, fun _ => rfl, _, member, .inr ⟨rfl, writes⟩⟩),
    fun j other op stored stores => ⟨g, i, g, j, ?_, _, member, op, stored, .lds, byte, fun _ => rfl,
      writes, .inr ?_, ?_⟩⟩
  · exact fun same => other (Prod.ext_iff.mp same).2
  · obtain ⟨entry, inside, covers⟩ := stores
    refine ⟨entry, ?_, covers⟩
    cases op <;> first | exact inside | simp [Pending.placed, Pending.stores] at inside
  · exact fun both => Bool.false_ne_true both.1

theorem set_vgpr (r : Regs) (dst index : VReg) (mask : Lanes Bool) (value : Lanes Word) :
    (r.set (.v dst mask value)).vgpr index =
      if index = dst then mergeLanes mask value (r.vgpr index) else r.vgpr index := by
  simp only [Regs.set]; split <;> simp_all

theorem byte_load_expected : ByteLoadExpected := by
  intro Group _ waves m g r later target dst addr offset next instr address
  have effect : instr.effect r next = if r.full ∧ ∀ lane : Fin 64, address lane % 8 = 0 then
      .memory .lgkm (.bload ⟨dst, Vector.ofFn address, (device target).transpose8⟩) else .fault := by
    simp only [instr, Instr.effect, Instr.byteLoad?, address, Fin.getElem_fin,
      Vector.getElem_ofFn, Fin.eta]
    split <;> rename_i h <;> split at h <;> simp_all
  refine ⟨?_, fun op issued result allowed settled lane n => ?_⟩
  · rw [effect]
    split
    · exact .inl ‹_›
    · exact .inr rfl
  rw [effect] at issued
  split at issued
  swap
  · cases issued
  cases issued
  intro source
  have view : ∀ k lane (part : Fin 8) (from' : Fin 64),
      result.views k lane (address from' + part.val) = m.lds g (address from' + part.val) :=
    fun k lane part from' => settled from' part part.isLt _ (allowed.views nofun k lane _)
  -- A register of the pair holds four consecutive bytes.
  have register : ∀ (upper : Bool) (k : Nat) (small : k < 4), wordByte
      (((⟨dst, Vector.ofFn address, (device target).transpose8⟩ : ByteLoad).registerFrom
        result.views upper)[lane]) k =
      let source := (device target).transpose8 lane (Fin.ofNat 8 (4 * upper.toNat + k))
      m.lds g (address source.1 + source.2.val) := by
    intro upper k small
    simp only [ByteLoad.registerFrom, Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta, view]
    rw [wordByte_append _ _ _ _ small]
    obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    all_goals rfl
  have all : ∀ value old : Lanes Word, (mergeLanes Pending.allLanes value old)[lane] = value[lane] := by
    intro value old
    simp [mergeLanes, Pending.allLanes]
  have places : n.val / 4 = 0 ∨ n.val / 4 = 1 := by omega
  rcases places with zero | one
  · have := register false (n.val % 4) (Nat.mod_lt _ (by omega))
    rw [show Fin.ofNat 8 (4 * false.toNat + n.val % 4) = n from Fin.ext (by
      simp [Fin.ofNat]; omega)] at this
    rw [← this]
    refine congrArg (fun word => wordByte word _) ?_
    show (((later.set (.v dst _ _)).set (.v (dst + 1) _ _)).vgpr (dst + n.val / 4))[lane] = _
    rw [zero, show dst + 0 = dst from rfl, set_vgpr,
      ite_eq_right (show ¬dst = dst + 1 from Nat.ne_of_lt (Nat.lt_succ_self _)), set_vgpr,
      ite_eq_left rfl, all]
  · have := register true (n.val % 4) (Nat.mod_lt _ (by omega))
    rw [show Fin.ofNat 8 (4 * true.toNat + n.val % 4) = n from Fin.ext (by
      simp [Fin.ofNat]; omega)] at this
    rw [← this]
    refine congrArg (fun word => wordByte word _) ?_
    show (((later.set (.v dst _ _)).set (.v (dst + 1) _ _)).vgpr (dst + n.val / 4))[lane] = _
    rw [one, set_vgpr, ite_eq_left rfl, all]

end AMDGPU.Machine
