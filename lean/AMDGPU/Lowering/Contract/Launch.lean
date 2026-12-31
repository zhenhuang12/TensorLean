import AMDGPU.Lowering.Contract.LaunchSpec
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

namespace AMDGPU.Lowering.Contract

theorem append_halves (value : BitVec 64) :
    value.extractLsb' 32 32 ++ value.extractLsb' 0 32 = value := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit bound
  rw [BitVec.getLsbD_append]
  split
  · rw [BitVec.getLsbD_extractLsb']
    simp [*]
  · rw [BitVec.getLsbD_extractLsb', show 32 + (bit - 32) = bit by omega]
    simp [show bit - 32 < 32 by omega]

theorem group_toNat {n : ℕ} (bound : n < 2 ^ 32) (k : Fin n) : (BitVec.ofNat 32 k).toNat = k := by
  simp only [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (k.isLt.trans bound)

theorem captured_object_expected : CapturedObjectExpected := by
  intro target other
  cases target <;> cases other <;> decide

theorem captured_descriptor_expected : CapturedDescriptorExpected := by
  intro target
  cases target <;> rfl

theorem descriptor_modes_expected : DescriptorModesExpected := by
  unfold DescriptorModesExpected
  intro target entry chosen
  simp only [List.mem_cons, List.not_mem_nil, or_false] at chosen
  rcases chosen with rfl | rfl <;> cases target <;> rfl

theorem descriptor_rejects : DescriptorRejects := by
  intro target
  cases target <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem private_descriptor_expected : PrivateDescriptorExpected := by
  intro target
  cases target <;> rfl

theorem scratch_registers_expected : ScratchRegistersExpected := fun _ _ _ _ _ _ _ positive starts =>
  ⟨starts.scratch positive, ⟨starts.fresh, starts.user, fun none => absurd none (by decide), starts.group,
    starts.exec, starts.item⟩⟩

/-- `EXEC` as one number. -/
theorem exec_all {regs : Regs} (all : ∀ lane : Fin 64, regs.exec[lane] = true) :
    regs.pair execReg = BitVec.allOnes 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit bound
  have := all ⟨bit, bound⟩
  simp only [Regs.exec, Fin.getElem_fin, Vector.getElem_ofFn] at this
  rw [this, BitVec.getLsbD_allOnes, decide_eq_true bound]

theorem captured_registers_expected : CapturedRegistersExpected := by
  intro firmware L entry index group wave legal starts
  have low : wave.regs.sgpr 0 = _ := starts.user 0 _ (by cases firmware <;> rfl)
  have high : wave.regs.sgpr 1 = _ := starts.user 1 _ (by cases firmware <;> rfl)
  have base : L.kernargBase < 2 ^ 64 := by
    have := legal.addressable
    simp only [capturedAbi] at this
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, starts.fresh.2.1, ?_, fun size small => ⟨?_, fun lane => ?_⟩⟩
  · rw [Regs.pair, low, high, append_halves, BitVec.toNat_ofNat, Nat.mod_eq_of_lt base]
  · rintro rfl k bound
    have := starts.user (2 + k) (L.kernarg.read (4 * k))
    apply this
    interval_cases k <;> rfl
  · exact (congrArg _ (starts.group 0 _ rfl)).trans (group_toNat (legal.groups .x).2 _)
  · exact (congrArg _ (starts.group 1 _ rfl)).trans (group_toNat (legal.groups .y).2 _)
  · exact (congrArg _ (starts.group 2 _ rfl)).trans (group_toNat (legal.groups .z).2 _)
  · rw [starts.fresh.1]
    cases firmware <;> rfl
  · simp [Wave.outstanding, starts.fresh.2.2.1, starts.fresh.2.2.2.1, starts.fresh.2.2.2.2]
  · refine exec_all fun lane => ?_
    rw [starts.exec lane, size]
    simp only [Dispatch.workItem, Extent.size]
    exact decide_eq_true (by omega)
  · have active : Dispatch.workItem index lane < L.groupSize.size := by
      rw [size]
      simp only [Dispatch.workItem, Extent.size]
      omega
    rw [starts.item lane active]
    simp only [Abi.workItemWord, capturedAbi, Dispatch.itemX, size, Dispatch.workItem]
    simp
    omega

theorem full_registers_expected : FullRegistersExpected := by
  intro L privateSize entry index group wave legal starts
  have base : L.kernargBase < 2 ^ 64 := by
    have := legal.addressable
    simp only [fullAbi] at this
    omega
  refine ⟨?_, ?_, ?_, ?_, starts.user 8 _ rfl, starts.user 9 _ rfl, ?_, ?_⟩
  · rw [Regs.pair, starts.user 0 _ rfl, starts.user 1 _ rfl, append_halves]
  · rw [Regs.pair, starts.user 2 _ rfl, starts.user 3 _ rfl, append_halves]
  · rw [Regs.pair, starts.user 4 _ rfl, starts.user 5 _ rfl, append_halves, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt base]
  · rw [Regs.pair, starts.user 6 _ rfl, starts.user 7 _ rfl, append_halves]
  · exact (congrArg _ (starts.group 0 _ rfl)).trans (group_toNat (legal.groups .x).2 _)
  · exact (congrArg _ (starts.group 1 _ rfl)).trans (group_toNat (legal.groups .z).2 _)

theorem entry_expected : EntryExpected := by
  intro abi entry
  refine ⟨rfl, ?_, ?_⟩ <;> simp only [Abi.firstPc] <;> intro length <;> split <;> omega

theorem work_items_expected : WorkItemsExpected := by
  intro abi L legal
  have px := (legal.groupSize .x).1
  have py := (legal.groupSize .y).1
  simp only [Extent.along] at px py
  have within : ∀ item < L.groupSize.size,
      L.itemX item < L.groupSize.x ∧ L.itemY item < L.groupSize.y ∧ L.itemZ item < L.groupSize.z :=
    fun item bound => ⟨Nat.mod_lt _ px, Nat.mod_lt _ py,
      Nat.div_lt_of_lt_mul bound⟩
  have rebuild : ∀ item, item = L.itemX item + L.groupSize.x * (L.itemY item + L.groupSize.y * L.itemZ item) := by
    intro item
    have first := Nat.mod_add_div item L.groupSize.x
    have second := Nat.mod_add_div (item / L.groupSize.x) L.groupSize.y
    simp only [Dispatch.itemX, Dispatch.itemY, Dispatch.itemZ, ← Nat.div_div_eq_div_mul]
    rw [second, first]
  refine ⟨fun x hx y hy z hz => ?_, within⟩
  let item := x + L.groupSize.x * (y + L.groupSize.y * z)
  have inner : y + L.groupSize.y * z < L.groupSize.y * L.groupSize.z := by
    calc y + L.groupSize.y * z < L.groupSize.y * (z + 1) := by rw [Nat.mul_succ]; omega
      _ ≤ _ := Nat.mul_le_mul_left _ hz
  have bound : item < L.groupSize.size := by
    calc item < L.groupSize.x * (y + L.groupSize.y * z + 1) := by
          simp only [item, Nat.mul_succ]; omega
      _ ≤ L.groupSize.x * (L.groupSize.y * L.groupSize.z) := Nat.mul_le_mul_left _ inner
      _ = L.groupSize.size := by simp only [Extent.size, Nat.mul_assoc]
  have divided : item / L.groupSize.x = y + L.groupSize.y * z := by
    simp only [item]
    rw [Nat.add_mul_div_left _ _ px, Nat.div_eq_of_lt hx, Nat.zero_add]
  have ids : L.itemX item = x ∧ L.itemY item = y ∧ L.itemZ item = z := by
    refine ⟨?_, ?_, ?_⟩
    · simp only [Dispatch.itemX, item, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
    · simp only [Dispatch.itemY, divided, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy]
    · simp only [Dispatch.itemZ, ← Nat.div_div_eq_div_mul, divided]
      rw [Nat.add_mul_div_left _ _ py, Nat.div_eq_of_lt hy, Nat.zero_add]
  have waveBound : item / 64 < L.waves := by
    simp only [Dispatch.waves]
    omega
  refine ⟨(⟨item / 64, waveBound⟩, ⟨item % 64, Nat.mod_lt _ (by omega)⟩), ?_, ?_⟩
  · have same : Dispatch.workItem (item / 64) ⟨item % 64, Nat.mod_lt _ (by omega)⟩ = item :=
      Nat.div_add_mod item 64
    simp only [same]
    exact ⟨bound, ids⟩
  · rintro ⟨wave, lane⟩ ⟨-, hx', hy', hz'⟩
    have same : Dispatch.workItem wave lane = item := by
      rw [rebuild (Dispatch.workItem wave lane), hx', hy', hz']
    simp only [Dispatch.workItem] at same
    have := lane.isLt
    apply Prod.ext <;> apply Fin.ext <;> simp only <;> omega

theorem packed_id_expected : PackedIdExpected := by
  intro abi x y z hx hy hz
  have cases : abi.workItemId = 0 ∨ abi.workItemId = 1 ∨ abi.workItemId = 2 := by omega
  rcases cases with h | h | h <;> simp [Abi.workItemWord, h] <;> omega

theorem byte_eq {abi : Abi} {L : Dispatch} {memory : Memory} (held : L.KernargIn abi memory)
    {offset k : ℕ} (bound : offset + k < abi.kernargBytes) :
    L.kernarg (offset + k) = memory (L.kernargBase + offset + k) := by
  rw [← held _ bound, Nat.add_assoc]

theorem read_toNat (memory : Memory) (address : ℕ) :
    (memory.read address).toNat = (memory address).toNat + 256 * ((memory (address + 1)).toNat +
      256 * ((memory (address + 2)).toNat + 256 * (memory (address + 3)).toNat)) := by
  have h0 := (memory address).isLt
  have h1 := (memory (address + 1)).isLt
  have h2 := (memory (address + 2)).isLt
  simp only [Memory.read, BitVec.toNat_append]
  rw [← Nat.shiftLeft_add_eq_or_of_lt h0, ← Nat.shiftLeft_add_eq_or_of_lt h1,
    ← Nat.shiftLeft_add_eq_or_of_lt h2]
  simp only [Nat.shiftLeft_eq]
  omega

theorem loadNat_word (memory : Memory) (address : ℕ) :
    loadNat memory address 4 = (memory.read address).toNat := by
  rw [read_toNat]
  rfl

theorem loadNat_double (memory : Memory) (address : ℕ) :
    loadNat memory address 8 = (memory.read (address + 4) ++ memory.read address).toNat := by
  have low := (memory.read address).isLt
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt low, Nat.shiftLeft_eq, read_toNat,
    read_toNat]
  simp only [loadNat, List.range, List.range.loop, List.foldr, Nat.add_assoc, Nat.reduceAdd,
    Nat.add_zero]
  omega

theorem kernarg_load_expected : KernargLoadExpected := by
  intro abi L memory offset target held
  refine ⟨fun bound => ?_, fun bound => ?_⟩
  · have same : loadNat L.kernarg offset 4 = (memory.read (L.kernargBase + offset)).toNat := by
      rw [← loadNat_word]
      simp only [loadNat, List.range, List.range.loop, List.foldr]
      simp only [byte_eq held (show offset + 0 < _ by omega), byte_eq held (show offset + 1 < _ by omega),
        byte_eq held (show offset + 2 < _ by omega), byte_eq held (show offset + 3 < _ by omega)]
    constructor
    · change some (SrcValue.int ((loadNat L.kernarg offset 4 : ℕ) : ℤ)) = _
      rw [same]
      rfl
    · change some (SrcValue.int (if loadNat L.kernarg offset 4 < 2 ^ 31 then
        ((loadNat L.kernarg offset 4 : ℕ) : ℤ) else ((loadNat L.kernarg offset 4 : ℕ) : ℤ) - 2 ^ 32)) = _
      rw [same, BitVec.toInt_eq_toNat_cond]
      simp only [Nat.mul_zero, Nat.add_zero]
      congr 2
      split <;> split <;> first | rfl | omega
  · have same : loadNat L.kernarg offset 8 = (memory.read (L.kernargBase + offset + 4) ++
        memory.read (L.kernargBase + offset)).toNat := by
      rw [← loadNat_double]
      simp only [loadNat, List.range, List.range.loop, List.foldr]
      simp only [byte_eq held (show offset + 0 < _ by omega), byte_eq held (show offset + 1 < _ by omega),
        byte_eq held (show offset + 2 < _ by omega), byte_eq held (show offset + 3 < _ by omega),
        byte_eq held (show offset + 4 < _ by omega), byte_eq held (show offset + 5 < _ by omega),
        byte_eq held (show offset + 6 < _ by omega), byte_eq held (show offset + 7 < _ by omega)]
    change some (SrcValue.pointer ((loadNat L.kernarg offset 8 : ℕ) : ℤ) target) = _
    rw [same]
    rfl

theorem hidden_args_expected : HiddenArgsExpected := fun _ _ legal _ _ =>
  ⟨fun member => (legal.hidden _ member).2, fun member => (legal.hidden _ member).2,
    fun member => (legal.hidden _ member).2⟩

theorem below_exec {n : ℕ} (small : n < 20) : ¬n = execReg ∧ ¬n = execReg + 1 := by
  constructor <;> rintro rfl <;> exact absurd small (by decide)

theorem below_scratch {n : ℕ} (small : n < 20) : ¬n = flatScratchReg ∧ ¬n = flatScratchReg + 1 := by
  constructor <;> rintro rfl <;> exact absurd small (by decide)

/-- The registers of a launched wave, with `rest` where the ABI says nothing. -/
def launchRegs (abi : Abi) (firmware : Firmware) (L : Dispatch) (rest : ℕ → Word) (group : L.Group)
    (index : ℕ) : Regs :=
  let exec : BitVec 64 :=
    BitVec.ofFnLE fun lane : Fin 64 => decide (Dispatch.workItem index lane < L.groupSize.size)
  { sgpr := fun (k : ℕ) =>
      if k = execReg then exec.extractLsb' 0 32
      else if k = execReg + 1 then exec.extractLsb' 32 32
      else if k = flatScratchReg then
        (L.scratchBase group.1 group.2.1 group.2.2 index).extractLsb' 0 32
      else if k = flatScratchReg + 1 then
        (L.scratchBase group.1 group.2.1 group.2.2 index).extractLsb' 32 32
      else if k < abi.userSgprCount then (abi.userWords L firmware)[k]?.getD (rest k)
      else (abi.groupWords group.1 group.2.1 group.2.2)[k - abi.userSgprCount]?.getD (rest k)
    vgpr := fun _ => Vector.ofFn fun lane =>
      let item := Dispatch.workItem index lane
      abi.workItemWord (L.itemX item) (L.itemY item) (L.itemZ item)
    scc := false }

def launchState (abi : Abi) (firmware : Firmware) (L : Dispatch) (entry : ℕ) (memory : Memory)
    (rest : ℕ → Word) : Machine L.Group L.waves where
  global := memory
  lds _ _ := 0
  wave group index :=
    { regs := launchRegs abi firmware L rest group index, pc := abi.firstPc entry firmware }

theorem starts_launchState {abi : Abi} {firmware : Firmware} {L : Dispatch} (entry : ℕ)
    (memory : Memory) (rest : ℕ → Word) (legal : L.Legal abi) :
    L.Starts abi firmware entry memory (launchState abi firmware L entry memory rest) := by
  refine ⟨rfl, rfl, fun _ _ _ _ stale => stale, fun group index => ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro (k : ℕ) word found
    obtain ⟨bound, value⟩ := List.getElem?_eq_some_iff.mp found
    obtain ⟨count, small⟩ := legal.userSgprs
    have shorter : (abi.userWords L firmware).length ≤ (abi.userWords L .preloading).length := by
      cases firmware <;> simp [Abi.userWords]
    have : k < abi.userSgprCount := by omega
    simp only [launchState, launchRegs]
    rw [ite_eq_right (below_exec (n := k) (by omega)).1,
      ite_eq_right (below_exec (n := k) (by omega)).2, ite_eq_right (below_scratch (n := k) (by omega)).1,
      ite_eq_right (below_scratch (n := k) (by omega)).2, ite_eq_left this, found, Option.getD_some]
  · intro _
    exact append_halves _
  · intro (k : ℕ) word found
    obtain ⟨bound, value⟩ := List.getElem?_eq_some_iff.mp found
    have count := legal.userSgprs.2
    have short : (abi.groupWords group.1 group.2.1 group.2.2).length ≤ 3 := by
      simp only [Abi.groupWords, List.length_append]
      split <;> split <;> split <;> simp
    simp only [launchState, launchRegs]
    rw [ite_eq_right (below_exec (n := abi.userSgprCount + k) (by omega)).1,
      ite_eq_right (below_exec (n := abi.userSgprCount + k) (by omega)).2,
      ite_eq_right (below_scratch (n := abi.userSgprCount + k) (by omega)).1,
      ite_eq_right (below_scratch (n := abi.userSgprCount + k) (by omega)).2,
      ite_eq_right (show ¬abi.userSgprCount + k < abi.userSgprCount by omega),
      Nat.add_sub_cancel_left, found, Option.getD_some]
  · intro lane
    have whole : (launchRegs abi firmware L rest group index).pair execReg = BitVec.ofFnLE
        fun lane : Fin 64 => decide (Dispatch.workItem index lane < L.groupSize.size) := by
      rw [Regs.pair]
      simp only [launchRegs, ite_true, Nat.succ_ne_self, ite_false]
      exact append_halves _
    simp only [launchState, Regs.exec, whole]
    simp
  · intro lane _
    simp [launchState, launchRegs]

theorem starts_exists : StartsExists := fun _ _ _ entry memory legal =>
  ⟨_, starts_launchState entry memory (fun _ => 0) legal⟩

theorem plain_registers_free : PlainRegistersFree := by
  intro L entry memory left legal
  refine ⟨_, starts_launchState entry memory (fun k => left (k - 2)) legal,
    fun group index (k : ℕ) (bound : k < 14) => ?_⟩
  simp only [launchState, launchRegs]
  rw [ite_eq_right (below_exec (n := 2 + k) (by omega)).1,
    ite_eq_right (below_exec (n := 2 + k) (by omega)).2,
    ite_eq_right (below_scratch (n := 2 + k) (by omega)).1,
    ite_eq_right (below_scratch (n := 2 + k) (by omega)).2,
    ite_eq_left (show 2 + k < capturedAbi.userSgprCount by simp only [capturedAbi]; omega)]
  have : (capturedAbi.userWords L .plain)[2 + k]? = none :=
    List.getElem?_eq_none (show 2 ≤ 2 + k by omega)
  rw [this, Option.getD_none, Nat.add_sub_cancel_left]

/-- Vector registers other than `v0` are free. -/
theorem starts_refill {abi : Abi} {firmware : Firmware} {L : Dispatch} {entry index : ℕ} {group : L.Group}
    {wave : Wave} (starts : L.WaveStarts abi firmware entry group index wave) (vgpr : VReg → Lanes Word)
    (same : vgpr 0 = wave.regs.vgpr 0) :
    L.WaveStarts abi firmware entry group index { wave with regs := { wave.regs with vgpr } } where
  fresh := starts.fresh
  user := starts.user
  scratch := starts.scratch
  group := starts.group
  exec := starts.exec
  item lane active := by
    change (vgpr 0)[lane] = _
    rw [same]
    exact starts.item lane active

theorem scratch_contents_free : ScratchContentsFree := by
  intro abi firmware L entry memory left legal
  have starts := starts_launchState (firmware := firmware) entry memory (fun _ => 0) legal
  generalize launchState abi firmware L entry memory (fun _ => 0) = base at starts
  let fill (r : Regs) (reg : ℕ) : Lanes Word := if scratchReg ≤ reg then left (reg - scratchReg) else r.vgpr reg
  refine ⟨{ base with wave := fun g i =>
      { base.wave g i with regs := { (base.wave g i).regs with vgpr := fill (base.wave g i).regs } } },
    ⟨starts.count, starts.global, starts.coherent, fun g i => starts_refill (starts.wave g i) _ rfl⟩,
    fun g i word => ?_⟩
  exact (ite_eq_left (Nat.le_add_right ..)).trans (congrArg left (Nat.add_sub_cancel_left ..))

theorem starts_fresh : StartsFresh := by
  intro abi firmware L entry memory waves start starts
  refine ⟨⟨fun g i => ?_, fun g i => ?_, starts.coherent⟩, starts.global, starts.count⟩
  · rw [(starts.wave g i).fresh.2.1]; decide
  · simp [Wave.outstanding, (starts.wave g i).fresh.2.2.1,
      (starts.wave g i).fresh.2.2.2.1, (starts.wave g i).fresh.2.2.2.2]

theorem captured_dispatch_legal : CapturedDispatchLegal := by
  intro kernarg base bound
  refine ⟨fun legal => legal.aligned, fun aligned =>
    ⟨?_, ?_, ⟨rfl, by decide⟩, aligned, ?_, by decide, by simp [capturedAbi]⟩⟩
  · intro axis; cases axis <;> simp [Extent.along]
  · intro axis; cases axis <;> simp [Extent.along]
  · simp only [capturedAbi]
    omega

end AMDGPU.Lowering.Contract
