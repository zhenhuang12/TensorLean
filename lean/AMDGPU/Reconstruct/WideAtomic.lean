import AMDGPU.Reconstruct.Sums
import AMDGPU.Reconstruct.WideAtomicSpec
import AMDGPU.Semantics.MachineBehaviour

/-! 64-bit atomic operations run their lanes one after the other. -/

namespace AMDGPU

/-- The operation that the instruction issues. -/
def wideAtomicOf (r : Regs) (location : Location) (op : WideAtomicOp) (dst : Option VReg)
    (data compare : VReg) : Atomic :=
  { space := location.space, addresses := location.address 0, mask := r.exec, result := dst
    action := .wide op (Vector.ofFn (r.pairAt data))
      (match op with
        | .add => Vector.replicate 64 0
        | .cmpswap => Vector.ofFn (r.pairAt compare)) }

theorem wideAtomic_effect {r : Regs} {address : Address} {location : Location} {queue : Queue}
    (located : r.locate address = some location) (queued : location.queue = some queue)
    (op : WideAtomicOp) (dst : Option VReg) (data compare : VReg) (next : Nat) :
    (Instr.wideAtomic op dst address data compare).effect r next =
      .memory queue (.lanewise (wideAtomicOf r location op dst data compare)) := by
  simp only [Instr.effect, located, Location.issue, queued, Atomic.pending]
  cases dst <;> rfl

namespace Machine

variable {r : Regs} {location : Location} {op : WideAtomicOp} {dst : Option VReg}
  {data compare : VReg}

theorem read64_write (memory : Memory) (address : Nat) (value : BitVec 64) :
    ((memory.write address (value.extractLsb' 0 32)).write (address + 4)
      (value.extractLsb' 32 32)).read64 address = value := by
  have low : ((memory.write address (value.extractLsb' 0 32)).write (address + 4)
      (value.extractLsb' 32 32)).read address = value.extractLsb' 0 32 := by
    refine Eq.trans ?_ (Memory.read_write memory address (value.extractLsb' 0 32))
    have kept : ∀ k < 4, ((memory.write address (value.extractLsb' 0 32)).write (address + 4)
        (value.extractLsb' 32 32)) (address + k) =
          memory.write address (value.extractLsb' 0 32) (address + k) :=
      fun k small => ite_eq_right (by omega)
    have zero := kept 0 (by omega)
    simp only [Nat.add_zero] at zero
    simp only [Memory.read, zero, kept 1 (by omega), kept 2 (by omega), kept 3 (by omega)]
  rw [Memory.read64, low, Memory.read_write]
  apply BitVec.eq_of_getLsbD_eq
  intro i small
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  split
  · simp [*]
  · simp [show i - 32 < 32 by omega, show 32 + (i - 32) = i by omega]

theorem wide_turn (lane : Fin 64) (active : r.exec[lane] = true) (memory : Memory) :
    let atomic := wideAtomicOf r location op dst data compare
    WideTurn r op (location.address 0) data compare lane memory (atomic.step memory lane).1 := by
  intro atomic
  have here : atomic.address? lane = (location.address 0)[lane] := ite_eq_left active
  unfold WideTurn Atomic.step
  rw [here]
  cases found : (location.address 0)[lane] with
  | none => rfl
  | some address =>
    refine ⟨(read64_write memory address _).trans ?_, fun byte outside => ?_⟩
    · cases op <;> simp [WideAtomicOp.eval, WideAtomicOp.leaves, Memory.read64] <;> congr
    · simp only [atomic, wideAtomicOf, Memory.write]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]

theorem wide_atomic_expected : WideAtomicExpected := by
  intro Group _ waves r address location queue op dst data compare next located queued
  let atomic := wideAtomicOf r location op dst data compare
  refine ⟨.lanewise atomic, wideAtomic_effect located queued .., rfl, rfl, ?_, ?_⟩
  · rintro ⟨space, place⟩
    simp only [Pending.reads, List.mem_filterMap, List.mem_finRange, true_and,
      Option.map_eq_some_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨lane, _, found, rfl, rfl⟩
      obtain ⟨active, found⟩ := Option.ite_none_right_eq_some.mp found
      exact ⟨rfl, lane, active, found⟩
    · rintro ⟨same, lane, active, found⟩
      exact ⟨lane, place, (ite_eq_left active).trans found, same.symm, rfl⟩
  intro m g i rest result allowed
  obtain ⟨lanes, perm, landed, returned⟩ := (lanewise_expected _ _ m g atomic).1 result allowed
  have active : atomic.lanes = (List.finRange 64).filter fun lane =>
      r.exec[lane] && (location.address 0)[lane].isSome := by
    refine List.filter_congr fun lane _ => ?_
    change (if r.exec[lane] then (location.address 0)[lane] else none).isSome = _
    cases r.exec[lane] <;> simp
  rw [active] at perm
  have distinct : lanes.Nodup := perm.nodup_iff.mpr ((List.nodup_finRange 64).filter _)
  refine ⟨lanes, fun n => atomic.run (m.memory g location.space) (lanes.take n), perm, rfl, ?_,
    fun n inside => ?_⟩
  · dsimp only
    rw [List.take_length]
    have memory (space : Space) : (m.complete g i (.lanewise atomic) rest result).memory g space =
        (Pending.lanewise atomic).land (m.memory g space) (result.order space) := by
      cases space with
      | global => rfl
      | lds => exact Function.update_self ..
    exact landed.symm.trans (memory _).symm
  have on : r.exec[lanes[n]] = true := by
    have := (List.mem_filter.mp (perm.subset (List.getElem_mem inside))).2
    exact (Bool.and_eq_true_iff.mp this).1
  constructor
  · dsimp only
    have next : atomic.run (m.memory g location.space) (lanes.take (n + 1)) =
        (atomic.step (atomic.run (m.memory g location.space) (lanes.take n)) lanes[n]).1 := by
      rw [List.take_succ_eq_append_getElem inside]
      simp only [Atomic.run, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [next]
    exact wide_turn _ on _
  · rintro first place rfl found
    have before : ∀ turn, turn = lanes[n] → lanes.takeWhile (· ≠ turn) = lanes.take n := by
      intro turn here
      conv_lhs => rw [← List.take_append_drop n lanes, List.drop_eq_getElem_cons inside]
      rw [List.takeWhile_append_of_pos, List.takeWhile_cons_of_neg (by simp [here]), List.append_nil]
      intro lane member
      obtain ⟨k, small, rfl⟩ := List.mem_iff_getElem.mp member
      rw [List.length_take] at small
      rw [List.getElem_take]
      simp only [ne_eq, decide_not, Bool.not_eq_true', decide_eq_false_iff_not]
      intro same
      rw [here] at same
      have := (List.Nodup.getElem_inj_iff distinct).mp same
      omega
    have here : atomic.address? lanes[n] = some place := (ite_eq_left on).trans found
    have regs : ((m.complete g i (.lanewise atomic) rest result).wave g i).regs =
        rest.regs.setAll (atomic.regWrites (m.memory g atomic.space) lanes) := by
      rw [complete_self, returned]
    change ((m.complete g i (.lanewise atomic) rest result).wave g i).regs.pairAt _ _ = _
    rw [regs, Regs.pairAt]
    change (((rest.regs.set (.v first r.exec _)).set (.v (first + 1) r.exec _)).vgpr (first + 1))[_] ++
      (((rest.regs.set (.v first r.exec _)).set (.v (first + 1) r.exec _)).vgpr first)[_] = _
    have on' : r.exec[lanes[n].val] = true := on
    have low (memory : Memory) : (atomic.step memory lanes[n]).2 = memory.read place := by
      simp only [Atomic.step, here]
      split <;> rfl
    have upper (memory : Memory) : atomic.upper memory lanes[n] = memory.read (place + 4) := by
      simp only [Atomic.upper, here]
      rfl
    have earlier := before _ rfl
    simp only [ne_eq, decide_not] at earlier
    simp [Regs.set, mergeLanes, on', earlier, low, upper, Memory.read64]
    rfl

theorem wide_atomic_shared_expected : WideAtomicSharedExpected := by
  intro r address location queue op dst data compare next located queued
  refine ⟨_, wideAtomic_effect located queued .., fun other atomic space byte conflict =>
    conflict.2.2 ⟨rfl, atomic⟩, fun access allowed lane place active found => ?_⟩
  refine (allowed.1 (location.space, place) ?_).1
  simp only [Pending.reads, List.mem_filterMap]
  exact ⟨lane, List.mem_finRange _, by
    rw [show (wideAtomicOf r location op dst data compare).address? lane = some place from
      (ite_eq_left active).trans found]; rfl⟩

end Machine

end AMDGPU
