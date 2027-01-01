import AMDGPU.Lowering.Instr.Double
import AMDGPU.Lowering.Instr.MemoryRows
import AMDGPU.Lowering.Instr.WideAtomSpec
import AMDGPU.Reconstruct.WideAtomic

/-! Proofs for the atomic operations on 64 bits. -/

namespace AMDGPU.Lowering.Rows

variable {Group : Type} [DecidableEq Group] {waves : Nat}

theorem wide_read (signed : Bool) (a : BitVec 64) :
    IntType.read ⟨signed, .w64⟩ a.toNat = if signed then a.toInt else (a.toNat : ℤ) := by
  have := a.isLt
  cases signed
  · rfl
  · simp only [IntType.read, ite_true, RegWidth.toSigned, RegWidth.bits, BitVec.toInt_eq_toNat_cond]
    split_ifs <;> omega

theorem shared_float_atom_expected : SharedFloatAtomExpected := fun target _ _ =>
  (F32.decode_withNaN target .dsAdd _ _).trans ((F32.decode_addValue _ _).trans (F64.exact_word_expected.1 _ _))

theorem wide_atom_value_expected : WideAtomValueExpected := by
  refine ⟨fun op signed old b c => ?_, fun target old b => F64.double_expected.1 target old b 0⟩
  have equal : ∀ x y : BitVec 64, x = y ↔ x.toNat = y.toNat := fun x y => BitVec.toNat_inj.symm
  cases op with
  | add => exact BitVec.toNat_add old b
  | and => exact BitVec.toNat_and old b
  | or => exact BitVec.toNat_or old b
  | xor => exact BitVec.toNat_xor old b
  | exch => rfl
  | cas =>
    simp only [Atom.wideOpcode, WideAtomicOp.eval, Atom.wideResult, ite_true, equal]
    split_ifs <;> rfl
  | inc =>
    simp only [Atom.wideOpcode, WideAtomicOp.eval, Atom.wideResult, reduceCtorEq, ite_false, BitVec.ule, decide_eq_true_eq]
    have := b.isLt
    split_ifs
    · rfl
    · rw [BitVec.toNat_add]
      exact Nat.mod_eq_of_lt (by change old.toNat + 1 < _; omega)
  | dec =>
    have zero : (0 : BitVec 64).toNat = 0 := rfl
    simp only [Atom.wideOpcode, WideAtomicOp.eval, Atom.wideResult, reduceCtorEq, ite_false, BitVec.ult, decide_eq_true_eq,
      equal, zero]
    have := old.isLt
    split_ifs
    · rfl
    · rw [BitVec.toNat_sub, show (1 : BitVec 64).toNat = 1 from rfl]
      omega
  | min | max =>
    simp only [Atom.wideOpcode, Atom.wideResult, reduceCtorEq, ite_false, wide_read]
    cases signed <;>
      simp only [WideAtomicOp.eval, BitVec.sle, BitVec.ule, decide_eq_true_eq, Bool.false_eq_true, ite_true, ite_false,
        Nat.cast_le] <;>
      split_ifs <;> rfl

theorem wide_step (r : Regs) (location : Location) (op : WideAtomicOp) (dst : Option Nat) (data compare : Nat)
    (lane : Fin 64) (on : r.exec[lane] = true) (memory : Memory) :
    let atomic := wideAtomicOf r location op dst data compare
    (atomic.step memory lane).1 = wideAtomTurn r op (location.address 0) data compare memory lane ∧
      (atomic.upper memory lane ++ (atomic.step memory lane).2 : BitVec 64) =
        (match (location.address 0)[lane] with
          | some place => memory.read64 place
          | none => 0 : BitVec 64) := by
  intro atomic
  have here : atomic.address? lane = (location.address 0)[lane] := ite_eq_left on
  simp only [Atomic.step, Atomic.upper, here, wideAtomTurn]
  cases (location.address 0)[lane] with
  | none =>
    refine ⟨rfl, ?_⟩
    simp only [Option.map_none, Option.getD_none]
    decide
  | some place =>
    refine ⟨?_, rfl⟩
    cases op <;> simp [atomic, wideAtomicOf, Memory.write64, Memory.read64, WideAtomicOp.eval] <;> rfl

theorem wide_run (r : Regs) (location : Location) (op : WideAtomicOp) (dst : Option Nat) (data compare : Nat)
    (order : List (Fin 64)) (on : ∀ lane ∈ order, r.exec[lane] = true) (memory : Memory) :
    (wideAtomicOf r location op dst data compare).run memory order =
      order.foldl (wideAtomTurn r op (location.address 0) data compare) memory := by
  induction order generalizing memory with
  | nil => simp only [Atomic.run, List.foldl_nil]
  | cons lane order more =>
    have first := (wide_step r location op dst data compare lane (on lane List.mem_cons_self) memory).1
    have later := more (fun lane member => on lane (List.mem_cons_of_mem _ member))
      (wideAtomTurn r op (location.address 0) data compare memory lane)
    rw [Atomic.run] at later ⊢
    rw [List.foldl_cons, List.foldl_cons, first, later]

theorem wide_atom_row_expected : WideAtomRowExpected Group waves := by
  intro r address location queue op dst data compare next located queued turn
  let atomic := wideAtomicOf r location op dst data compare
  refine ⟨.lanewise atomic, wideAtomic_effect located queued .., fun m g i rest result allowed => ?_⟩
  let entry (lane : Fin 64) : Nat × Word := (((location.address 0)[lane]).getD 0, BitVec.ofNat 32 lane.val)
  have written : (Pending.lanewise atomic).written location.space = (atomLanes r (location.address 0)).map entry := by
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
  refine ⟨_, order, allowed.finds, allowed.finds.eq, by rwa [atomLanes_eq] at perm, ?_, others, groups, fun register some_ lane => ?_, ?_⟩
  · rw [complete_found]
    change atomic.run _ (lanesOf (result.order location.space)) = _
    rw [numbers, wide_run r location op dst data compare order on]
    rfl
  · subst some_
    have value : ((m.complete g i (.lanewise atomic) rest result).wave g i).regs.pairAt register lane =
        if r.exec[lane] then
          atomic.upper (result.views 0 lane) lane ++ (atomic.step (result.views 0 lane) lane).2
        else rest.regs.pairAt register lane := by
      rw [complete_wave]
      change ((rest.regs.set (.v register r.exec (Vector.ofFn fun lane => (atomic.step (result.views 0 lane) lane).2))).set
        (.v (register + 1) r.exec (Vector.ofFn fun lane => atomic.upper (result.views 0 lane) lane))).pairAt register lane = _
      have here : r.exec[lane.val] = r.exec[lane] := rfl
      simp only [Regs.pairAt, vgpr_set_v, ite_true, Nat.left_eq_add, Nat.add_eq_left, one_ne_zero, ite_false]
      cases active : r.exec[lane] <;> simp [mergeLanes, here, active]
    rw [value]
    cases active : r.exec[lane] with
    | false => simp only [Bool.false_eq_true, ite_false]
    | true =>
      have views : result.views 0 lane = atomic.run (m.found g (.lanewise atomic) result location.space)
          ((lanesOf (result.order location.space)).takeWhile (· ≠ lane)) := allowed.turns _ rfl 0 lane
      rw [numbers, wide_run r location op (some register) data compare _
        fun other member => on other (List.takeWhile_subset _ member)] at views
      simp only [ite_true]
      rw [(wide_step r location op (some register) data compare lane active _).2, views]
      rfl
  · rw [complete_wave]
    cases dst with
    | none => exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    | some register =>
      refine ⟨fun index outside => ?_, fun _ _ => rfl⟩
      simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons, List.not_mem_nil,
        or_false, not_or] at outside
      change ((rest.regs.set (.v register r.exec _)).set (.v (register + 1) r.exec _)).vgpr index = _
      rw [vgpr_set_v, ite_eq_right outside.2, vgpr_set_v, ite_eq_right outside.1]

/-- The bytes that an atomic operation writes, which runs lane by lane. -/
theorem lanewise_writes {op : Atomic} {space : Space} {byte : Nat} (writes : (Pending.lanewise op).WritesAt space byte) :
    space = op.space ∧ ∃ lane place, op.address? lane = some place ∧ place ≤ byte ∧ byte < place + op.size := by
  obtain ⟨entry, member, near⟩ := writes
  simp only [Pending.written] at member
  by_cases same : op.space = space
  · rw [ite_eq_left same] at member
    obtain ⟨lane, -, found⟩ := List.mem_filterMap.mp member
    obtain ⟨place, address, rfl⟩ := Option.map_eq_some_iff.mp found
    exact ⟨same.symm, lane, place, address, near⟩
  · rw [ite_eq_right same] at member
    cases member

end AMDGPU.Lowering.Rows
