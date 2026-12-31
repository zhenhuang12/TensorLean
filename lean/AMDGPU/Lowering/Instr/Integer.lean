import AMDGPU.Lowering.Instr.IntegerSpec
import AMDGPU.Lowering.Instr.Move

namespace AMDGPU.Lowering.Rows

theorem add_expected : AddExpected := fun _ _ _ _ =>
  ⟨_, single_vector fun _ => rfl, fun _ => ⟨BitVec.toNat_add .., BitVec.toInt_add ..⟩⟩

theorem mul_lo_expected : MulLoExpected := fun _ _ _ _ =>
  ⟨_, single_vector fun _ => rfl, fun _ => ⟨BitVec.toNat_mul .., BitVec.toInt_mul ..⟩⟩

theorem mad_lo_expected : MadLoExpected := by
  intro dst a b c r safe
  refine ⟨fun lane => r.vsrc lane a * r.vsrc lane b + r.vsrc lane c,
    ⟨_, .cons (fun _ => rfl) (.cons (fun _ => rfl) (.nil _)), ?_,
      ⟨fun index outside => ?_, fun _ _ => rfl⟩, rfl⟩, fun lane => ⟨?_, ?_⟩⟩
  · intro lane
    simp only [setAll_cons, setAll_nil, vsrc_set_v _ _ _ _ _ _ safe]
    by_cases active : r.exec[lane.val] <;> simp [active, VOp2.eval]
  · have : index ≠ dst := by simpa using outside
    simp [this]
  · simp [BitVec.toNat_add, BitVec.toNat_mul]
  · simp [BitVec.toInt_add, BitVec.toInt_mul]

theorem logic_expected : LogicExpected := fun _ _ _ _ =>
  ⟨⟨_, single_vector fun _ => rfl, fun _ _ => BitVec.getLsbD_and⟩,
    ⟨_, single_vector fun _ => rfl, fun _ _ => BitVec.getLsbD_or⟩⟩

theorem pair_writeS64_get (r : Regs) (dst : SReg) (bits : Fin 64 → Bool) (lane : Fin 64) :
    ((r.setAll (writeS64 dst (BitVec.ofFnLE bits))).pair dst).getLsbD lane = bits lane := by
  rw [pair_setAll_writeS64]
  simp

theorem keeps_writeS64 (r : Regs) (dst : Nat) (value : BitVec 64) :
    Keeps r (r.setAll (writeS64 dst value)) [] [dst, dst + 1] := by
  refine ⟨fun _ _ => rfl, fun index outside => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at outside
  simp [writeS64, outside]

@[simp] theorem vgpr_writeS64 (r : Regs) (dst : SReg) (value : BitVec 64) :
    (r.setAll (writeS64 dst value)).vgpr = r.vgpr := rfl

theorem exec_writeS64 (r : Regs) (dst : Nat) (value : BitVec 64) (low : dst + 1 < execReg) :
    (r.setAll (writeS64 dst value)).exec = r.exec := by
  have first : execReg ≠ dst := Nat.ne_of_gt (by omega)
  have second : execReg ≠ dst + 1 := Nat.ne_of_gt low
  have third : execReg + 1 ≠ dst := Nat.ne_of_gt (by omega)
  simp [writeS64, Regs.exec, Regs.pair, first, second, third]

theorem setp_gt_expected : SetpGtExpected := by
  intro dst a b r
  refine ⟨_, run_single fun _ => rfl, fun lane => ?_, keeps_writeS64 .., rfl⟩
  rw [pair_writeS64_get]
  rfl

/-- The part of the amount that the shift opcodes ignore is positive from 32 on. -/
theorem large_amount (amount : Word) :
    (0 : Word).slt (amount >>> ((5 : Word).toNat % 32)) = decide (32 ≤ amount.toNat) := by
  have quotient : (amount >>> ((5 : Word).toNat % 32)).toNat = amount.toNat / 32 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    rfl
  have := amount.isLt
  rw [BitVec.slt, BitVec.toInt_eq_toNat_of_lt (x := amount >>> _) (by rw [quotient]; omega), quotient]
  have zero : (0 : Word).toInt = 0 := rfl
  simp only [zero, decide_eq_decide]
  omega

/-- The value the shift sequence leaves. -/
def shiftValue (op : VOp2) (a amount : Word) : Word :=
  if 32 ≤ amount.toNat then 0 else op.eval amount a

theorem shift_run (op : VOp2) (dst temp mask : Nat) (a amount : VSrc) (r : Regs)
    (distinct : temp ≠ dst) (safeAmount : amount ≠ .vgpr temp) (safe : a ≠ .vgpr temp)
    (low : mask + 1 < execReg) :
    ComputesShift (shiftCode op dst temp mask a amount) r dst temp mask fun lane =>
      shiftValue op (r.vsrc lane a) (r.vsrc lane amount) := by
  refine ⟨_, .cons (fun _ => rfl) (.cons (fun _ => rfl) (.cons (fun _ => rfl)
    (.cons (fun _ => rfl) (.nil _)))), ?_, ⟨fun index outside => ?_, fun index outside => ?_⟩, rfl⟩
  · intro lane
    have positive := large_amount (r.vsrc lane amount)
    simp only [setAll_cons, setAll_nil, exec_writeS64 _ _ _ low, vsrc_set_v _ _ _ _ _ _ safe,
      vsrc_set_v _ _ _ _ _ _ safeAmount, pair_setAll_writeS64]
    by_cases active : r.exec[lane.val]
    · by_cases large : 32 ≤ (r.vsrc lane amount).toNat
      · simp_all [shiftValue, VOp2.eval]
      · simp_all [shiftValue, VOp2.eval]
    · simp [active, distinct.symm]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at outside
    simp [outside, writeS64]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at outside
    simp [outside, writeS64]

theorem shl_expected : ShlExpected := by
  intro dst temp mask a amount r distinct safeAmount safe low
  refine ⟨_, shift_run _ _ _ _ _ _ _ distinct safeAmount safe low, fun lane => ?_⟩
  generalize r.vsrc lane a = value
  generalize r.vsrc lane amount = count
  unfold shiftValue
  split
  · rename_i large
    obtain ⟨extra, same⟩ := Nat.exists_eq_add_of_le large
    rw [same, Nat.pow_add, Nat.mul_left_comm, Nat.mul_mod_right]
    rfl
  · have small : count.toNat % 32 = count.toNat := Nat.mod_eq_of_lt (by omega)
    rw [VOp2.eval, BitVec.toNat_shiftLeft, small, Nat.shiftLeft_eq]

theorem shr_expected : ShrExpected := by
  intro dst temp mask a amount r distinct safeAmount safe low
  refine ⟨_, shift_run _ _ _ _ _ _ _ distinct safeAmount safe low, fun lane => ?_⟩
  generalize r.vsrc lane a = value
  generalize r.vsrc lane amount = count
  unfold shiftValue
  split
  · rename_i large
    have := Nat.pow_le_pow_right (n := 2) (by omega) large
    rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le value.isLt this)]
    rfl
  · have small : count.toNat % 32 = count.toNat := Nat.mod_eq_of_lt (by omega)
    rw [VOp2.eval, BitVec.toNat_ushiftRight, small, Nat.shiftRight_eq_div_pow]

theorem halfword_expected : HalfwordExpected := by
  intro a b
  refine ⟨BitVec.setWidth_add _ _ (by omega), BitVec.setWidth_mul _ _ (by omega),
    BitVec.setWidth_and, BitVec.setWidth_or, fun small => ?_⟩
  have amount : b.toNat % 32 = b.toNat := Nat.mod_eq_of_lt small
  rw [VOp2.eval, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, amount, Nat.shiftLeft_eq,
    BitVec.toNat_setWidth, Nat.mod_mod_of_dvd _ (by decide), Nat.mod_mul_mod]

theorem shift_masks_amount : ShiftMasksAmount := ⟨rfl, rfl⟩

end AMDGPU.Lowering.Rows
