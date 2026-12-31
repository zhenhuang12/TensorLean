import AMDGPU.Lowering.Instr.Double

/-! Proofs for the `.f64` rows. -/

namespace AMDGPU.Lowering.Rows

theorem pair_code (code : Double) : code.extractLsb' 32 32 ++ code.extractLsb' 0 32 = code := by
  apply BitVec.eq_of_toNat_eq
  have small := code.isLt
  rw [BitVec.toNat_append, BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat, Nat.shiftLeft_eq,
    Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt (Nat.mod_lt _ (Nat.two_pow_pos 32)), Nat.shiftRight_eq_div_pow, Nat.shiftRight_zero]
  omega

/-- One instruction that writes a register pair. -/
theorem pair_step {instr : Instr} {r : Regs} {dst : Nat} {value : Fin 64 → Double}
    (effect : ∀ next, instr.effect r next = .regs [.v dst r.exec (Vector.ofFn fun lane => (value lane).extractLsb' 0 32),
      .v (dst + 1) r.exec (Vector.ofFn fun lane => (value lane).extractLsb' 32 32)] next) :
    ∃ r', Run [instr] r r' ∧ Writes r r' dst (fun lane => (value lane).extractLsb' 0 32) ∧
      Writes r r' (dst + 1) (fun lane => (value lane).extractLsb' 32 32) ∧ Keeps r r' [dst, dst + 1] [] := by
  refine ⟨_, run_single effect, fun lane => ?_, fun lane => ?_, fun index outside => ?_, fun _ _ => rfl⟩
  · simp [Regs.setAll]
  · simp [Regs.setAll]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at outside
    simp [Regs.setAll, outside.1, outside.2]

theorem double_result {instr : Instr} {r : Regs} {dst : Nat} {value : Fin 64 → Double}
    {result : Fin 64 → Double → Prop}
    (effect : ∀ next, instr.effect r next = .regs [.v dst r.exec (Vector.ofFn fun lane => (value lane).extractLsb' 0 32),
      .v (dst + 1) r.exec (Vector.ofFn fun lane => (value lane).extractLsb' 32 32)] next)
    (correct : ∀ lane, result lane (value lane)) : DoubleResult [instr] r dst [] result := by
  obtain ⟨r', run, low, high, keeps⟩ := pair_step effect
  exact ⟨r', value, run, low, high, correct, keeps⟩

/-- The `NEG` modifier of a binary64 operand. -/
theorem double_negate (bits : Double) :
    F64.decode (bits ^^^ 0x8000000000000000) = F32.opposite (F64.decode bits) := by
  have sign : (bits ^^^ 0x8000000000000000).getLsbD 63 = !bits.getLsbD 63 := by
    rw [BitVec.getLsbD_xor]
    simp
  have exponent : (bits ^^^ 0x8000000000000000).extractLsb' 52 11 = bits.extractLsb' 52 11 := by
    rw [BitVec.extractLsb'_xor, show (0x8000000000000000 : Double).extractLsb' 52 11 = 0#11 by decide, BitVec.xor_zero]
  have mantissa : (bits ^^^ 0x8000000000000000).extractLsb' 0 52 = bits.extractLsb' 0 52 := by
    rw [BitVec.extractLsb'_xor, show (0x8000000000000000 : Double).extractLsb' 0 52 = 0#52 by decide, BitVec.xor_zero]
  simp only [F64.decode, F64.exponent, sign, exponent, mantissa]
  by_cases top : (bits.extractLsb' 52 11).toNat = 2047
  · by_cases whole : (bits.extractLsb' 0 52).toNat = 0 <;> simp only [top, whole, ite_true, ite_false, F32.opposite]
  · by_cases bottom : (bits.extractLsb' 52 11).toNat = 0
    · simp [bottom, F32.opposite]
    · simp only [top, bottom, ite_false, F32.opposite]

theorem double_arithmetic_expected : DoubleArithmeticExpected := by
  intro target dst a b c r value zero
  obtain ⟨add, mul, fma, -, -⟩ := F64.double_expected
  refine ⟨double_result (fun _ => rfl) fun lane => add target _ _ _,
    double_result (fun _ => rfl) fun lane => (add target _ _ _).trans ?_,
    double_result (fun _ => rfl) fun lane => mul target _ _ _,
    double_result (fun _ => rfl) fun lane => fma target _ _ _⟩
  have negated : r.fsrc64 lane ⟨b, true⟩ = r.fsrc64 lane ⟨b, false⟩ ^^^ 0x8000000000000000 := rfl
  rw [negated, double_negate]

theorem double_convert_expected : DoubleConvertExpected := by
  intro target dst a b r
  obtain ⟨-, -, -, widen, narrow⟩ := F64.double_expected
  exact ⟨double_result (fun _ => rfl) fun lane => widen target _,
    float_result (fun _ => rfl) fun lane => narrow target _⟩

end AMDGPU.Lowering.Rows
