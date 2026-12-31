import AMDGPU.Symbolic.Contracts.SymTermSpec
import AMDGPU.Symbolic.MetaTheory.WordRules
import AMDGPU.Symbolic.MetaTheory.ReadDivision

namespace AMDGPU.Symbolic.Contracts

theorem sar_toInt {width : Nat} (a : BitVec width) (n : Nat) :
    (a.sshiftRight n).toInt = a.toInt / 2 ^ n := by
  rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]; push_cast; rfl

theorem word_operations_expected : WordOperationsExpected := by
  intro a b
  refine ⟨BitVec.toNat_add _ _, BitVec.toNat_mul _ _, ?_, BitVec.toNat_and _ _, BitVec.toNat_or _ _,
    BitVec.toNat_xor _ _, ?_, ?_, sar_toInt a _⟩
  · apply BitVec.eq_of_toInt_eq
    rw [BinOp.eval, BitVec.toInt_sub, BitVec.toInt_ofInt]
  · rw [BinOp.eval, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  · rw [BinOp.eval, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem wide_operations_expected : WideOperationsExpected := by
  intro a b
  refine ⟨BitVec.toNat_add _ _, ?_, ?_, sar_toInt a _⟩
  · rw [WideOp.eval, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  · rw [WideOp.eval, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem halves_expected : HalvesExpected := by
  refine ⟨fun low high => ?_, fun value => ⟨?_, ?_⟩⟩
  · rw [Simplify.toNat_pair]; ring
  · rw [Simplify.toNat_half]; simp
  · rw [Simplify.toNat_half]
    have := value.isLt
    simp only [ite_true]
    rw [Nat.mod_eq_of_lt (by omega)]

theorem division_expected : DivisionExpected := fun a b => ⟨Term.ofInt_sdiv a b, Term.ofInt_srem a b⟩

theorem symbols_expected : SymbolsExpected := fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem reads_expected : ReadsExpected := by
  intro env low high offset records interval delta lane
  have base : (pair (low lane) (high lane)).toNat =
      (low lane).toNat + (high lane).toNat * 2 ^ 32 := halves_expected.1 _ _
  simp only [Op.eval, base]
  exact ⟨rfl, rfl, rfl, trivial⟩

theorem lanewise_expected : LanewiseExpected := fun _ _ _ _ => rfl

end AMDGPU.Symbolic.Contracts
