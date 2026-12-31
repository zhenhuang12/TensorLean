import AMDGPU.Symbolic.Contracts.SimplifyBitsSpec
import AMDGPU.Symbolic.MetaTheory.BitRules
import AMDGPU.Symbolic.Evaluate

namespace AMDGPU.Symbolic.Contracts

theorem bit_rules_expected : BitRulesExpected := by
  intro rule member
  obtain rfl := List.mem_singleton.mp member
  exact Simplify.lowBits_sound

theorem low_bits_of_sum_expected : LowBitsOfSumExpected := by
  intro x y n small divides
  have mask : (BitVec.ofNat 32 (2 ^ n - 1)).toNat = 2 ^ n - 1 := by
    have : 2 ^ n ≤ 2 ^ 32 := Nat.pow_le_pow_right (by omega) small
    have : 0 < 2 ^ n := Nat.two_pow_pos n
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have word : 2 ^ n ∣ 2 ^ 32 := Nat.pow_dvd_pow 2 small
  have first : (x + y) &&& BitVec.ofNat 32 (2 ^ n - 1) = x &&& BitVec.ofNat 32 (2 ^ n - 1) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_and, mask, Nat.and_two_pow_sub_one_eq_mod,
      Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_add, Nat.mod_mod_of_dvd _ word, Nat.add_mod,
      Nat.mod_eq_zero_of_dvd divides, Nat.add_zero, Nat.mod_mod]
  exact ⟨first, by rw [BitVec.add_comm, first]⟩

theorem low_bits_accepted : LowBitsAccepted := by unfold LowBitsAccepted; dsimp only; kernel_rfl

theorem low_bits_rejected : LowBitsRejected := by unfold LowBitsRejected; dsimp only; kernel_rfl

end AMDGPU.Symbolic.Contracts
