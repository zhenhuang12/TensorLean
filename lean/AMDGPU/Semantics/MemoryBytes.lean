import AMDGPU.Semantics.Wave

/-! The bytes of a word read from memory. -/

namespace AMDGPU.Memory

theorem append_byte (three two one zero : BitVec 8) (k bit : Nat) (bound : k < 4)
    (inside : bit < 8) : (three ++ two ++ one ++ zero).getLsbD (8 * k + bit) =
      (if k = 0 then zero else if k = 1 then one else if k = 2 then two else
        three).getLsbD bit := by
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

end AMDGPU.Memory
