import AMDGPU.Reconstruct.Numerics.SignCopySpec
import AMDGPU.Semantics.FloatArith
import Mathlib.Tactic.IntervalCases

namespace AMDGPU.Reconstruct.Numerics

open F32

/-- `decode` reads the sign bit and the other 31 bits separately. -/
theorem decode_eq_withSign {bits other : Word}
    (exponent : bits.extractLsb' 23 8 = other.extractLsb' 23 8)
    (fraction : bits.extractLsb' 0 23 = other.extractLsb' 0 23) :
    decode bits = withSign (bits.getLsbD 31) (decode other) := by
  simp only [decode, exponent, fraction]
  split_ifs <;> rfl

theorem withSign_self (bits : Word) : withSign (bits.getLsbD 31) (decode bits) = decode bits :=
  (decode_eq_withSign rfl rfl).symm

theorem flipSign_decode (bits : Word) :
    flipSign (decode bits) = withSign (!bits.getLsbD 31) (decode bits) := by
  simp only [decode]
  split_ifs <;> rfl

theorem magnitude_nonneg {bits : Word} {negative : Bool} {magnitude : ℚ}
    (h : decode bits = .finite negative magnitude) :
    0 ≤ magnitude ∧ negative = bits.getLsbD 31 := by
  simp only [decode] at h
  split_ifs at h <;> simp only [Value.finite.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h <;>
    exact ⟨by positivity, rfl⟩

theorem sign_mask_expected : SignMaskExpected := by
  intro source
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [VOp2.eval, BitVec.getLsbD_and]
  cases h : source.getLsbD 31 <;> interval_cases i <;> simp_all

theorem sign_bit_expected : SignBitExpected := by
  intro bits
  refine ⟨?_, ?_, ?_⟩
  · have fields := decode_eq_withSign (bits := VOp2.or.eval 0x80000000 bits) (other := bits)
      (by rw [VOp2.eval, BitVec.extractLsb'_or]; simp)
      (by rw [VOp2.eval, BitVec.extractLsb'_or]; simp)
    rw [fields]
    congr 1
    simp [VOp2.eval]
  · have fields := decode_eq_withSign (bits := VOp2.and.eval 0x7fffffff bits) (other := bits)
      (by rw [VOp2.eval, BitVec.extractLsb'_and]; exact BitVec.allOnes_and)
      (by rw [VOp2.eval, BitVec.extractLsb'_and]; exact BitVec.allOnes_and)
    rw [fields]
    congr 1
    simp [VOp2.eval]
  · have fields := decode_eq_withSign (bits := bits ^^^ 0x80000000) (other := bits)
      (by rw [BitVec.extractLsb'_xor]; simp)
      (by rw [BitVec.extractLsb'_xor]; simp)
    rw [fields, flipSign_decode]
    congr 1
    simp

theorem signed_number_expected : SignedNumberExpected := by
  intro bits w h
  obtain ⟨set, clear, flip⟩ := sign_bit_expected bits
  obtain ⟨negative, magnitude, value, rfl⟩ := number?_eq_some h
  have nonneg := (magnitude_nonneg value).1
  have size : |signed negative magnitude| = magnitude := by
    cases negative <;> simp [signed, abs_of_nonneg nonneg]
  rw [size]
  simp only [number?, set, clear, flip, value, withSign, flipSign]
  cases negative <;> simp [signed]

theorem sign_of_number_expected : SignOfNumberExpected := by
  intro source x h
  obtain ⟨negative, magnitude, value, rfl⟩ := number?_eq_some h
  obtain ⟨nonneg, sign⟩ := magnitude_nonneg value
  rw [← sign]
  cases negative
  · simp [signed, nonneg]
  · simp only [signed, ite_true, neg_ne_zero, neg_lt_zero, neg_nonpos, true_iff]
    exact ⟨fun nonzero => lt_of_le_of_ne nonneg (Ne.symm nonzero), fun _ => nonneg⟩

theorem sign_copy_expected : SignCopyExpected := by
  intro source bits w h
  have copy : number? (VOp2.or.eval (VOp2.and.eval 0x80000000 source) bits) =
      some (if source.getLsbD 31 then -|w| else w) := by
    rw [sign_mask_expected]
    split_ifs
    · exact (signed_number_expected bits w h).1
    · simpa [VOp2.eval] using h
  refine ⟨copy, fun x hx nonzero => ?_⟩
  rw [copy]
  simp only [((sign_of_number_expected source x hx).1 nonzero)]

end AMDGPU.Reconstruct.Numerics
