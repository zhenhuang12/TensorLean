import AMDGPU.Lowering.Instr.GroupProductSpec
import AMDGPU.Lowering.Instr.Half
import AMDGPU.Semantics.FloatOps

/-! The factors of `wgmma` stand for the same numbers in the format of the matrix instruction. -/

namespace AMDGPU.Lowering.Rows

open F32 (opposite)

theorem half_flip (bits : Half) : F16.decode (bits ^^^ 0x8000) = opposite (F16.decode bits) := by
  have exponent : (bits ^^^ 0x8000).extractLsb' 10 5 = bits.extractLsb' 10 5 := by
    rw [BitVec.extractLsb'_xor]; simp
  have fraction : (bits ^^^ 0x8000).extractLsb' 0 10 = bits.extractLsb' 0 10 := by
    rw [BitVec.extractLsb'_xor]; simp
  have sign : (bits ^^^ 0x8000).getLsbD 15 = !bits.getLsbD 15 := by simp
  simp only [F16.decode, exponent, fraction, sign]
  split_ifs <;> rfl

theorem brain_flip (bits : Half) : F32.decodeBf16 (bits ^^^ 0x8000) = opposite (F32.decodeBf16 bits) := by
  have exponent : (bits ^^^ 0x8000).extractLsb' 7 8 = bits.extractLsb' 7 8 := by
    rw [BitVec.extractLsb'_xor]; simp
  have fraction : (bits ^^^ 0x8000).extractLsb' 0 7 = bits.extractLsb' 0 7 := by
    rw [BitVec.extractLsb'_xor]; simp
  have sign : (bits ^^^ 0x8000).getLsbD 15 = !bits.getLsbD 15 := by simp
  simp only [F32.decodeBf16, exponent, fraction, sign]
  split_ifs <;> rfl

theorem half_format (code : Half) : FloatCode.decode .fp16 code = F16.decode code := by
  have sign : decide (code.toNat / 2 ^ 15 = 1) = code.getLsbD 15 := by
    rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
    have := code.isLt
    congr 1
    apply propext
    omega
  have exponent : code.toNat / 2 ^ 10 % 2 ^ 5 = (code.extractLsb' 10 5).toNat := by
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have fraction : code.toNat % 2 ^ 10 = (code.extractLsb' 0 10).toNat := by
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
  change FloatCode.valueOf .fp16 (decide (code.toNat / 2 ^ 15 = 1)) (code.toNat / 2 ^ 10 % 2 ^ 5) (code.toNat % 2 ^ 10) = _
  rw [sign, exponent, fraction]
  simp only [FloatCode.valueOf, FloatCode.magnitudeOf, F16.decode, Spec.Numerics.FloatFormat.fp16, Spec.Numerics.FloatFormat.emin]
  norm_num
  split_ifs <;> simp_all [sub_sub]

/-- A BF16 code is the upper half of a binary32 code. -/
theorem brain_word (code : Word) : F32.decode (code <<< 16) = F32.decodeBf16 (code.setWidth 16) := by
  rw [← F32.decode_ofBf16]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [F32.ofBf16_toNat, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq]
  omega

theorem e4m3_half : ∀ code : BitVec 8, FloatCode.decode .e4m3fn code ≠ .nan →
    F16.decode ((e4m3Half (code.setWidth 32)).setWidth 16) = FloatCode.decode .e4m3fn code := by
  have table : ∀ code : BitVec 8, (decide (FloatCode.decode .e4m3fn code = .nan) ||
      decide (F16.decode ((e4m3Half (code.setWidth 32)).setWidth 16) = FloatCode.decode .e4m3fn code)) = true := by
    decide +kernel
  intro code number
  simpa only [Bool.or_eq_true, decide_eq_true_eq, number, false_or] using table code

theorem e5m2_half : ∀ code : BitVec 8,
    F16.decode (((code.setWidth 32 : Word) <<< 8).setWidth 16) = FloatCode.decode .e5m2 code := by
  have table : ∀ code : BitVec 8,
      decide (F16.decode (((code.setWidth 32 : Word) <<< 8).setWidth 16) = FloatCode.decode .e5m2 code) = true := by
    decide +kernel
  exact fun code => of_decide_eq_true (table code)

/-- The code of an element in the format that the conversion starts with. -/
def startCode (type : FactorType) (code : Word) : Word :=
  match type with
  | .e4m3 => e4m3Half code
  | .e5m2 => code <<< 8
  | _ => code

theorem factor_code_expected : FactorCodeExpected := by
  intro p type negate code types which real small value format number
  have back : ∀ width, width ≤ 32 → code.toNat < 2 ^ width → (code.setWidth width).setWidth 32 = code := fun width _ bound => by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt bound, Nat.mod_eq_of_lt code.isLt]
  -- the binary16 code, for the types that have one
  have halves : type ≠ .tf32 → type ≠ .bf16 → F16.decode ((startCode type code).setWidth 16) = value := fun narrow brain => by
    cases type with
    | tf32 | bf16 => contradiction
    | s8 | u8 => cases real
    | f16 => exact (half_format _).symm
    | e4m3 =>
      have here := e4m3_half (code.setWidth 8) number
      rw [back 8 (by decide) small] at here
      exact here
    | e5m2 =>
      have here := e5m2_half (code.setWidth 8)
      rw [back 8 (by decide) small] at here
      exact here
  have low (word : Word) : word.extractLsb' 0 16 = word.setWidth 16 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.extractLsb'_toNat, BitVec.toNat_setWidth]
  have flip16 (word : Word) : (0x8000 ^^^ word).setWidth 16 = word.setWidth 16 ^^^ (0x8000 : Half) := by
    rw [BitVec.setWidth_xor, BitVec.xor_comm]; rfl
  have flip32 (word : Word) : (0x80000000 : Word) ^^^ word = word ^^^ 0x80000000 := BitVec.xor_comm ..
  have same (word : Word) : word.setWidth (FloatCode.width .fp32) = word := BitVec.setWidth_eq word
  rcases Classical.em (p.form.format = .f32) with wide | narrow
  · have plain : F32.decode (p.convert type false code) = value := by
      cases type with
      | tf32 =>
        simp only [GroupProduct.convert, wide, if_true, Bool.false_eq_true, false_and, if_false]
        exact (FloatCode.register_formats_expected.1 _).symm.trans (congrArg (FloatCode.decode .fp32) (same code).symm)
      | bf16 =>
        simp only [GroupProduct.convert, wide, if_true, Bool.false_eq_true, false_and, if_false]
        exact (brain_word code).trans (FloatCode.register_formats_expected.2 _).symm
      | s8 | u8 => cases real
      | f16 | e4m3 | e5m2 =>
        simp only [GroupProduct.convert, wide, if_true, Bool.false_eq_true, false_and, if_false]
        rw [F16.decode_toF32, low]
        exact halves (by decide) (by decide)
    have shape : format = .fp32 := by simp only [format, wide, if_true]
    rw [shape]
    refine (congrArg (FloatCode.decode .fp32) (same _)).trans ((FloatCode.register_formats_expected.1 _).trans ?_)
    cases negate with
    | false => exact plain
    | true =>
      have code' : p.convert type true code = 0x80000000 ^^^ p.convert type false code := by
        simp only [GroupProduct.convert, real, wide, and_self, if_true, Bool.false_eq_true, false_and, if_false]
      rw [code', flip32, F32.decode_flip, plain]
      rfl
  · have code' : p.convert type negate code = if negate then 0x8000 ^^^ startCode type code else startCode type code := by
      cases type with
      | s8 | u8 => cases real
      | _ => cases negate <;> simp only [GroupProduct.convert, real, narrow, and_self, if_true, Bool.false_eq_true, false_and, if_false, startCode]
    have flipped (word : Word) : (if negate then 0x8000 ^^^ word else word).setWidth 16 =
        if negate then word.setWidth 16 ^^^ (0x8000 : Half) else word.setWidth 16 := by
      cases negate
      · rfl
      · exact flip16 word
    rw [code']
    rcases Classical.em (p.form.format = .bf16) with brain | half
    · have shape : format = .bf16 := by simp only [format, brain, reduceCtorEq, if_true, if_false]
      have isBrain : type = .bf16 := by
        have both : p.a = .bf16 ∧ p.b = .bf16 := by
          revert brain
          simp only [GroupProduct.form]
          split_ifs <;> simp_all
        rcases which with h | h <;> rw [h] <;> simp [both]
      subst isBrain
      rw [shape]
      refine (congrArg (FloatCode.decode .bf16) (flipped code)).trans ((FloatCode.register_formats_expected.2 _).trans ?_)
      have plain : F32.decodeBf16 (code.setWidth 16) = value := (FloatCode.register_formats_expected.2 _).symm
      cases negate with
      | false => exact plain
      | true => exact (brain_flip _).trans (by rw [plain]; rfl)
    · have shape : format = .fp16 := by simp only [format, narrow, half, if_false]
      have isHalf : type ≠ .tf32 ∧ type ≠ .bf16 := by
        revert types which real narrow half
        simp only [GroupProduct.form]
        clear * -
        generalize p.a = a
        generalize p.b = b
        intro types which real
        cases a <;> cases b <;> rcases which with rfl | rfl <;> simp [FactorType.isInteger] at types real ⊢
      rw [shape]
      refine (congrArg (FloatCode.decode .fp16) (flipped (startCode type code))).trans ((half_format _).trans ?_)
      cases negate with
      | false => exact halves isHalf.1 isHalf.2
      | true => exact (half_flip _).trans (by rw [halves isHalf.1 isHalf.2]; rfl)

end AMDGPU.Lowering.Rows
