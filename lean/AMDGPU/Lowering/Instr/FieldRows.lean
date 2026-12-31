import AMDGPU.Lowering.Instr.FieldRowsSpec
import AMDGPU.Lowering.Instr.BitRows

/-! Proofs for the PTX `bfe`, `bfi` and `prmt`. -/

namespace AMDGPU.Lowering.Rows

/-! ### `bfe` -/

theorem toInt_eq {w : Nat} (a : BitVec w) (positive : 0 < w) :
    a.toInt = if 2 ^ (w - 1) ≤ a.toNat then (a.toNat : Int) - 2 ^ w else a.toNat := by
  have power : 2 ^ w = 2 * 2 ^ (w - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  have cast : ((2 ^ w : Nat) : Int) = 2 ^ w := by push_cast; rfl
  rw [BitVec.toInt_eq_toNat_cond]
  split_ifs <;> omega

/-- Moving the low `m` bits to the top and back clears the bits above them. -/
theorem trim_unsigned {w : Nat} (v : BitVec w) (m : Nat) (small : m ≤ w) :
    ((v <<< (w - m)) >>> (w - m)).toNat = v.toNat % 2 ^ m := by
  have power : 2 ^ w = 2 ^ m * 2 ^ (w - m) := by rw [← Nat.pow_add]; congr 1; omega
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
    power, Nat.mul_mod_mul_right, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]

/-- With an arithmetic shift back they become copies of bit `m - 1`. -/
theorem trim_signed {w : Nat} (v : BitVec w) (m : Nat) (small : m ≤ w) (positive : 0 < m) :
    ((v <<< (w - m)).sshiftRight (w - m)).toInt =
      ((v.toNat % 2 ^ m : Nat) : Int) - if 2 ^ (m - 1) ≤ v.toNat % 2 ^ m then 2 ^ m else 0 := by
  have power : 2 ^ w = 2 ^ m * 2 ^ (w - m) := by rw [← Nat.pow_add]; congr 1; omega
  have half : 2 ^ (w - 1) = 2 ^ (m - 1) * 2 ^ (w - m) := by rw [← Nat.pow_add]; congr 1; omega
  have unit := Nat.two_pow_pos (w - m)
  have shifted : (v <<< (w - m)).toNat = v.toNat % 2 ^ m * 2 ^ (w - m) := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, power, Nat.mul_mod_mul_right]
  have cast : (2 : Int) ^ w = 2 ^ m * 2 ^ (w - m) := by exact_mod_cast power
  rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow, toInt_eq _ (by omega), shifted, half, cast]
  simp only [Nat.mul_le_mul_right_iff unit]
  have nonzero : ((2 ^ (w - m) : Nat) : Int) ≠ 0 := by exact_mod_cast unit.ne'
  split_ifs
  · rw [Nat.cast_mul, show ((2 : Int) ^ m * 2 ^ (w - m)) = 2 ^ m * ((2 ^ (w - m) : Nat) : Int) by push_cast; rfl,
      ← Int.sub_mul, Int.mul_ediv_cancel _ nonzero]
  · rw [Nat.cast_mul, Int.mul_ediv_cancel _ nonzero, Int.sub_zero]

theorem field_unsigned (w a p l : Nat) (small : a < 2 ^ w) :
    a / 2 ^ p % 2 ^ min l w = a / 2 ^ p % 2 ^ min l (w - p) := by
  rcases Nat.le_total l (w - p) with short | long
  · rw [Nat.min_eq_left short, Nat.min_eq_left (by omega)]
  · rw [Nat.min_eq_right long]
    rcases Nat.le_total p w with inside | outside
    · have bound : a / 2 ^ p < 2 ^ (w - p) := by
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]
        exact Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (by omega) (by omega))
      rw [Nat.mod_eq_of_lt bound, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le bound
        (Nat.pow_le_pow_right (by omega) (by omega)))]
    · rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (by omega) outside)),
        Nat.zero_mod, Nat.zero_mod]

/-- An arithmetic shift, modulo the width. -/
theorem shifted_nat {w : Nat} (a : BitVec w) (p : Nat) :
    ((a.sshiftRight p).toNat : Int) = a.toInt / 2 ^ p % 2 ^ w := by
  have value := BitVec.toInt_sshiftRight (x := a) (n := p)
  rw [Int.shiftRight_eq_div_pow] at value
  push_cast at value
  rw [← value]
  have := (a.sshiftRight p).isLt
  have power : (2 : Int) ^ w = ((2 ^ w : Nat) : Int) := by push_cast; rfl
  rw [BitVec.toInt_eq_toNat_bmod, power, Int.bmod_emod]
  exact (Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast this)).symm

theorem field_signed {w : Nat} (a : BitVec w) (p l : Nat) (width : 0 < w) (positive : 0 < l) :
    (((a.sshiftRight p) <<< (w - min l w)).sshiftRight (w - min l w)).toInt =
      ((a.toNat / 2 ^ p % 2 ^ min l (w - p) : Nat) : Int) -
        if a.toNat.testBit (min (p + l - 1) (w - 1)) then 2 ^ min l (w - p) else 0 := by
  rw [trim_signed _ _ (Nat.min_le_right _ _) (by omega)]
  have bound := a.isLt
  have reduce : ((a.sshiftRight p).toNat % 2 ^ min l w : Nat) = (a.toInt / 2 ^ p % 2 ^ min l w).toNat := by
    apply Int.ofNat_inj.mp
    rw [Int.natCast_mod, shifted_nat, Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))]
    push_cast
    exact Int.emod_emod_of_dvd _ (pow_dvd_pow _ (Nat.min_le_right _ _))
  rw [reduce]
  have pPositive := Nat.two_pow_pos p
  rcases Nat.lt_or_ge w (p + min l w) with long | short
  · -- The field reaches past the top, so the shifted value is the field already.
    have fits : a.toNat / 2 ^ p < 2 ^ (w - p) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]
      exact Nat.lt_of_lt_of_le bound (Nat.pow_le_pow_right (by omega) (by omega))
    rw [Nat.min_eq_right (by omega : w - p ≤ l), Nat.mod_eq_of_lt fits, Nat.min_eq_right (by omega : w - 1 ≤ p + l - 1),
      sign_bit (w - 1) a.toNat (by rwa [Nat.sub_add_cancel width])]
    have quotient : a.toInt / 2 ^ p = ((a.toNat / 2 ^ p : Nat) : Int) -
        if 2 ^ (w - 1) ≤ a.toNat then 2 ^ (w - p) else 0 := by
      rw [toInt_eq a width]
      split_ifs with negative
      · rcases Nat.le_total p w with inside | outside
        · have power : (2 : Int) ^ w = 2 ^ (w - p) * 2 ^ p := by rw [← pow_add]; congr 1; omega
          rw [power, Int.sub_mul_ediv_right _ _ (by positivity)]
          push_cast
          rfl
        · have large : 2 ^ w ≤ 2 ^ p := Nat.pow_le_pow_right (by omega) outside
          rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le bound large), Nat.sub_eq_zero_of_le outside]
          have largeInt : (2 : Int) ^ w ≤ 2 ^ p := by exact_mod_cast large
          have boundInt : (a.toNat : Int) < 2 ^ w := by exact_mod_cast bound
          rw [Int.ediv_eq_neg_one_of_neg_of_le (by omega) (by omega)]
          rfl
      · push_cast
        rw [Int.sub_zero]
    have room : 2 ^ (w - p) ≤ 2 ^ (min l w - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have double : 2 ^ min l w = 2 * 2 ^ (min l w - 1) := by rw [← Nat.pow_succ']; congr 1; omega
    rw [quotient]
    simp only [decide_eq_true_eq]
    have doubleInt : (2 : Int) ^ min l w = 2 * ((2 ^ (min l w - 1) : Nat) : Int) := by exact_mod_cast double
    have castRoom : (2 : Int) ^ (w - p) = ((2 ^ (w - p) : Nat) : Int) := by push_cast; rfl
    rw [doubleInt, castRoom]
    generalize 2 ^ (min l w - 1) = top at *
    generalize 2 ^ (w - p) = unit at *
    generalize a.toNat / 2 ^ p = f at *
    split_ifs with negative high high
    · have : ((f : Int) - unit) % (2 * top) = f - unit + 2 * top := by
        rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
      omega
    · have : ((f : Int) - unit) % (2 * top) = f - unit + 2 * top := by
        rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
      omega
    · have : ((f : Int) - 0) % (2 * top) = f := by
        rw [Int.sub_zero, Int.emod_eq_of_lt (by omega) (by omega)]
      omega
    · have : ((f : Int) - 0) % (2 * top) = f := by
        rw [Int.sub_zero, Int.emod_eq_of_lt (by omega) (by omega)]
      omega
  · rw [show min l (w - p) = min l w by omega, show min (p + l - 1) (w - 1) = p + min l w - 1 by omega]
    have positive : 0 < min l w := by omega
    generalize min l w = l at *
    have same : a.toInt / 2 ^ p % 2 ^ l = ((a.toNat / 2 ^ p % 2 ^ l : Nat) : Int) := by
      rw [toInt_eq a width]
      split_ifs
      · have power : (2 : Int) ^ w = 2 ^ l * 2 ^ (w - p - l) * 2 ^ p := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        rw [power, Int.sub_mul_ediv_right _ _ (by positivity), Int.sub_mul_emod_self_left]
        push_cast
        rfl
      · push_cast
        rfl
    have top : a.toNat.testBit (p + l - 1) = decide (2 ^ (l - 1) ≤ a.toNat / 2 ^ p % 2 ^ l) := by
      rw [← sign_bit (l - 1) _ (by rw [Nat.sub_add_cancel positive]; exact Nat.mod_lt _ (Nat.two_pow_pos _)),
        Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, decide_eq_true (by omega : l - 1 < l),
        Bool.true_and]
      congr 1
      omega
    rw [same, Int.toNat_natCast, top]
    simp only [decide_eq_true_eq]

/-- An operand modulo 256, and the part of it below the width. -/
theorem byte_amount (a : Word) : (VOp2.and.eval 255 a).toNat = a.toNat % 256 := by
  change (255 &&& a).toNat = _
  rw [BitVec.toNat_and, Nat.and_comm]
  exact Nat.and_two_pow_sub_one_eq_mod a.toNat 8

theorem rest_amount (length width : Word) :
    (VOp2.subU32.eval width (VOp2.minU32.eval length width)).toNat = width.toNat - min length.toNat width.toNat := by
  have small := width.isLt
  have limited : (VOp2.minU32.eval length width).toNat = min length.toNat width.toNat := Ops.min_amount ..
  change (width - _).toNat = _
  rw [BitVec.toNat_sub, limited]
  omega

theorem field_none (type : IntType) (a position : Nat) :
    fieldValue type a position 0 = 0 := by
  simp [fieldValue]

/-- The value of the last shifts in `bfeCode` as a function of the two amounts. -/
theorem trimmed {w : Nat} (signed : Bool) (a : BitVec w) (p l : Nat) (width : 0 < w) (positive : 0 < l) :
    let count := min l (w - p)
    let sign := signed ∧ l ≠ 0 ∧ a.toNat.testBit (min (p + l - 1) (w - 1))
    ((((if signed then ((a.sshiftRight p) <<< (w - min l w)).sshiftRight (w - min l w)
        else ((a >>> p) <<< (w - min l w)) >>> (w - min l w)).toNat : Nat) : Int)) =
      (((a.toNat / 2 ^ p % 2 ^ count : Nat) : Int) - (if sign then 2 ^ count else 0)) % 2 ^ w := by
  intro count sign
  cases signed
  · have value := trim_unsigned (a >>> p) (min l w) (Nat.min_le_right _ _)
    have shifted : (a >>> p).toNat = a.toNat / 2 ^ p := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    rw [shifted, field_unsigned w _ p l a.isLt] at value
    simp only [Bool.false_eq_true, ite_false, false_and, sign, Int.sub_zero, value]
    have bound : a.toNat / 2 ^ p % 2 ^ count < 2 ^ w :=
      Nat.lt_of_le_of_lt (Nat.mod_le _ _) (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) a.isLt)
    exact (Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast bound)).symm
  · have value := field_signed a p l width positive
    simp only [ite_true, true_and, sign, ne_eq, positive.ne', not_false_eq_true, count]
    rw [← value]
    generalize ((a.sshiftRight p) <<< (w - min l w)).sshiftRight (w - min l w) = result
    have power : (2 : Int) ^ w = ((2 ^ w : Nat) : Int) := by push_cast; rfl
    rw [BitVec.toInt_eq_toNat_bmod, power, Int.bmod_emod]
    exact (Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast result.isLt)).symm

theorem shift_right_all (a : BitVec 64) (p : Word) : (if (VCmp.u32 .lt).eval p 64 then
    VShift64.lshr.eval p a else 0) = a >>> p.toNat := by
  apply BitVec.eq_of_toNat_eq
  have value := shr_wide a p
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, ← value]
  split_ifs <;> rfl

theorem shift_right_all_word (a p : Word) : (if (VCmp.u32 .lt).eval p 32 then
    VOp2.lshrrev.eval p a else 0) = a >>> p.toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [shr_word, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem shift_signed_all (a : BitVec 64) (p : Word) :
    VShift64.ashr.eval (VOp2.minU32.eval p 63) a = a.sshiftRight p.toNat := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
  exact_mod_cast Ops.wide_shift_expected.2.1 p a

theorem shift_signed_all_word (a p : Word) :
    VOp2.ashrrev.eval (VOp2.minU32.eval p 31) a = a.sshiftRight p.toNat := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
  exact_mod_cast Ops.shr_signed_expected.1 a p

theorem join_words (a : BitVec 64) : a.extractLsb' 32 32 ++ a.extractLsb' 0 32 = a := by
  apply BitVec.eq_of_toNat_eq
  rw [wide_append]
  exact wide_words a

theorem join_select (a : BitVec 64) (inside : Bool) :
    (if inside then a.extractLsb' 32 32 else (0 : Word)) ++ (if inside then a.extractLsb' 0 32 else (0 : Word)) =
      if inside then a else 0 := by
  cases inside
  · simp only [Bool.false_eq_true, ite_false]
    decide
  · exact join_words a

theorem same_select {α : Type} (choice : Bool) (a : α) : (if choice then a else a) = a := by
  cases choice <;> rfl

theorem fieldValue_eq (signed : Bool) (width : RegWidth) (a : BitVec width.bits) (p l : Nat) (positive : 0 < l) :
    width.wrap (fieldValue ⟨signed, width⟩ a.toNat p l) =
      (if signed then ((a.sshiftRight p) <<< (width.bits - min l width.bits)).sshiftRight
          (width.bits - min l width.bits)
        else ((a >>> p) <<< (width.bits - min l width.bits)) >>> (width.bits - min l width.bits)).toNat := by
  have value := trimmed signed a p l (by cases width <;> decide) positive
  rw [RegWidth.wrap, fieldValue]
  exact (congrArg Int.toNat value).symm.trans (Int.toNat_natCast _)

theorem field_extract_expected : FieldExtractExpected := by
  rintro ⟨signed, width⟩ wide
  have zero : (0 : Word).toNat = 0 := rfl
  cases width with
  | w16 => contradiction
  | w32 =>
    refine implements_word (by cases signed <;> decide) rfl (by cases signed <;> decide) rfl
      fun sources count => ?_
    match sources, count with
    | [a, position, length], _ =>
      apply word_congr
      let p := VOp2.and.eval 255 position
      let l := VOp2.and.eval 255 length
      let k := VOp2.subU32.eval 32 (VOp2.minU32.eval l 32)
      have full : (32 : Word).toNat = 32 := rfl
      have pValue : p.toNat = position.toNat % 256 := byte_amount position
      have lValue : l.toNat = length.toNat % 256 := byte_amount length
      have kValue : k.toNat = 32 - min l.toNat 32 := rest_amount l 32
      have value : ((bfeCode ⟨signed, .w32⟩).eval [a, position, length] []).1 =
          [if (VCmp.u32 .eq).eval l 0 then 0 else
            if signed then VOp2.ashrrev.eval k (VOp2.lshlrev.eval k (a.sshiftRight p.toNat))
            else VOp2.lshrrev.eval k (VOp2.lshlrev.eval k (a >>> p.toNat))] := by
        rw [← shift_right_all_word, ← shift_signed_all_word]
        cases signed
        · simp only [bfeCode, Bool.false_eq_true, ite_false]
          evaluate
          rfl
        · simp only [bfeCode, ite_true]
          evaluate
          simp only [same_select]
          rfl
      rw [value]
      simp only [value_word, equal_limit, zero, decide_eq_true_eq]
      change RegWidth.wrap .w32 (fieldValue ⟨signed, .w32⟩ a.toNat (position.toNat % 256) (length.toNat % 256)) = _
      rw [← pValue, ← lValue]
      by_cases none : l.toNat = 0
      · rw [ite_eq_left none, none, field_none]
        rfl
      · rw [ite_eq_right none]
        refine (fieldValue_eq signed .w32 a p.toNat l.toNat (by omega)).trans ?_
        have small : k.toNat % 32 = 32 - min l.toNat 32 := by omega
        cases signed
        · simp only [Bool.false_eq_true, ite_false, VOp2.eval, small, RegWidth.bits]
          rfl
        · simp only [ite_true, VOp2.eval, Ops.ashrrevI32, small, RegWidth.bits]
          rfl
  | w64 =>
    refine implements_word (by cases signed <;> decide) rfl (by cases signed <;> decide) rfl
      fun sources count => ?_
    match sources, count with
    | [low, high, position, length], _ =>
      apply word_congr
      let p := VOp2.and.eval 255 position
      let l := VOp2.and.eval 255 length
      let k := VOp2.subU32.eval 64 (VOp2.minU32.eval l 64)
      let a : BitVec 64 := high ++ low
      have full : (64 : Word).toNat = 64 := rfl
      have pValue : p.toNat = position.toNat % 256 := byte_amount position
      have lValue : l.toNat = length.toNat % 256 := byte_amount length
      have kValue : k.toNat = 64 - min l.toNat 64 := rest_amount l 64
      let result := if signed then VShift64.ashr.eval k (VShift64.lshl.eval k (a.sshiftRight p.toNat))
        else VShift64.lshr.eval k (VShift64.lshl.eval k (a >>> p.toNat))
      have value : ((bfeCode ⟨signed, .w64⟩).eval [low, high, position, length] []).1 =
          [if (VCmp.u32 .eq).eval l 0 then 0 else result.extractLsb' 0 32,
            if (VCmp.u32 .eq).eval l 0 then 0 else result.extractLsb' 32 32] := by
        simp only [result]
        rw [← shift_right_all, ← shift_signed_all]
        cases signed
        · simp only [bfeCode, Bool.false_eq_true, ite_false]
          evaluate
          simp only [join_select, join_words]
          rfl
        · simp only [bfeCode, ite_true]
          evaluate
          simp only [same_select, join_words]
          rfl
      rw [value]
      simp only [equal_limit, zero, decide_eq_true_eq]
      change RegWidth.wrap .w64 (fieldValue ⟨signed, .w64⟩ (low.toNat + 2 ^ 32 * high.toNat)
        (position.toNat % 256) (length.toNat % 256)) = _
      rw [← pValue, ← lValue, ← wide_append]
      by_cases none : l.toNat = 0
      · simp only [none, ite_true, field_none]
        rfl
      · simp only [none, ite_false]
        refine Eq.trans ?_ (wide_words result).symm
        refine (fieldValue_eq signed .w64 a p.toNat l.toNat (by omega)).trans ?_
        have small : k.toNat % 64 = 64 - min l.toNat 64 := by omega
        simp only [result]
        cases signed
        · simp only [Bool.false_eq_true, ite_false, VShift64.eval, Ops.lshrrevB64, Ops.lshlrevB64, small,
            RegWidth.bits]
          rfl
        · simp only [ite_true, VShift64.eval, Ops.ashrrevI64, Ops.lshlrevB64, small, RegWidth.bits]
          rfl

/-! ### `bfi` -/

theorem ones_bit {w : Nat} (l i : Nat) (small : l ≤ w) :
    (BitVec.allOnes w >>> (w - l)).getLsbD i = decide (i < l) := by
  rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_allOnes]
  apply decide_eq_decide.mpr
  omega

/-- Bits of the field mask, and of `a` moved to the field. -/
theorem mask_bit {w : Nat} (p l i : Nat) (bound : i < w) :
    ((BitVec.allOnes w >>> (w - min l w)) <<< p).getLsbD i = decide (p ≤ i ∧ i < p + l) := by
  rw [BitVec.getLsbD_shiftLeft]
  by_cases below : i < p
  · simp [below, show ¬p ≤ i by omega]
  · rw [ones_bit _ _ (Nat.min_le_right _ _)]
    simp only [bound, below, decide_true, decide_false, Bool.not_false, Bool.true_and]
    apply decide_eq_decide.mpr
    omega

theorem insert_bit {w : Nat} (a b mask : BitVec w) (p l i : Nat) (bound : i < w)
    (field : mask = (BitVec.allOnes w >>> (w - min l w)) <<< p) :
    ((mask &&& (a <<< p)) ||| (~~~mask &&& b)).getLsbD i =
      if p ≤ i ∧ i < p + l then a.toNat.testBit (i - p) else b.toNat.testBit i := by
  rw [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_and, BitVec.getLsbD_not, field,
    mask_bit p l i bound, BitVec.getLsbD_shiftLeft]
  by_cases inside : p ≤ i ∧ i < p + l
  · have : ¬i < p := by omega
    simp only [inside, this, bound, decide_true, decide_false, and_self, ite_true, Bool.not_true,
      Bool.not_false, Bool.true_and, Bool.false_and, Bool.or_false]
    rfl
  · simp only [inside, bound, decide_true, decide_false, ite_false, Bool.not_false, Bool.true_and,
      Bool.false_and, Bool.false_or]
    rfl

theorem shift_left_all (a : BitVec 64) (p : Word) : (if (VCmp.u32 .lt).eval p 64 then
    VShift64.lshl.eval p a else 0) = a <<< p.toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, ← shl_wide]
  split_ifs <;> rfl

theorem shift_left_all_word (a p : Word) : (if (VCmp.u32 .lt).eval p 32 then
    VOp2.lshlrev.eval p a else 0) = a <<< p.toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [shl_word, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]

theorem field_insert_expected : FieldInsertExpected := by
  intro width wide
  have zero : (0 : Word).toNat = 0 := rfl
  cases width with
  | w16 => contradiction
  | w32 =>
    refine implements_word (by decide) rfl (by decide) rfl fun sources count => ?_
    match sources, count with
    | [a, b, position, length], _ =>
      apply word_congr
      let p := VOp2.and.eval 255 position
      let l := VOp2.and.eval 255 length
      let k := VOp2.subU32.eval 32 (VOp2.minU32.eval l 32)
      let ones := if (VCmp.u32 .eq).eval l 0 then 0 else VOp2.lshrrev.eval k (-1)
      let mask := if (VCmp.u32 .lt).eval p 32 then VOp2.lshlrev.eval p ones else 0
      have value : ((bfiCode .w32).eval [a, b, position, length] []).1 =
          [Ops.bfiB32 mask (VOp2.lshlrev.eval p a) b] := by
        simp only [bfiCode]
        evaluate
        rfl
      have pValue : p.toNat = position.toNat % 256 := byte_amount position
      have lValue : l.toNat = length.toNat % 256 := byte_amount length
      have kValue : k.toNat = 32 - min l.toNat 32 := rest_amount l 32
      have onesValue : ones = BitVec.allOnes 32 >>> (32 - min l.toNat 32) := by
        simp only [ones, equal_limit, zero, decide_eq_true_eq]
        split_ifs with none
        · rw [none]
          rfl
        · change BitVec.allOnes 32 >>> (k.toNat % 32) = _
          rw [show k.toNat % 32 = 32 - min l.toNat 32 by omega]
      have maskValue : mask = (BitVec.allOnes 32 >>> (32 - min l.toNat 32)) <<< p.toNat := by
        rw [← onesValue]
        exact shift_left_all_word ones p
      -- Where the mask is empty the moved operand does not matter.
      have moved : Ops.bfiB32 mask (VOp2.lshlrev.eval p a) b =
          (mask &&& (a <<< p.toNat)) ||| (~~~mask &&& b) := by
        rw [← shift_left_all_word]
        simp only [mask]
        cases (VCmp.u32 .lt).eval p 32
        · simp [Ops.bfiB32]
        · rfl
      rw [value]
      simp only [value_word]
      apply Nat.eq_of_testBit_eq
      intro i
      rw [testBit_ofBits, moved]
      change _ = BitVec.getLsbD _ i
      by_cases bound : i < 32
      · rw [insert_bit a b mask p.toNat l.toNat i bound maskValue, pValue, lValue,
          show decide (i < RegWidth.w32.bits) = true from decide_eq_true bound, Bool.true_and]
        change (if position.toNat % 256 ≤ i ∧ i < position.toNat % 256 + length.toNat % 256 then
          a.toNat.testBit (i - position.toNat % 256) else b.toNat.testBit i) = _
        rfl
      · rw [show decide (i < RegWidth.w32.bits) = false from decide_eq_false bound, Bool.false_and,
          BitVec.getLsbD_of_ge _ _ (by omega)]
  | w64 =>
    refine implements_word (by decide) rfl (by decide) rfl fun sources count => ?_
    match sources, count with
    | [aLow, aHigh, bLow, bHigh, position, length], _ =>
      apply word_congr
      let p := VOp2.and.eval 255 position
      let l := VOp2.and.eval 255 length
      let k := VOp2.subU32.eval 64 (VOp2.minU32.eval l 64)
      let a : BitVec 64 := aHigh ++ aLow
      let b : BitVec 64 := bHigh ++ bLow
      let ones : BitVec 64 := if (VCmp.u32 .eq).eval l 0 then 0 else VShift64.lshr.eval k (BitVec.allOnes 64)
      let mask : BitVec 64 := if (VCmp.u32 .lt).eval p 64 then VShift64.lshl.eval p ones else 0
      let moved : BitVec 64 := VShift64.lshl.eval p a
      have value : ((bfiCode .w64).eval [aLow, aHigh, bLow, bHigh, position, length] []).1 =
          [Ops.bfiB32 (mask.extractLsb' 0 32) (moved.extractLsb' 0 32) bLow,
            Ops.bfiB32 (mask.extractLsb' 32 32) (moved.extractLsb' 32 32) bHigh] := by
        have low : ∀ (choice : Bool) (x : BitVec 64), (if choice then x else 0).extractLsb' 0 32 =
            if choice then x.extractLsb' 0 32 else 0 := by intro choice x; cases choice <;> rfl
        have high : ∀ (choice : Bool) (x : BitVec 64), (if choice then x else 0).extractLsb' 32 32 =
            if choice then x.extractLsb' 32 32 else 0 := by
          intro choice x
          cases choice
          · simp only [Bool.false_eq_true, ite_false]
            decide
          · rfl
        have cleared : ∀ (choice : Bool) (x : BitVec 64),
            (if choice then (0 : Word) else x.extractLsb' 32 32) ++
              (if choice then (0 : Word) else x.extractLsb' 0 32) = if choice then 0 else x := by
          intro choice x
          cases choice
          · exact join_words x
          · simp only [ite_true]
            decide
        simp only [mask, low, high]
        simp only [bfiCode]
        evaluate
        simp only [cleared]
        rfl
      have pValue : p.toNat = position.toNat % 256 := byte_amount position
      have lValue : l.toNat = length.toNat % 256 := byte_amount length
      have kValue : k.toNat = 64 - min l.toNat 64 := rest_amount l 64
      have onesValue : ones = BitVec.allOnes 64 >>> (64 - min l.toNat 64) := by
        simp only [ones, equal_limit, zero, decide_eq_true_eq]
        split_ifs with none
        · rw [none]
          rfl
        · change BitVec.allOnes 64 >>> (k.toNat % 64) = _
          rw [show k.toNat % 64 = 64 - min l.toNat 64 by omega]
      have maskValue : mask = (BitVec.allOnes 64 >>> (64 - min l.toNat 64)) <<< p.toNat := by
        rw [← onesValue]
        exact shift_left_all ones p
      have whole : Ops.bfiB32 (mask.extractLsb' 32 32) (moved.extractLsb' 32 32) bHigh ++
          Ops.bfiB32 (mask.extractLsb' 0 32) (moved.extractLsb' 0 32) bLow =
            (mask &&& (a <<< p.toNat)) ||| (~~~mask &&& b) := by
        have same : mask &&& (a <<< p.toNat) = mask &&& moved := by
          rw [← shift_left_all]
          simp only [mask, moved]
          cases (VCmp.u32 .lt).eval p 64
          · simp
          · rfl
        rw [same]
        apply BitVec.eq_of_getLsbD_eq
        intro i bound
        rw [BitVec.getLsbD_append]
        simp only [Ops.bfiB32, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
          BitVec.getLsbD_extractLsb', b, BitVec.getLsbD_append]
        by_cases first : i < 32
        · simp [first, bound]
        · simp [first, bound, show i - 32 < 32 by omega, show 32 + (i - 32) = i by omega]
      rw [value]
      have packed : RegWidth.w64.value [Ops.bfiB32 (mask.extractLsb' 0 32) (moved.extractLsb' 0 32) bLow,
          Ops.bfiB32 (mask.extractLsb' 32 32) (moved.extractLsb' 32 32) bHigh] =
            ((mask &&& (a <<< p.toNat)) ||| (~~~mask &&& b)).toNat := by
        rw [← whole, wide_append]
        rfl
      refine Eq.trans ?_ packed.symm
      apply Nat.eq_of_testBit_eq
      intro i
      rw [testBit_ofBits]
      change _ = BitVec.getLsbD _ i
      by_cases bound : i < 64
      · rw [insert_bit a b mask p.toNat l.toNat i bound maskValue, pValue, lValue,
          show decide (i < RegWidth.w64.bits) = true from decide_eq_true bound, Bool.true_and,
          show a.toNat = _ from wide_append aLow aHigh, show b.toNat = _ from wide_append bLow bHigh]
        rfl
      · rw [show decide (i < RegWidth.w64.bits) = false from decide_eq_false bound, Bool.false_and,
          BitVec.getLsbD_of_ge _ _ (by omega)]

/-! ### `prmt` -/

/-- The selectors of `prmt` as bytes. -/
def selectors (c : Word) : Word :=
  VOp3.lshlOr.eval (VOp2.and.eval 0xf000 c) 12 (VOp3.lshlOr.eval (VOp2.and.eval 0xf00 c) 8
    (VOp3.lshlOr.eval (VOp2.and.eval 0xf0 c) 4 (VOp2.and.eval 0xf c)))

theorem selectors_bit (c : Word) (j t : Nat) (byte : j < 4) (bit : t < 8) :
    (selectors c).getLsbD (8 * j + t) = (decide (t < 4) && c.getLsbD (4 * j + t)) := by
  simp only [selectors, VOp3.eval, VOp2.eval]
  interval_cases j <;> interval_cases t <;> simp

/-- 255 times a word. The product opcode cannot encode the constant. -/
theorem times_ones (y : Word) :
    VOp2.subU32.eval (VOp2.lshlrev.eval 8 y) y = VOp2.mulLoU32.eval 0xff y := by
  apply BitVec.eq_of_toNat_eq
  have small := y.isLt
  change (y <<< 8 - y).toNat = (0xff * y).toNat
  rw [BitVec.toNat_sub, BitVec.toNat_shiftLeft, BitVec.toNat_mul, Nat.shiftLeft_eq,
    show (0xff : Word).toNat = 255 from rfl]
  omega

/-- Multiplying by 255 copies bit 0 of each byte to the whole byte. -/
theorem spread_bit (y : Word) (j t : Nat) (byte : j < 4) (bit : t < 8) :
    (VOp2.mulLoU32.eval 0xff (VOp2.and.eval 0x01010101 y)).getLsbD (8 * j + t) = y.getLsbD (8 * j) := by
  have four : ∀ b0 b1 b2 b3 : Bool, ∀ j < 4, ∀ t < 8,
      ((0xff : Word) * ((if b0 then 0x1 else 0) ||| (if b1 then 0x100 else 0) |||
        (if b2 then 0x10000 else 0) ||| (if b3 then 0x1000000 else 0))).getLsbD (8 * j + t) =
          (match j with | 0 => b0 | 1 => b1 | 2 => b2 | _ => b3) := by decide
  have split : (0x01010101 : Word) &&& y = (if y.getLsbD 0 then 0x1 else 0) |||
      (if y.getLsbD 8 then 0x100 else 0) ||| (if y.getLsbD 16 then 0x10000 else 0) |||
        (if y.getLsbD 24 then 0x1000000 else 0) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i bound
    cases y0 : y.getLsbD 0 <;> cases y8 : y.getLsbD 8 <;> cases y16 : y.getLsbD 16 <;>
      cases y24 : y.getLsbD 24 <;> rw [BitVec.getLsbD_and] <;>
      interval_cases i <;> simp only [y0, y8, y16, y24, Bool.false_eq_true, ite_true, ite_false] <;>
      first
        | decide
        | (generalize BitVec.getLsbD y _ = x; cases x <;> decide)
  change ((0xff : Word) * (0x01010101 &&& y)).getLsbD (8 * j + t) = _
  rw [split, four _ _ _ _ j byte t bit]
  interval_cases j <;> rfl

theorem byte_ext {a : Word} {value : BitVec 8} (j : Nat)
    (same : ∀ t < 8, a.getLsbD (8 * j + t) = value.getLsbD t) : a.extractLsb' (8 * j) 8 = value := by
  apply BitVec.eq_of_getLsbD_eq
  intro t bound
  rw [BitVec.getLsbD_extractLsb', ← same t bound, decide_eq_true bound, Bool.true_and]

/-- Byte `j` of `b:a` by its selector. -/
def fetched (a b c : Word) (j : Nat) : BitVec 8 :=
  (b ++ a).extractLsb' (8 * (c.toNat / 16 ^ j % 8)) 8

theorem selector_byte (c : Word) (j : Nat) (byte : j < 4) :
    ((VOp2.and.eval 0x07070707 (selectors c)).extractLsb' (8 * j) 8).toNat = c.toNat / 16 ^ j % 8 := by
  have bits : (VOp2.and.eval 0x07070707 (selectors c)).extractLsb' (8 * j) 8 =
      (c.extractLsb' (4 * j) 3).setWidth 8 := by
    apply byte_ext
    intro t bound
    change ((0x07070707 : Word) &&& selectors c).getLsbD _ = _
    rw [BitVec.getLsbD_and, selectors_bit c j t byte bound, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
    have mask : (0x07070707 : Word).getLsbD (8 * j + t) = decide (t < 3) := by
      interval_cases j <;> interval_cases t <;> decide
    rw [mask]
    by_cases low : t < 3
    · simp [low, bound, show t < 4 by omega]
    · simp [low]
  rw [bits, BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow,
    show 16 ^ j = 2 ^ (4 * j) by rw [Nat.pow_mul]]
  have := Nat.mod_lt (c.toNat / 2 ^ (4 * j)) (by norm_num : 0 < 2 ^ 3)
  omega

theorem perm_byte (a b c : Word) (j : Nat) (byte : j < 4) :
    (VOp3.perm.eval b a (VOp2.and.eval 0x07070707 (selectors c))).extractLsb' (8 * j) 8 = fetched a b c j := by
  have select : ∀ k < 4, permByte b a ((VOp2.and.eval 0x07070707 (selectors c)).extractLsb' (8 * k) 8) =
      fetched a b c k := by
    intro k bound
    have value := selector_byte c k bound
    have small := Nat.mod_lt (c.toNat / 16 ^ k) (by norm_num : 0 < 8)
    simp only [permByte, value]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rfl
  change (permByte b a ((VOp2.and.eval 0x07070707 (selectors c)).extractLsb' (8 * 3) 8) ++
    permByte b a ((VOp2.and.eval 0x07070707 (selectors c)).extractLsb' (8 * 2) 8) ++
    permByte b a ((VOp2.and.eval 0x07070707 (selectors c)).extractLsb' (8 * 1) 8) ++
    permByte b a ((VOp2.and.eval 0x07070707 (selectors c)).extractLsb' (8 * 0) 8)).extractLsb' (8 * j) 8 = _
  rw [select 0 (by omega), select 1 (by omega), select 2 (by omega), select 3 (by omega)]
  apply BitVec.eq_of_getLsbD_eq
  intro t bound
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, BitVec.getLsbD_append, BitVec.getLsbD_append]
  interval_cases j <;> interval_cases t <;> simp [-BitVec.getLsbD_eq_getElem]

/-- What `prmtCode` leaves in byte `j`. -/
theorem permuted_byte (a b c : Word) (j : Nat) (byte : j < 4) :
    let bytes := VOp3.perm.eval b a (VOp2.and.eval 0x07070707 (selectors c))
    (Ops.bfiB32 (VOp2.mulLoU32.eval 0xff (VOp2.and.eval 0x01010101 (VOp2.lshrrev.eval 3 (selectors c))))
      (VOp2.mulLoU32.eval 0xff (VOp2.and.eval 0x01010101 (VOp2.lshrrev.eval 7 bytes))) bytes).extractLsb'
        (8 * j) 8 =
      if 8 ≤ c.toNat / 16 ^ j % 16 then (if 128 ≤ (fetched a b c j).toNat then 255 else 0) else fetched a b c j := by
  intro bytes
  apply byte_ext
  intro t bound
  have fetchedBit : ∀ s < 8, bytes.getLsbD (8 * j + s) = (fetched a b c j).getLsbD s := by
    intro s small
    rw [← perm_byte a b c j byte, BitVec.getLsbD_extractLsb', decide_eq_true small, Bool.true_and]
  have replicate : (VOp2.lshrrev.eval 3 (selectors c)).getLsbD (8 * j) =
      decide (8 ≤ c.toNat / 16 ^ j % 16) := by
    change (selectors c >>> 3).getLsbD (8 * j) = _
    rw [BitVec.getLsbD_ushiftRight, Nat.add_comm, selectors_bit c j 3 byte (by omega)]
    change (true && c.toNat.testBit (4 * j + 3)) = _
    have top := sign_bit 3 (c.toNat / 2 ^ (4 * j) % 16) (Nat.mod_lt _ (by norm_num))
    rw [show (2 : Nat) ^ 3 = 8 from rfl] at top
    rw [Bool.true_and, show 16 ^ j = 2 ^ (4 * j) by rw [Nat.pow_mul], ← top, show (16 : Nat) = 2 ^ 4 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
    simp [Nat.add_comm]
  have sign : (VOp2.lshrrev.eval 7 bytes).getLsbD (8 * j) = decide (128 ≤ (fetched a b c j).toNat) := by
    change (bytes >>> 7).getLsbD (8 * j) = _
    rw [BitVec.getLsbD_ushiftRight, Nat.add_comm, fetchedBit 7 (by omega)]
    exact sign_bit 7 (fetched a b c j).toNat (fetched a b c j).isLt
  have inside : 8 * j + t < 32 := by omega
  rw [Ops.bfiB32, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_and, BitVec.getLsbD_not,
    spread_bit _ j t byte bound, spread_bit _ j t byte bound, replicate, sign, fetchedBit t bound]
  have ones : (255 : BitVec 8).getLsbD t = true := by interval_cases t <;> rfl
  have none : (0 : BitVec 8).getLsbD t = false := by interval_cases t <;> rfl
  by_cases copy : 8 ≤ c.toNat / 16 ^ j % 16 <;> by_cases high : 128 ≤ (fetched a b c j).toNat <;>
    simp only [copy, high, inside, decide_true, decide_false, ite_true, ite_false, ones, none, Bool.not_true,
      Bool.not_false, Bool.true_and, Bool.false_and, Bool.or_false, Bool.false_or]

theorem fetched_nat (a b c : Word) (j : Nat) : (fetched a b c j).toNat =
    (b.toNat * 2 ^ 32 + a.toNat) / 256 ^ (c.toNat / 16 ^ j % 16 % 8) % 256 := by
  rw [fetched, BitVec.extractLsb'_toNat, Ops.toNat_append_word, Nat.shiftRight_eq_div_pow,
    Nat.mod_mod_of_dvd _ (by norm_num : 8 ∣ 16), Nat.pow_mul]

theorem sum_bytes (byte : Nat → Nat) : (List.range 4).foldl (init := 0) (fun sum i => sum + byte i * 256 ^ i) =
    byte 0 * 256 ^ 0 + byte 1 * 256 ^ 1 + byte 2 * 256 ^ 2 + byte 3 * 256 ^ 3 := by
  have range : List.range 4 = [0, 1, 2, 3] := by decide
  rw [range, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, Nat.zero_add]

theorem bytes_value (a : Word) : a.toNat = (a.extractLsb' (8 * 0) 8).toNat * 256 ^ 0 +
    (a.extractLsb' (8 * 1) 8).toNat * 256 ^ 1 + (a.extractLsb' (8 * 2) 8).toNat * 256 ^ 2 +
      (a.extractLsb' (8 * 3) 8).toNat * 256 ^ 3 := by
  have := a.isLt
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  omega

theorem permute_bytes_expected : PermuteBytesExpected := by
  refine implements_word (by decide) rfl (by decide) rfl fun sources count => ?_
  match sources, count with
  | [a, b, c], _ =>
    apply word_congr
    let bytes := VOp3.perm.eval b a (VOp2.and.eval 0x07070707 (selectors c))
    let result := Ops.bfiB32
      (VOp2.mulLoU32.eval 0xff (VOp2.and.eval 0x01010101 (VOp2.lshrrev.eval 3 (selectors c))))
      (VOp2.mulLoU32.eval 0xff (VOp2.and.eval 0x01010101 (VOp2.lshrrev.eval 7 bytes))) bytes
    have value : (prmtCode.eval [a, b, c] []).1 = [result] := by
      simp only [prmtCode]
      evaluate
      simp only [times_ones]
      rfl
    have part : ∀ j < 4, (result.extractLsb' (8 * j) 8).toNat =
        let byte := (b.toNat * 2 ^ 32 + a.toNat) / 256 ^ (c.toNat / 16 ^ j % 16 % 8) % 256
        if c.toNat / 16 ^ j % 16 ≥ 8 then (if byte ≥ 128 then 255 else 0) else byte := by
      intro j small
      rw [show result.extractLsb' (8 * j) 8 = _ from permuted_byte a b c j small, apply_ite BitVec.toNat,
        apply_ite BitVec.toNat, fetched_nat]
      rfl
    rw [value]
    simp only [value_word]
    rw [bytes_value result, part 0 (by omega), part 1 (by omega), part 2 (by omega), part 3 (by omega)]
    exact sum_bytes fun j =>
      let byte := (b.toNat * 2 ^ 32 + a.toNat) / 256 ^ (c.toNat / 16 ^ j % 16 % 8) % 256
      if c.toNat / 16 ^ j % 16 ≥ 8 then (if byte ≥ 128 then 255 else 0) else byte

end AMDGPU.Lowering.Rows
