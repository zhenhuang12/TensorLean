import AMDGPU.Semantics.FloatOps
import AMDGPU.Lowering.Instr.OpsSpec
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace AMDGPU.Lowering.Ops

theorem toNat_append_word (high low : Word) :
    (high ++ low).toNat = high.toNat * 2 ^ 32 + low.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt low.isLt, Nat.shiftLeft_eq]

theorem sub_expected : SubExpected := by
  intro a b
  refine ⟨BitVec.toInt_sub .., by simp [subU32, BitVec.toInt_neg], ?_⟩
  have bound := a.isLt
  have zero : (0 : Word).toNat = 0 := rfl
  have negated : (0 - a).toNat = (2 ^ 32 - a.toNat) % 2 ^ 32 := by
    rw [BitVec.toNat_sub, zero, Nat.add_zero]
  simp only [maxI32, subU32, BitVec.sle, decide_eq_true_eq, BitVec.toInt_eq_toNat_cond, negated,
    apply_ite BitVec.toNat]
  split_ifs <;> omega

theorem not_expected : NotExpected := by
  refine ⟨fun a i bound => ?_, fun a i bound => ?_, fun a b i => BitVec.getLsbD_xor⟩
  · simp [notB32, bound]
  · simp [sNotB64, bound]

theorem min_max_expected : MinMaxExpected := by
  intro a b
  simp only [minI32, maxI32, minU32, maxU32, BitVec.slt, BitVec.sle, BitVec.ult, BitVec.ule,
    decide_eq_true_eq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> split <;> omega

theorem compare_expected : CompareExpected := by
  intro a b
  have int : a.toInt = b.toInt ↔ a = b := BitVec.toInt_inj
  have nat : a.toNat = b.toNat ↔ a = b := BitVec.toNat_inj
  refine ⟨rfl, ?_, rfl, rfl, ?_, rfl, rfl, ?_, rfl, rfl, ?_, rfl⟩ <;>
    by_cases same : a = b <;> simp [cmpI32, cmpU32, same, int, nat]

theorem min_amount (amount limit : Word) :
    (minU32 amount limit).toNat = min amount.toNat limit.toNat := (min_max_expected _ _).2.2.1

/-- Shifting out every bit leaves the sign. -/
theorem sign_quotient (a : Int) (width shift : Nat) (low : -2 ^ width ≤ a) (high : a < 2 ^ width)
    (large : width ≤ shift) : a / 2 ^ shift = a / 2 ^ width := by
  have power : (2 : Int) ^ width ≤ 2 ^ shift := pow_le_pow_right₀ (by norm_num) large
  have positive : (0 : Int) < 2 ^ width := by positivity
  rcases lt_or_ge a 0 with negative | nonneg
  · rw [Int.ediv_eq_neg_one_of_neg_of_le negative (by linarith),
      Int.ediv_eq_neg_one_of_neg_of_le negative (by linarith)]
  · rw [Int.ediv_eq_zero_of_lt nonneg (by linarith), Int.ediv_eq_zero_of_lt nonneg high]

theorem shr_signed_expected : ShrSignedExpected := by
  refine ⟨fun a amount => ?_, by decide⟩
  have limit : (31 : Word).toNat = 31 := rfl
  have bound : (minU32 amount 31).toNat % 32 = min amount.toNat 31 := by
    rw [min_amount, limit]; omega
  rw [ashrrevI32, bound, BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
  rcases Nat.le_total amount.toNat 31 with small | large
  · rw [Nat.min_eq_left small]; norm_cast
  · rw [Nat.min_eq_right large]
    have low := BitVec.le_toInt a
    have high := BitVec.toInt_lt (x := a)
    exact_mod_cast (sign_quotient a.toInt 31 amount.toNat (by simpa using low) (by simpa using high)
      large).symm

theorem wide_shift_expected : WideShiftExpected := by
  refine ⟨fun amount a small => ?_, fun amount a => ?_, by decide, by decide⟩
  · have same : amount.toNat % 64 = amount.toNat := Nat.mod_eq_of_lt small
    exact ⟨by rw [lshlrevB64, same, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq],
      by rw [lshrrevB64, same, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]⟩
  · have limit : (63 : Word).toNat = 63 := rfl
    have bound : (minU32 amount 63).toNat % 64 = min amount.toNat 63 := by
      rw [min_amount, limit]; omega
    rw [ashrrevI64, bound, BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
    rcases Nat.le_total amount.toNat 63 with small | large
    · rw [Nat.min_eq_left small]; norm_cast
    · rw [Nat.min_eq_right large]
      have low := BitVec.le_toInt a
      have high := BitVec.toInt_lt (x := a)
      exact_mod_cast (sign_quotient a.toInt 63 amount.toNat (by simpa using low)
        (by simpa using high) large).symm

theorem product_bounds (a b : Word) :
    -2 ^ 62 ≤ a.toInt * b.toInt ∧ a.toInt * b.toInt ≤ 2 ^ 62 := by
  have lowA := BitVec.le_toInt a
  have highA := BitVec.toInt_lt (x := a)
  have lowB := BitVec.le_toInt b
  have highB := BitVec.toInt_lt (x := b)
  norm_num at lowA highA lowB highB
  constructor <;> nlinarith

theorem wide_multiply_expected : WideMultiplyExpected := by
  intro a b
  have small : a.toNat * b.toNat < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul'' a.isLt b.isLt
  have high : (mulHiU32 a b).toNat = a.toNat * b.toNat / 2 ^ 32 := by
    rw [mulHiU32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul small)]
  refine ⟨high, ?_, ?_, fun c => ?_⟩
  · obtain ⟨low, top⟩ := product_bounds a b
    rw [mulHiI32, BitVec.toInt_ofInt]
    apply Int.bmod_eq_of_le <;> omega
  · rw [toNat_append_word, high, VOp2.eval, BitVec.toNat_mul]
    exact Nat.div_add_mod' _ _
  · rw [madI64I32, BitVec.toInt_add, BitVec.toInt_mul,
      BitVec.toInt_signExtend_of_le (by omega), BitVec.toInt_signExtend_of_le (by omega),
      Int.bmod_add_bmod]

theorem flag_toNat (condition : Prop) [Decidable condition] :
    (decide condition).toNat = if condition then 1 else 0 := by
  by_cases holds : condition <;> simp [holds]

theorem carry_expected : CarryExpected := by
  intro a b flag
  have boundA := a.isLt
  have boundB := b.isLt
  have small := Bool.toNat_le flag
  simp only [addcU32, subbU32, flag_toNat, BitVec.toNat_sub, BitVec.toNat_ofNat]
  generalize flag.toNat = bit at *
  constructor <;> split <;> omega

theorem wide_add_expected : WideAddExpected := by
  intro aHigh aLow bHigh bLow
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, toNat_append_word, toNat_append_word, toNat_append_word]
  have low := (carry_expected aLow bLow false).1
  have high := (carry_expected aHigh bHigh (addcU32 aLow bLow false).2).1
  have boundLow := (addcU32 aLow bLow false).1.isLt
  have boundHigh := (addcU32 aHigh bHigh (addcU32 aLow bLow false).2).1.isLt
  simp only [Bool.toNat_false, Nat.add_zero] at low
  omega

theorem popc_expected : PopcExpected := by
  intro a high
  have count : ∀ word : Word, (List.range 32).countP word.getLsbD ≤ 32 := fun word =>
    (List.countP_le_length).trans (by simp)
  have first := count a
  have second := count high
  have low : (bcntU32B32 a 0).toNat = (List.range 32).countP a.getLsbD := by
    rw [bcntU32B32, BitVec.toNat_add, BitVec.toNat_ofNat]
    have zero : (0 : Word).toNat = 0 := rfl
    omega
  refine ⟨low, ?_⟩
  rw [bcntU32B32, BitVec.toNat_add, BitVec.toNat_ofNat, low]
  omega

/-- The first one bit from the top is at `Nat.log2`. -/
theorem find_top (a : Word) (nonzero : a ≠ 0) :
    (List.range 32).find? (fun i => a.getLsbD (31 - i)) = some (31 - a.toNat.log2) := by
  have positive : a.toNat ≠ 0 := fun zero => nonzero (BitVec.eq_of_toNat_eq zero)
  have bound : a.toNat.log2 < 32 := (Nat.log2_lt positive).mpr a.isLt
  rw [List.find?_range_eq_some]
  refine ⟨?_, by simp; omega, fun j before => ?_⟩
  · have back : 31 - (31 - a.toNat.log2) = a.toNat.log2 := by omega
    rw [back, BitVec.getLsbD, Nat.testBit_log2 positive]
  · have above : a.toNat < 2 ^ (31 - j) := (Nat.log2_lt positive).mp (by omega)
    simp [BitVec.getLsbD, Nat.testBit_lt_two_pow above]

theorem ffbh_zero : ffbhU32 0 = BitVec.allOnes 32 := by decide

theorem leading_zeros_expected : LeadingZerosExpected := by
  intro a
  rw [min_amount]
  by_cases zero : a = 0
  · subst zero
    rw [ffbh_zero]
    decide
  · have value : (ffbhU32 a).toNat = 31 - a.toNat.log2 := by
      rw [ffbhU32, find_top a zero, BitVec.toNat_ofNat]
      omega
    have limit : (32 : Word).toNat = 32 := rfl
    rw [value, limit, ite_eq_right zero, ite_eq_right zero]
    omega

theorem find_congr {α : Type} (p q : α → Bool) (list : List α)
    (agree : ∀ x ∈ list, p x = q x) : list.find? p = list.find? q := by
  induction list with
  | nil => rfl
  | cons x list ih =>
    rw [List.find?_cons, List.find?_cons, agree x (by simp),
      ih fun y member => agree y (List.mem_cons_of_mem _ member)]

theorem leading_signs_expected : LeadingSignsExpected := by
  intro a
  have same : ∀ i, 1 ≤ i → i < 32 →
      (if a.getLsbD 31 then ~~~a else a).getLsbD (31 - i) =
        (a.getLsbD (31 - i) != a.getLsbD 31) := by
    intro i _ _
    have : 31 - i < 32 := by omega
    cases sign : a.getLsbD 31 <;> simp [-BitVec.getLsbD_eq_getElem, this]
  have top : (if a.getLsbD 31 then ~~~a else a).getLsbD 31 = false := by
    cases sign : a.getLsbD 31 <;> simp [-BitVec.getLsbD_eq_getElem, sign]
  have range : List.range 32 = 0 :: List.range' 1 31 := by decide
  rw [ffbhI32, ffbhU32, range, List.find?_cons, Nat.sub_zero, top]
  have agree : (List.range' 1 31).find? (fun i => a.getLsbD (31 - i) != a.getLsbD 31) =
      (List.range' 1 31).find?
        (fun i => (if a.getLsbD 31 then ~~~a else a).getLsbD (31 - i)) := by
    refine find_congr _ _ _ fun i member => ?_
    simp only [List.mem_range'_1] at member
    rw [same i (by omega) (by omega)]
  rw [agree]

theorem bfe_expected : BfeExpected := by
  refine ⟨fun a offset size smallOffset smallSize => ?_, by decide⟩
  have first : offset.toNat % 32 = offset.toNat := Nat.mod_eq_of_lt smallOffset
  have second : size.toNat % 32 = size.toNat := Nat.mod_eq_of_lt smallSize
  have power : 2 ^ size.toNat < 2 ^ 32 := Nat.pow_lt_pow_right (by omega) smallSize
  have positive : 0 < 2 ^ size.toNat := Nat.two_pow_pos _
  have mask : (((1 : Word) <<< size.toNat) - 1).toNat = 2 ^ size.toNat - 1 := by
    rw [BitVec.toNat_sub, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    have one : (1 : Word).toNat = 1 := rfl
    rw [one, Nat.one_mul, Nat.mod_eq_of_lt power]
    omega
  rw [bfeU32, first, second, BitVec.toNat_and, mask, Nat.and_two_pow_sub_one_eq_mod,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem bfi_expected : BfiExpected := by
  intro mask a b position length field i bound
  rw [bfiB32, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_and, BitVec.getLsbD_not,
    field i bound, BitVec.getLsbD_shiftLeft]
  by_cases inside : position ≤ i ∧ i < position + length
  · have : ¬i < position := by omega
    simp [-BitVec.getLsbD_eq_getElem, inside, bound, this]
  · simp [-BitVec.getLsbD_eq_getElem, inside, bound]

theorem alignbit_value (high low amount : Word) : (alignbitB32 high low amount).toNat =
    (high.toNat * 2 ^ 32 + low.toNat) / 2 ^ (amount.toNat % 32) % 2 ^ 32 := by
  simp only [alignbitB32, BitVec.extractLsb'_toNat, BitVec.toNat_ushiftRight, toNat_append_word,
    Nat.shiftRight_eq_div_pow, Nat.pow_zero, Nat.div_one]

theorem funnel_expected : FunnelExpected := by
  intro low high amount
  refine ⟨alignbit_value high low amount, fun nonzero => ?_⟩
  have opposite : (subU32 0 amount).toNat % 32 = 32 - amount.toNat % 32 := by
    have := amount.isLt
    have zero : (0 : Word).toNat = 0 := rfl
    rw [subU32, BitVec.toNat_sub, zero]
    omega
  rw [alignbit_value, opposite]
  generalize high.toNat * 2 ^ 32 + low.toNat = value
  congr 1
  have split : 2 ^ 32 = 2 ^ (32 - amount.toNat % 32) * 2 ^ (amount.toNat % 32) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  conv_rhs => rw [split]
  exact (Nat.mul_div_mul_right _ _ (Nat.two_pow_pos _)).symm

theorem halves_low (high low : BitVec 16) : (high ++ low).extractLsb' 0 16 = low := by
  apply BitVec.eq_of_getLsbD_eq
  intro i bound
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [bound]

theorem halves_high (high low : BitVec 16) : (high ++ low).extractLsb' 16 16 = high := by
  apply BitVec.eq_of_getLsbD_eq
  intro i bound
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [bound]

theorem halves_expected : HalvesExpected := fun _ _ =>
  ⟨halves_low .., halves_high .., halves_low .., halves_high ..⟩

theorem less_irrefl (a : Value) : Value.less a a = false := by
  cases a with
  | nan => rfl
  | inf negative => cases negative <;> rfl
  | finite => simp [Value.less]

theorem less_asymm (a b : Value) (less : Value.less a b = true) : Value.less b a = false := by
  cases a with
  | nan => cases less
  | inf negative =>
    cases b with
    | inf other => cases negative <;> cases other <;> first | rfl | cases less
    | _ => cases negative <;> first | rfl | cases less
  | finite =>
    cases b with
    | nan => cases less
    | inf negative => cases negative <;> simp_all [Value.less]
    | finite => simp only [Value.less, decide_eq_true_eq, decide_eq_false_iff_not] at *; linarith

theorem zeros_equal : Value.less (F32.decode 0) (F32.decode negativeZero) = false ∧
    Value.less (F32.decode negativeZero) (F32.decode 0) = false := by
  constructor <;> simp [Value.less, F32.decode, negativeZero, F32.signed]

theorem signaling_number {a : Word} (number : isNaN a = false) : isSignalingNaN a = false := by
  rw [isSignalingNaN, number, Bool.false_and]

theorem min_float_expected : MinFloatExpected := by
  refine ⟨fun b number a nan => ?_, fun ieee => ?_, fun ieee a b numberA numberB => ?_, ?_⟩
  · simp [minF32, nan, number]
  · have zero : isNaN 0 = false := by simp [isNaN, F32.decode]
    have negative : isNaN negativeZero = false := by simp [isNaN, F32.decode, negativeZero]
    have different : (0 : Word) ≠ negativeZero := by decide
    simp only [minF32, signaling_number zero, signaling_number negative, zero, negative,
      Bool.and_false, Bool.false_eq_true, ite_false, ite_true, different.symm, and_self, false_and]
  · simp only [minF32, signaling_number numberA, signaling_number numberB, numberA, numberB,
      Bool.and_false, Bool.false_eq_true, ite_false]
    split
    · rename_i zeros
      rw [zeros.1, zeros.2]
      exact ⟨Or.inr rfl, zeros_equal.1, less_irrefl _⟩
    · split
      · rename_i zeros
        rw [zeros.1, zeros.2]
        exact ⟨Or.inl rfl, less_irrefl _, zeros_equal.1⟩
      · split
        · rename_i less
          exact ⟨Or.inl rfl, less_irrefl _, less_asymm _ _ less⟩
        · rename_i notLess
          exact ⟨Or.inr rfl, Bool.eq_false_iff.mpr notLess, less_irrefl _⟩
  · -- setting a mantissa bit of a NaN keeps it a NaN
    have quieted (word : Word) (nan : isNaN word = true) : isNaN (word ||| 0x00400000) = true := by
      simp only [isNaN, decide_eq_true_eq] at nan ⊢
      exact F32.decode_quiet nan
    intro a b signaling
    have nan {word : Word} (h : isSignalingNaN word = true) : isNaN word = true := by
      rw [isSignalingNaN, Bool.and_eq_true] at h
      exact h.1
    unfold minF32
    simp only [Bool.true_and]
    split_ifs with first second
    · exact quieted a (nan first)
    · exact quieted b (nan second)
    all_goals simp_all

end AMDGPU.Lowering.Ops
