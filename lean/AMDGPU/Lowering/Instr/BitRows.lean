import AMDGPU.Lowering.Instr.ShiftRows

/-! Proofs for the PTX `popc`, `clz`, `bfind` and `lop3`. -/

namespace AMDGPU.Lowering.Rows

/-! ### `popc` -/

theorem onesBelow_word (a : Word) : onesBelow 32 a.toNat = (List.range 32).countP a.getLsbD := rfl

theorem onesBelow_wide (low high : Word) :
    onesBelow 64 (low.toNat + 2 ^ 32 * high.toNat) = onesBelow 32 low.toNat + onesBelow 32 high.toNat := by
  have range : List.range 64 = List.range 32 ++ (List.range 32).map (32 + ·) := by decide
  rw [onesBelow, range, List.countP_append, List.countP_map]
  congr 1
  · apply List.countP_congr
    intro i member
    rw [Nat.add_comm, Nat.testBit_two_pow_mul_add _ low.isLt, ite_eq_left (List.mem_range.mp member)]
  · apply List.countP_congr
    intro i _
    rw [Function.comp, Nat.add_comm low.toNat, Nat.testBit_two_pow_mul_add _ low.isLt,
      ite_eq_right (by omega), Nat.add_sub_cancel_left]

theorem population_expected : PopulationExpected := by
  intro width wide
  cases width with
  | w16 => contradiction
  | w32 =>
    refine implements_word (by decide) rfl (by decide) rfl fun sources count => ?_
    match sources, count with
    | [a], _ =>
      apply word_congr
      have value : ((popcCode .w32).eval [a] []).1 = [Ops.bcntU32B32 a 0] := by
        simp only [popcCode]
        evaluate
        rfl
      rw [value, value_word]
      exact (Ops.popc_expected a 0).1.symm
  | w64 =>
    refine implements_word (by decide) rfl (by decide) rfl fun sources count => ?_
    match sources, count with
    | [low, high], _ =>
      apply word_congr
      have value : ((popcCode .w64).eval [low, high] []).1 =
          [Ops.bcntU32B32 high (Ops.bcntU32B32 low 0)] := by
        simp only [popcCode]
        evaluate
        rfl
      rw [value, value_word]
      exact (onesBelow_wide low high).trans (Ops.popc_expected low high).2.symm

/-! ### `clz`, `bfind` -/

theorem log2_wide (low high : Word) (nonzero : high ≠ 0) :
    (low.toNat + 2 ^ 32 * high.toNat).log2 = 32 + high.toNat.log2 := by
  have positive : high.toNat ≠ 0 := fun zero => nonzero (BitVec.eq_of_toNat_eq zero)
  have least := Nat.log2_self_le positive
  have most := Nat.lt_log2_self (n := high.toNat)
  have := low.isLt
  rw [Nat.log2_eq_iff (by omega)]
  have scale : ∀ k, 2 ^ (32 + k) = 2 ^ 32 * 2 ^ k := fun k => Nat.pow_add 2 32 k
  rw [Nat.add_assoc, scale, scale]
  constructor
  · exact (Nat.mul_le_mul_left _ least).trans (Nat.le_add_left _ _)
  · generalize 2 ^ (high.toNat.log2 + 1) = top at *
    omega


theorem log2_word (a : Word) : a.toNat.log2 < 32 := by
  by_cases zero : a.toNat = 0
  · rw [zero]; decide
  · exact (Nat.log2_lt zero).mpr a.isLt

theorem toNat_zero (a : Word) : a = 0 ↔ a.toNat = 0 :=
  ⟨fun same => by rw [same]; rfl, fun same => BitVec.eq_of_toNat_eq same⟩

theorem zeros_wide (low high : Word) : (Ops.minU32 (Ops.ffbhU32 high)
    (Ops.minU32 (Ops.ffbhU32 low) 32 + 32)).toNat =
      if low.toNat + 2 ^ 32 * high.toNat = 0 then 64
      else 63 - (low.toNat + 2 ^ 32 * high.toNat).log2 := by
  have limit : (32 : Word).toNat = 32 := rfl
  have first := (Ops.leading_zeros_expected low).1
  have second := (Ops.leading_zeros_expected high).2
  have boundLow := log2_word low
  have boundHigh := log2_word high
  rw [Ops.min_amount, BitVec.toNat_add, first, second, limit]
  by_cases high0 : high = 0
  · subst high0
    have zero : (0 : Word).toNat = 0 := rfl
    simp only [zero, ite_true, Nat.mul_zero, Nat.add_zero, toNat_zero]
    split_ifs <;> omega
  · have positive : high.toNat ≠ 0 := fun zero => high0 ((toNat_zero high).mpr zero)
    have sum : low.toNat + 2 ^ 32 * high.toNat ≠ 0 := by omega
    rw [log2_wide low high high0, ite_eq_right high0, ite_eq_right sum]
    split_ifs <;> omega

theorem count_zeros_expected : CountZerosExpected := by
  intro width wide
  cases width with
  | w16 => contradiction
  | w32 =>
    refine implements_word (by decide) rfl (by decide) rfl fun sources count => ?_
    match sources, count with
    | [a], _ =>
      apply word_congr
      have value : ((clzCode .w32).eval [a] []).1 = [Ops.minU32 (Ops.ffbhU32 a) 32] := by
        simp only [clzCode]
        evaluate
        rfl
      rw [value, value_word (Ops.minU32 _ _), (Ops.leading_zeros_expected a).1]
      simp only [toNat_zero]
      rfl
  | w64 =>
    refine implements_word (by decide) rfl (by decide) rfl fun sources count => ?_
    match sources, count with
    | [low, high], _ =>
      apply word_congr
      have value : ((clzCode .w64).eval [low, high] []).1 =
          [Ops.minU32 (Ops.ffbhU32 high) (Ops.minU32 (Ops.ffbhU32 low) 32 + 32)] := by
        simp only [clzCode]
        evaluate
        rfl
      rw [value, value_word, zeros_wide]
      rfl

/-- The bits that differ from the sign, for a signed type. -/
def signless (signed : Bool) (sign a : Word) : Word :=
  VOp2.xor.eval a (VOp2.and.eval (VOp2.ashrrev.eval 31 sign) (if signed then -1 else 0))

theorem signless_value (signed : Bool) (sign a : Word) : (signless signed sign a).toNat =
    if signed ∧ 2 ^ 31 ≤ sign.toNat then 2 ^ 32 - 1 - a.toNat else a.toNat := by
  have mask : VOp2.and.eval (VOp2.ashrrev.eval 31 sign) (if signed then -1 else 0) =
      if signed ∧ 2 ^ 31 ≤ sign.toNat then BitVec.allOnes 32 else 0 := by
    apply BitVec.eq_of_toNat_eq
    rw [sign_select]
    cases signed <;> by_cases negative : 2 ^ 31 ≤ sign.toNat <;>
      simp only [negative, Bool.false_eq_true, false_and, true_and, ite_true, ite_false] <;> rfl
  rw [signless, mask]
  split_ifs
  · change (a ^^^ BitVec.allOnes 32).toNat = _
    rw [BitVec.xor_allOnes, BitVec.toNat_not]
  · change (a ^^^ 0).toNat = _
    simp

theorem sign_bit (width value : Nat) (small : value < 2 ^ (width + 1)) :
    value.testBit width = decide (2 ^ width ≤ value) := by
  have power : 2 ^ (width + 1) = 2 * 2 ^ width := by rw [Nat.pow_succ, Nat.mul_comm]
  rw [Nat.testBit_eq_decide_div_mod_eq]
  apply decide_eq_decide.mpr
  have positive := Nat.two_pow_pos width
  constructor
  · intro odd
    by_contra below
    rw [Nat.div_eq_of_lt (by omega)] at odd
    omega
  · intro above
    have quotient : value / 2 ^ width = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [quotient]

/-- What follows the search: the position, or -1 for no bit. -/
theorem find_result (shiftAmount : Bool) (zeros top : Word) (bits width : Nat) (small : width ≤ 128)
    (last : top.toNat = width - 1) (positive : 0 < width) (inside : bits < 2 ^ width)
    (found : bits ≠ 0 → zeros.toNat = width - 1 - bits.log2) :
    (if bits = 0 then (-1 : Word) else if shiftAmount then zeros else VOp2.subU32.eval top zeros).toNat =
      if bits = 0 then 0xffffffff else if shiftAmount then width - 1 - bits.log2 else bits.log2 := by
  by_cases none : bits = 0
  · rw [ite_eq_left none, ite_eq_left none]
    rfl
  · have bound := (Nat.log2_lt none).mpr inside
    have value := found none
    rw [ite_eq_right none, ite_eq_right none]
    cases shiftAmount
    · simp only [Bool.false_eq_true, ite_false]
      change (top - zeros).toNat = _
      rw [BitVec.toNat_sub]
      omega
    · exact value

theorem find_bit_expected : FindBitExpected := by
  rintro ⟨signed, width⟩ shiftAmount wide
  cases width with
  | w16 => contradiction
  | w32 =>
    refine implements_word (by cases signed <;> cases shiftAmount <;> decide) rfl
      (by cases signed <;> cases shiftAmount <;> decide) rfl fun sources count => ?_
    match sources, count with
    | [a], _ =>
      apply word_congr
      have value : ((bfindCode ⟨signed, .w32⟩ shiftAmount).eval [a] []).1 =
          [if (VCmp.u32 .eq).eval (signless signed a a) 0 then -1
            else if shiftAmount then Ops.ffbhU32 (signless signed a a)
            else VOp2.subU32.eval 31 (Ops.ffbhU32 (signless signed a a))] := by
        simp only [bfindCode, signless]
        cases shiftAmount <;> evaluate <;> rfl
      have bits := signless_value signed a a
      have zeros := (Ops.leading_zeros_expected (signless signed a a)).2
      have result := find_result shiftAmount (Ops.ffbhU32 (signless signed a a)) 31
        (signless signed a a).toNat 32 (by omega) rfl (by omega) (signless signed a a).isLt (by
          intro nonzero
          rw [zeros, ite_eq_right fun same => nonzero ((toNat_zero _).mp same)])
      have sign : a.toNat.testBit (RegWidth.w32.bits - 1) = decide (2 ^ 31 ≤ a.toNat) := sign_bit 31 a.toNat a.isLt
      have zero : (0 : Word).toNat = 0 := rfl
      rw [value]
      simp only [value_word, equal_limit, zero, decide_eq_true_eq]
      rw [result, bits]
      simp only [sign, decide_eq_true_eq]
      rfl
  | w64 =>
    refine implements_word (by cases signed <;> cases shiftAmount <;> decide) rfl
      (by cases signed <;> cases shiftAmount <;> decide) rfl fun sources count => ?_
    match sources, count with
    | [low, high], _ =>
      apply word_congr
      let x := signless signed high low
      let y := signless signed high high
      let zeros := Ops.minU32 (Ops.ffbhU32 y) (Ops.minU32 (Ops.ffbhU32 x) 32 + 32)
      have value : ((bfindCode ⟨signed, .w64⟩ shiftAmount).eval [low, high] []).1 =
          [if (VCmp.u32 .eq).eval zeros 64 then -1
            else if shiftAmount then zeros else VOp2.subU32.eval 63 zeros] := by
        simp only [bfindCode, zeros, x, y, signless]
        cases shiftAmount <;> evaluate <;> rfl
      have lowBits := signless_value signed high low
      have highBits := signless_value signed high high
      have zerosValue : zeros.toNat = _ := zeros_wide x y
      have := x.isLt
      have := y.isLt
      have small : x.toNat + 2 ^ 32 * y.toNat < 2 ^ 64 := by omega
      have result := find_result shiftAmount zeros 63 (x.toNat + 2 ^ 32 * y.toNat) 64 (by omega) rfl
        (by omega) small (by
          intro nonzero
          rw [zerosValue, ite_eq_right nonzero])
      have limit : (64 : Word).toNat = 64 := rfl
      have whole : zeros.toNat = 64 ↔ x.toNat + 2 ^ 32 * y.toNat = 0 := by
        rw [zerosValue]
        split_ifs <;> omega
      have pair : x.toNat + 2 ^ 32 * y.toNat =
          if signed ∧ (low.toNat + 2 ^ 32 * high.toNat).testBit 63 then
            2 ^ 64 - 1 - (low.toNat + 2 ^ 32 * high.toNat) else low.toNat + 2 ^ 32 * high.toNat := by
        have := low.isLt
        have := high.isLt
        have sign := sign_bit 63 (low.toNat + 2 ^ 32 * high.toNat) (by omega)
        rw [sign]
        simp only [decide_eq_true_eq]
        change (signless signed high low).toNat + 2 ^ 32 * (signless signed high high).toNat = _
        rw [lowBits, highBits]
        cases signed <;> simp only [Bool.false_eq_true, false_and, true_and, ite_false]
        split_ifs <;> omega
      rw [value, value_word, equal_limit, limit]
      simp only [decide_eq_true_eq, whole]
      rw [result, pair]
      rfl

/-! ### `lop3` -/

theorem testBit_ofBits (count : Nat) (bits : Nat → Bool) (i : Nat) :
    (ofBits count bits).testBit i = (decide (i < count) && bits i) := by
  induction count with
  | zero => simp [ofBits]
  | succ count step =>
    rw [ofBits, List.range_succ, List.foldl_append]
    change (if bits count then ofBits count bits ||| 2 ^ count else ofBits count bits).testBit i = _
    rcases Nat.lt_trichotomy i count with below | rfl | above
    · have here : i < count + 1 := by omega
      split_ifs <;> simp [step, below, here, show count ≠ i by omega]
    · cases found : bits i <;> simp [step, found]
    · have outside : ¬i < count + 1 := by omega
      have outside' : ¬i < count := by omega
      split_ifs <;> simp [step, outside, outside', show count ≠ i by omega]

theorem bfi_bit (mask a b : Word) (i : Nat) (bound : i < 32) :
    (VOp3.bfi.eval mask a b).getLsbD i = if mask.getLsbD i then a.getLsbD i else b.getLsbD i := by
  change (Ops.bfiB32 mask a b).getLsbD i = _
  rw [Ops.bfiB32, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_and, BitVec.getLsbD_not]
  cases mask.getLsbD i <;> simp [bound]

theorem entry_bit (value : Bool) (i : Nat) (bound : i < 32) :
    (if value then (-1 : Word) else 0).getLsbD i = value := by
  cases value
  · simp
  · change (BitVec.allOnes 32).getLsbD i = true
    rw [BitVec.getLsbD_allOnes]
    exact decide_eq_true bound

theorem table_expected : TableExpected := by
  intro table
  refine implements_word (by simp [Code.Closed, lop3Code, Ordered, Step.Before, Arg.Before, Code.temps,
      Step.words]) rfl (by simp [Code.Allocatable, Code.temps, Code.maskTemps, lop3Code, Step.words, Step.masks]) rfl
    fun sources count => ?_
  match sources, count with
  | [a, b, c], _ =>
    apply word_congr
    let entry (index : Nat) : Word := if table.testBit index then -1 else 0
    have value : ((lop3Code table).eval [a, b, c] []).1 =
        [VOp3.bfi.eval a
          (VOp3.bfi.eval b (VOp3.bfi.eval c (entry 7) (entry 6)) (VOp3.bfi.eval c (entry 5) (entry 4)))
          (VOp3.bfi.eval b (VOp3.bfi.eval c (entry 3) (entry 2)) (VOp3.bfi.eval c (entry 1) (entry 0)))] := by
      simp only [lop3Code]
      evaluate
      rfl
    rw [value, value_word]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [testBit_ofBits]
    change _ = BitVec.getLsbD _ i
    by_cases bound : i < 32
    · simp only [bfi_bit _ _ _ i bound, entry, entry_bit _ i bound]
      change (decide (i < 32) && table.testBit (4 * (a.getLsbD i).toNat + 2 * (b.getLsbD i).toNat +
        (c.getLsbD i).toNat)) = _
      rw [decide_eq_true bound, Bool.true_and]
      cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> rfl
    · rw [decide_eq_false bound, Bool.false_and, BitVec.getLsbD_of_ge _ _ (by omega)]

end AMDGPU.Lowering.Rows
