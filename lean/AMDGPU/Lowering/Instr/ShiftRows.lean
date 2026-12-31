import AMDGPU.Lowering.Instr.ProductRows

/-! Proofs for the PTX `shl`, `shr`, `shf`, `add.u16x2` and `sub.u16x2`. -/

namespace AMDGPU.Lowering.Rows

theorem wide_words (value : BitVec 64) : RegWidth.w64.value (wideWords value) = value.toNat := by
  have := value.isLt
  simp only [wideWords, RegWidth.value, List.getD_cons_zero, List.getD_cons_succ, BitVec.extractLsb'_toNat,
    Nat.shiftRight_eq_div_pow]
  omega

theorem mov_words (low high : Word) : VOp1.mov.eval high ++ VOp1.mov.eval low = high ++ low := rfl

theorem wide_append (low high : Word) : (high ++ low).toNat = low.toNat + 2 ^ 32 * high.toNat := by
  rw [Ops.toNat_append_word]
  omega

/-- From the width on, a left shift gives 0. -/
theorem shift_left_limit (a n width : Nat) : a * 2 ^ min n width % 2 ^ width = a * 2 ^ n % 2 ^ width := by
  rcases Nat.le_total n width with small | large
  · rw [Nat.min_eq_left small]
  · obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le large
    rw [Nat.min_eq_right large, Nat.pow_add, Nat.mul_mod_left, Nat.mul_left_comm, Nat.mul_mod_right]

theorem shift_right_limit (a n width : Nat) (small : a < 2 ^ width) :
    a / 2 ^ min n width = a / 2 ^ n := by
  rcases Nat.le_total n width with below | large
  · rw [Nat.min_eq_left below]
  · rw [Nat.min_eq_right large, Nat.div_eq_of_lt small,
      Nat.div_eq_of_lt (Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (by omega) large))]

theorem below_limit (amount limit : Word) :
    (VCmp.u32 .lt).eval amount limit = decide (amount.toNat < limit.toNat) :=
  (Ops.compare_expected amount limit).2.2.2.2.2.2.1

theorem equal_limit (amount limit : Word) :
    (VCmp.u32 .eq).eval amount limit = decide (amount.toNat = limit.toNat) :=
  (Ops.compare_expected amount limit).2.2.2.2.2.2.2.1

theorem shl_word (a amount : Word) :
    (if (VCmp.u32 .lt).eval amount 32 then VOp2.lshlrev.eval amount a else 0).toNat =
      a.toNat * 2 ^ amount.toNat % 2 ^ 32 := by
  have limit : (32 : Word).toNat = 32 := rfl
  rw [below_limit, limit]
  simp only [decide_eq_true_eq]
  split_ifs with small
  · rw [VOp2.eval, Nat.mod_eq_of_lt small, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  · rw [← shift_left_limit, Nat.min_eq_right (by omega), Nat.mul_mod_left]
    rfl

theorem shr_word (a amount : Word) :
    (if (VCmp.u32 .lt).eval amount 32 then VOp2.lshrrev.eval amount a else 0).toNat =
      a.toNat / 2 ^ amount.toNat := by
  have limit : (32 : Word).toNat = 32 := rfl
  rw [below_limit, limit]
  simp only [decide_eq_true_eq]
  split_ifs with small
  · rw [VOp2.eval, Nat.mod_eq_of_lt small, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  · rw [← shift_right_limit _ _ 32 a.isLt, Nat.min_eq_right (by omega), Nat.div_eq_of_lt a.isLt]
    rfl

/-- Both words of a 64-bit shift, or 0. -/
theorem select_words (shifted : BitVec 64) (inside : Bool) :
    RegWidth.w64.value [if inside then shifted.extractLsb' 0 32 else 0,
      if inside then shifted.extractLsb' 32 32 else 0] = if inside then shifted.toNat else 0 := by
  cases inside
  · rfl
  · exact wide_words shifted

theorem shl_wide (a : BitVec 64) (amount : Word) :
    (if (VCmp.u32 .lt).eval amount 64 then (VShift64.lshl.eval amount a).toNat else 0) =
      a.toNat * 2 ^ amount.toNat % 2 ^ 64 := by
  have limit : (64 : Word).toNat = 64 := rfl
  rw [below_limit, limit]
  simp only [decide_eq_true_eq]
  split_ifs with small
  · exact (Ops.wide_shift_expected.1 amount a small).1
  · rw [← shift_left_limit, Nat.min_eq_right (by omega), Nat.mul_mod_left]

theorem shr_wide (a : BitVec 64) (amount : Word) :
    (if (VCmp.u32 .lt).eval amount 64 then (VShift64.lshr.eval amount a).toNat else 0) =
      a.toNat / 2 ^ amount.toNat := by
  have limit : (64 : Word).toNat = 64 := rfl
  rw [below_limit, limit]
  simp only [decide_eq_true_eq]
  split_ifs with small
  · exact (Ops.wide_shift_expected.1 amount a small).2
  · rw [← shift_right_limit _ _ 64 a.isLt, Nat.min_eq_right (by omega), Nat.div_eq_of_lt a.isLt]

theorem wrap_nat (width : RegWidth) (value : Nat) : width.wrap value = value % 2 ^ width.bits := by
  cases width <;> simp only [RegWidth.wrap, RegWidth.bits] <;> omega

theorem shift_left_expected : ShiftLeftExpected := by
  intro width
  cases width <;> refine implements_word (by decide) rfl (by decide) rfl fun sources count => ?_
  · match sources, count with
    | [a, amount], _ =>
      apply word_congr
      have value : ((shlCode .w16).eval [a, amount] []).1 =
          [if (VCmp.u32 .lt).eval amount 32 then VOp2.lshlrev.eval amount a else 0] := by
        simp only [shlCode]
        evaluate
      rw [value, value_half, shl_word]
      change RegWidth.wrap .w16 (((a.toNat % 2 ^ 16 : Nat) : Int) * 2 ^ min amount.toNat 16) = _
      rw [show (((a.toNat % 2 ^ 16 : Nat) : Int) * 2 ^ min amount.toNat 16) =
        ((a.toNat % 2 ^ 16 * 2 ^ min amount.toNat 16 : Nat) : Int) by push_cast; rfl, wrap_nat]
      change _ % 2 ^ 16 = _
      rw [shift_left_limit, Nat.mod_mod_of_dvd _ (by decide : 2 ^ 16 ∣ 2 ^ 32), Nat.mod_mul_mod]
  · match sources, count with
    | [a, amount], _ =>
      apply word_congr
      have value : ((shlCode .w32).eval [a, amount] []).1 =
          [if (VCmp.u32 .lt).eval amount 32 then VOp2.lshlrev.eval amount a else 0] := by
        simp only [shlCode]
        evaluate
      rw [value, value_word, shl_word]
      change RegWidth.wrap .w32 ((a.toNat : Int) * 2 ^ min amount.toNat 32) = _
      rw [show ((a.toNat : Int) * 2 ^ min amount.toNat 32) =
        ((a.toNat * 2 ^ min amount.toNat 32 : Nat) : Int) by push_cast; rfl, wrap_nat]
      exact shift_left_limit _ _ 32
  · match sources, count with
    | [low, high, amount], _ =>
      apply word_congr
      have value : ((shlCode .w64).eval [low, high, amount] []).1 =
          [if (VCmp.u32 .lt).eval amount 64 then
              (VShift64.lshl.eval amount (VOp1.mov.eval high ++ VOp1.mov.eval low)).extractLsb' 0 32 else 0,
            if (VCmp.u32 .lt).eval amount 64 then
              (VShift64.lshl.eval amount (VOp1.mov.eval high ++ VOp1.mov.eval low)).extractLsb' 32 32 else 0] := by
        simp only [shlCode]
        evaluate
      rw [value, select_words, shl_wide, mov_words]
      change RegWidth.wrap .w64 (((low.toNat + 2 ^ 32 * high.toNat : Nat) : Int) * 2 ^ min amount.toNat 64) = _
      rw [wide_append, show (((low.toNat + 2 ^ 32 * high.toNat : Nat) : Int) * 2 ^ min amount.toNat 64) =
        (((low.toNat + 2 ^ 32 * high.toNat) * 2 ^ min amount.toNat 64 : Nat) : Int) by push_cast; rfl,
        wrap_nat]
      exact shift_left_limit _ _ 64

/-- An arithmetic shift whose amount is limited to 31 divides a value of at most 32 bits. -/
theorem shr_signed_word (a amount : Word) (width : Nat) (low : -2 ^ width ≤ a.toInt)
    (high : a.toInt < 2 ^ width) (limit : Nat) (large : width ≤ limit) :
    (VOp2.ashrrev.eval (VOp2.minU32.eval amount 31) a).toInt = a.toInt / 2 ^ min amount.toNat limit := by
  refine Eq.trans (Ops.shr_signed_expected.1 a amount) ?_
  rcases Nat.le_total amount.toNat limit with small | above
  · rw [Nat.min_eq_left small]
  · rw [Nat.min_eq_right above, Ops.sign_quotient _ width _ low high (by omega),
      Ops.sign_quotient _ width _ low high large]

theorem half_bounds (a : Word) : -2 ^ 15 ≤ (extended true a).toInt ∧ (extended true a).toInt < 2 ^ 15 := by
  have value := extended_reading true a
  simp only [reading, ite_true] at value
  rw [value]
  have := Nat.mod_lt a.toNat (by norm_num : 0 < 2 ^ 16)
  simp only [IntType.read, ite_true, RegWidth.toSigned, RegWidth.bits]
  split_ifs <;> omega

theorem shift_right_expected : ShiftRightExpected := by
  rintro ⟨signed, width⟩
  cases signed <;> cases width <;> refine implements_word (by decide) rfl (by decide) rfl
    fun sources count => ?_
  · match sources, count with
    | [a, amount], _ =>
      apply word_congr
      have value : ((shrCode ⟨false, .w16⟩).eval [a, amount] []).1 =
          [if (VCmp.u32 .lt).eval amount 32 then VOp2.lshrrev.eval amount (extended false a) else 0] := by
        simp only [shrCode]
        evaluate
      have narrowed : (extended false a).toNat = a.toNat % 2 ^ 16 :=
        Int.ofNat_inj.mp (extended_reading false a)
      rw [value, value_half, shr_word, narrowed]
      change RegWidth.wrap .w16 (((a.toNat % 2 ^ 16 : Nat) : Int) / 2 ^ min amount.toNat 16) = _
      rw [show (((a.toNat % 2 ^ 16 : Nat) : Int) / 2 ^ min amount.toNat 16) =
        ((a.toNat % 2 ^ 16 / 2 ^ min amount.toNat 16 : Nat) : Int) by push_cast; rfl, wrap_nat,
        shift_right_limit _ _ 16 (Nat.mod_lt _ (by norm_num))]
      rfl
  · match sources, count with
    | [a, amount], _ =>
      apply word_congr
      have value : ((shrCode ⟨false, .w32⟩).eval [a, amount] []).1 =
          [if (VCmp.u32 .lt).eval amount 32 then VOp2.lshrrev.eval amount a else 0] := by
        simp only [shrCode]
        evaluate
      rw [value, value_word, shr_word]
      change RegWidth.wrap .w32 ((a.toNat : Int) / 2 ^ min amount.toNat 32) = _
      rw [show ((a.toNat : Int) / 2 ^ min amount.toNat 32) =
        ((a.toNat / 2 ^ min amount.toNat 32 : Nat) : Int) by push_cast; rfl, wrap_nat,
        shift_right_limit _ _ 32 a.isLt]
      exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) a.isLt)
  · match sources, count with
    | [low, high, amount], _ =>
      apply word_congr
      have value : ((shrCode ⟨false, .w64⟩).eval [low, high, amount] []).1 =
          [if (VCmp.u32 .lt).eval amount 64 then
              (VShift64.lshr.eval amount (VOp1.mov.eval high ++ VOp1.mov.eval low)).extractLsb' 0 32 else 0,
            if (VCmp.u32 .lt).eval amount 64 then
              (VShift64.lshr.eval amount (VOp1.mov.eval high ++ VOp1.mov.eval low)).extractLsb' 32 32 else 0] := by
        simp only [shrCode]
        evaluate
      have bound := (high ++ low).isLt
      rw [value, select_words, shr_wide, mov_words]
      change RegWidth.wrap .w64 (((low.toNat + 2 ^ 32 * high.toNat : Nat) : Int) / 2 ^ min amount.toNat 64) = _
      rw [← wide_append, show ((((high ++ low).toNat : Nat) : Int) / 2 ^ min amount.toNat 64) =
        (((high ++ low).toNat / 2 ^ min amount.toNat 64 : Nat) : Int) by push_cast; rfl,
        wrap_nat, shift_right_limit _ _ 64 bound]
      exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) bound)
  · match sources, count with
    | [a, amount], _ =>
      apply word_congr
      have value : ((shrCode ⟨true, .w16⟩).eval [a, amount] []).1 =
          [VOp2.ashrrev.eval (VOp2.minU32.eval amount 31) (extended true a)] := by
        simp only [shrCode]
        evaluate
      rw [value, value_half]
      obtain ⟨low, high⟩ := half_bounds a
      have result := shr_signed_word (extended true a) amount 15 low high 16 (by omega)
      have read := extended_reading true a
      simp only [reading, ite_true] at read
      rw [read] at result
      have typed : reading true (VOp2.ashrrev.eval (VOp2.minU32.eval amount 31) (extended true a)) =
          IntType.read ⟨true, .w16⟩ (a.toNat % 2 ^ 16) / 2 ^ min amount.toNat 16 := by
        simp only [reading, ite_true]
        exact result
      change RegWidth.wrap .w16 (IntType.read ⟨true, .w16⟩ (a.toNat % 2 ^ 16) / 2 ^ min amount.toNat 16) = _
      exact half_of_reading typed
  · match sources, count with
    | [a, amount], _ =>
      apply word_congr
      have value : ((shrCode ⟨true, .w32⟩).eval [a, amount] []).1 =
          [VOp2.ashrrev.eval (VOp2.minU32.eval amount 31) a] := by
        simp only [shrCode]
        evaluate
      rw [value, value_word]
      have result := shr_signed_word a amount 31 (BitVec.le_toInt a) (BitVec.toInt_lt (x := a)) 32 (by omega)
      have read : _ = a.toInt := reading_word true a
      rw [← read] at result
      exact word_of_reading (signed := true) (result.trans (by rfl))
  · match sources, count with
    | [low, high, amount], _ =>
      apply word_congr
      have value : ((shrCode ⟨true, .w64⟩).eval [low, high, amount] []).1 =
          wideWords (VShift64.ashr.eval (VOp2.minU32.eval amount 63)
            (VOp1.mov.eval high ++ VOp1.mov.eval low)) := by
        simp only [shrCode]
        evaluate
      rw [value, wide_words]
      have shifted := Ops.wide_shift_expected.2.1 amount (high ++ low)
      have least := BitVec.le_toInt (high ++ low)
      have most := BitVec.toInt_lt (x := high ++ low)
      have limited : (high ++ low).toInt / 2 ^ amount.toNat =
          (high ++ low).toInt / 2 ^ min amount.toNat 64 := by
        rcases Nat.le_total amount.toNat 64 with small | above
        · rw [Nat.min_eq_left small]
        · rw [Nat.min_eq_right above, Ops.sign_quotient _ 63 _ least most (by omega),
            Ops.sign_quotient _ 63 64 least most (by omega)]
      rw [limited] at shifted
      have read : (high ++ low).toInt = IntType.read ⟨true, .w64⟩ (low.toNat + 2 ^ 32 * high.toNat) := by
        rw [← wide_append, BitVec.toInt_eq_toNat_cond]
        simp only [IntType.read, ite_true, RegWidth.toSigned, RegWidth.bits]
        split_ifs <;> omega
      rw [read] at shifted
      change RegWidth.wrap .w64 (IntType.read ⟨true, .w64⟩ (low.toNat + 2 ^ 32 * high.toNat) /
        2 ^ min amount.toNat 64) = (Ops.ashrrevI64 (Ops.minU32 amount 63) (high ++ low)).toNat
      rw [← shifted]
      generalize Ops.ashrrevI64 (Ops.minU32 amount 63) (high ++ low) = result
      have := result.isLt
      rw [BitVec.toInt_eq_toNat_cond]
      simp only [RegWidth.wrap, RegWidth.bits]
      split_ifs <;> omega

/-! ### `add.u16x2`, `sub.u16x2` -/

theorem halves_value (high low : BitVec 16) : (high ++ low).toNat = low.toNat + high.toNat * 2 ^ 16 := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt low.isLt, Nat.shiftLeft_eq]
  omega

theorem half_sums_expected : HalfSumsExpected := by
  intro subtract
  refine implements_word (by cases subtract <;> decide) (by cases subtract <;> rfl)
    (by cases subtract <;> decide) rfl fun sources count => ?_
  match sources, count with
  | [a, b], _ =>
    apply word_congr
    have := a.isLt
    have := b.isLt
    have second : (List.drop RegWidth.w32.regs [a, b]).getD 0 0 = b := rfl
    cases subtract
    · change _ = (Ops.pkAddU16 a b).toNat
      simp only [Ops.pkAddU16, halves_value, BitVec.toNat_add, BitVec.extractLsb'_toNat,
        Nat.shiftRight_eq_div_pow, RegWidth.value, List.getD_cons_zero, second, Bool.false_eq_true, ite_false]
      omega
    · change _ = (Ops.pkSubU16 a b).toNat
      simp only [Ops.pkSubU16, halves_value, BitVec.toNat_sub, BitVec.extractLsb'_toNat,
        Nat.shiftRight_eq_div_pow, RegWidth.value, List.getD_cons_zero, second, ite_true]
      omega

/-! ### `shf` -/

theorem funnel_value (left : Bool) (a b amount : Word) (small : amount.toNat ≤ 32) :
    (if (VCmp.u32 .eq).eval amount (if left then 0 else 32) then b
      else VOp3.alignbit.eval b a (if left then VOp2.subU32.eval 0 amount else amount)).toNat =
      if left then (b.toNat * 2 ^ 32 + a.toNat) * 2 ^ amount.toNat / 2 ^ 32 % 2 ^ 32
      else (b.toNat * 2 ^ 32 + a.toNat) / 2 ^ amount.toNat % 2 ^ 32 := by
  have := a.isLt
  have := b.isLt
  have zero : (0 : Word).toNat = 0 := rfl
  have full : (32 : Word).toNat = 32 := rfl
  have expected := Ops.funnel_expected a b amount
  rw [equal_limit]
  cases left
  · simp only [Bool.false_eq_true, ite_false, decide_eq_true_eq, full]
    split_ifs with whole
    · rw [whole]
      omega
    · refine expected.1.trans ?_
      rw [Nat.mod_eq_of_lt (by omega : amount.toNat < 32)]
  · simp only [ite_true, decide_eq_true_eq, zero]
    split_ifs with none
    · rw [none]
      omega
    · rcases Nat.lt_or_ge amount.toNat 32 with inside | whole
      · have shifted := expected.2 (by rw [Nat.mod_eq_of_lt inside]; exact none)
        rw [Nat.mod_eq_of_lt inside] at shifted
        exact shifted
      · have all : amount = 32 := BitVec.eq_of_toNat_eq (by rw [full]; omega)
        subst all
        refine (Ops.alignbit_value b a _).trans ?_
        rw [show (VOp2.subU32.eval 0 32).toNat % 32 = 0 from rfl, full, Nat.mul_div_cancel _ (by norm_num)]
        rw [Nat.pow_zero, Nat.div_one]

theorem funnel_shift_expected : FunnelShiftExpected := by
  intro left clamp
  refine implements_word (by cases left <;> cases clamp <;> decide) rfl
    (by cases left <;> cases clamp <;> decide) rfl fun sources count => ?_
  match sources, count with
  | [a, b, c], _ =>
    apply word_congr
    let amount : Word := if clamp then VOp2.minU32.eval c 32 else VOp2.and.eval c 31
    have value : ((funnelCode left clamp).eval [a, b, c] []).1 =
        [if (VCmp.u32 .eq).eval amount (if left then 0 else 32) then b
          else VOp3.alignbit.eval b a (if left then VOp2.subU32.eval 0 amount else amount)] := by
      simp only [funnelCode]
      cases left <;> cases clamp <;> evaluate <;> rfl
    have size : amount.toNat = if clamp then min c.toNat 32 else c.toNat % 32 := by
      cases clamp
      · change (c &&& 31).toNat = _
        rw [BitVec.toNat_and]
        exact Nat.and_two_pow_sub_one_eq_mod c.toNat 5
      · exact Ops.min_amount c 32
    have small : amount.toNat ≤ 32 := by
      rw [size]
      split_ifs <;> omega
    rw [value, value_word, funnel_value left a b amount small, size]
    rfl

end AMDGPU.Lowering.Rows
