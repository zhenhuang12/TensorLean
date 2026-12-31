import AMDGPU.Lowering.Instr.ArithmeticRows

/-!
Proofs for the PTX `mul.hi`, `min`, `max`, `max.relu`, `neg`, `abs`, `not`, `mul.wide`, `mad.lo`,
`mad.wide` and `addc`.
-/

namespace AMDGPU.Lowering.Rows

theorem value_half (a : Word) : RegWidth.w16.value [a] = a.toNat % 2 ^ 16 := rfl
theorem value_word (a : Word) : RegWidth.w32.value [a] = a.toNat := rfl
theorem value_wide (low high : Word) : RegWidth.w64.value [low, high] = low.toNat + 2 ^ 32 * high.toNat := rfl

section StepEval

variable (sources : List Word) (bits : List Bool) (active : Bool) (env : Env)

theorem op1_eval (op : VOp1) (a : Arg) : (Step.op1 op a).eval sources bits active env =
    ([op.eval (a.eval sources env)], []) := rfl
theorem op2_eval (op : VOp2) (a b : Arg) : (Step.op2 op a b).eval sources bits active env =
    ([op.eval (a.eval sources env) (b.eval sources env)], []) := rfl
theorem op3_eval (op : VOp3) (a b c : Arg) : (Step.op3 op a b c).eval sources bits active env =
    ([op.eval (a.eval sources env) (b.eval sources env) (c.eval sources env)], []) := rfl
theorem select_eval (no yes : Arg) (mask : MaskArg) : (Step.select no yes mask).eval sources bits active env =
    ([if mask.eval bits env then yes.eval sources env else no.eval sources env], []) := rfl
theorem shift_eval (op : VShift64) (amount : Arg) (value : Nat) :
    (Step.shift op amount value).eval sources bits active env =
      (wideWords (op.eval (amount.eval sources env)
        (env.words.getD (value + 1) 0 ++ env.words.getD value 0)), []) := rfl
theorem cmp_eval (op : VCmp) (a b : Arg) : (Step.cmp op a b).eval sources bits active env =
    ([], [active && op.eval (a.eval sources env) (b.eval sources env)]) := rfl
theorem carry_eval (subtract : Bool) (a b : Arg) (carryIn : Option MaskArg) :
    (Step.carry subtract a b carryIn).eval sources bits active env =
      ([((if subtract then Ops.subbU32 else Ops.addcU32) (a.eval sources env) (b.eval sources env)
          (carryIn.any (·.eval bits env))).1],
        [active && ((if subtract then Ops.subbU32 else Ops.addcU32) (a.eval sources env)
          (b.eval sources env) (carryIn.any (·.eval bits env))).2]) := rfl
theorem mask_eval (op : SOp64) (a b : MaskArg) : (Step.mask op a b).eval sources bits active env =
    ([], [maskOp op (a.eval bits env) (b.eval bits env)]) := rfl
theorem maskAnd_eval (a b : MaskArg) : (Step.maskAnd a b).eval sources bits active env =
    ([], [a.eval bits env && b.eval bits env]) := rfl

end StepEval

/-- Run the steps of a code whose list is explicit. -/
macro "evaluate" : tactic => `(tactic| simp only [Code.eval, evalSteps, op1_eval, op2_eval, op3_eval,
  select_eval, shift_eval, cmp_eval, carry_eval, mask_eval, maskAnd_eval, maskOp, wideWords, Arg.eval, MaskArg.eval,
  narrow_eval, Option.any_none, Option.any_some, sumWide, lessWide, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_nil,
  List.getD_cons_zero, List.getD_cons_succ, Bool.true_and, Bool.false_eq_true, ite_true, ite_false])

/-- `onNarrow` runs its steps on two extended operands. -/
theorem onNarrow_eval (signed : Bool) (a b : Word) (more : List Word) (rest : List Step) (result : Nat) :
    ((onNarrow signed rest result).eval (a :: b :: more) []).1 =
      [(evalSteps (a :: b :: more) [] true ⟨[extended signed a, extended signed b], []⟩ rest).words.getD
        result 0] := by
  simp only [onNarrow, Code.eval, List.cons_append, List.nil_append, evalSteps, narrow_eval, List.map_cons,
    List.map_nil, Arg.eval, List.getD_cons_zero, List.getD_cons_succ]

/-! ### `mul.hi` -/

/-- The upper 64 bits of a product of 64-bit values, as `mulHiWide` adds them up. -/
def highProduct (aLow aHigh bLow bHigh : Word) : Word × Word :=
  let c0 := Ops.addcU32 (Ops.mulHiU32 aLow bLow) (VOp2.mulLoU32.eval aLow bHigh) false
  let c1 := Ops.addcU32 c0.1 (VOp2.mulLoU32.eval aHigh bLow) false
  let c2 := Ops.addcU32 (VOp2.mulLoU32.eval aHigh bHigh) (Ops.mulHiU32 aLow bHigh) c0.2
  let c3 := Ops.addcU32 c2.1 (Ops.mulHiU32 aHigh bLow) c1.2
  let c4 := Ops.addcU32 (Ops.mulHiU32 aHigh bHigh) 0 c2.2
  let c5 := Ops.addcU32 c4.1 0 c3.2
  (c3.1, c5.1)

theorem high_product (aLow aHigh bLow bHigh : Word) :
    let result := highProduct aLow aHigh bLow bHigh
    result.1.toNat + 2 ^ 32 * result.2.toNat =
      (aLow.toNat + 2 ^ 32 * aHigh.toNat) * (bLow.toNat + 2 ^ 32 * bHigh.toNat) / 2 ^ 64 := by
  have parts : ∀ a b : Word, a.toNat * b.toNat =
      (VOp2.mulLoU32.eval a b).toNat + 2 ^ 32 * (Ops.mulHiU32 a b).toNat := by
    intro a b
    rw [mulLo_nat, mulHi_nat]
    omega
  have expand : (aLow.toNat + 2 ^ 32 * aHigh.toNat) * (bLow.toNat + 2 ^ 32 * bHigh.toNat) =
      aLow.toNat * bLow.toNat + 2 ^ 32 * (aLow.toNat * bHigh.toNat) +
        2 ^ 32 * (aHigh.toNat * bLow.toNat) + 2 ^ 64 * (aHigh.toNat * bHigh.toNat) := by ring
  have small : (aLow.toNat + 2 ^ 32 * aHigh.toNat) * (bLow.toNat + 2 ^ 32 * bHigh.toNat) <
      2 ^ 64 * 2 ^ 64 := by
    have := aLow.isLt
    have := aHigh.isLt
    have := bLow.isLt
    have := bHigh.isLt
    exact Nat.mul_lt_mul'' (by omega) (by omega)
  rw [expand] at small ⊢
  rw [parts aLow bLow, parts aLow bHigh, parts aHigh bLow, parts aHigh bHigh] at small ⊢
  simp only [highProduct]
  generalize VOp2.mulLoU32.eval aLow bLow = l00 at *
  generalize Ops.mulHiU32 aLow bLow = h00 at *
  generalize VOp2.mulLoU32.eval aLow bHigh = l01 at *
  generalize Ops.mulHiU32 aLow bHigh = h01 at *
  generalize VOp2.mulLoU32.eval aHigh bLow = l10 at *
  generalize Ops.mulHiU32 aHigh bLow = h10 at *
  generalize VOp2.mulLoU32.eval aHigh bHigh = l11 at *
  generalize Ops.mulHiU32 aHigh bHigh = h11 at *
  have s0 := (Ops.carry_expected h00 l01 false).1
  generalize Ops.addcU32 h00 l01 false = c0 at *
  have s1 := (Ops.carry_expected c0.1 l10 false).1
  generalize Ops.addcU32 c0.1 l10 false = c1 at *
  have s2 := (Ops.carry_expected l11 h01 c0.2).1
  generalize Ops.addcU32 l11 h01 c0.2 = c2 at *
  have s3 := (Ops.carry_expected c2.1 h10 c1.2).1
  generalize Ops.addcU32 c2.1 h10 c1.2 = c3 at *
  have s4 := (Ops.carry_expected h11 0 c2.2).1
  generalize Ops.addcU32 h11 0 c2.2 = c4 at *
  have s5 := (Ops.carry_expected c4.1 0 c3.2).1
  generalize Ops.addcU32 c4.1 0 c3.2 = c5 at *
  have := l00.isLt
  have := c1.1.isLt
  have := c3.1.isLt
  have := c5.1.isLt
  have zero : (0 : Word).toNat = 0 := rfl
  simp only [zero, Bool.toNat_false, Nat.add_zero] at s0 s1 s4 s5
  omega

/-- A word that is all ones for a negative value keeps the other operand, or 0. -/
theorem sign_select (high value : Word) :
    (VOp2.and.eval (VOp2.ashrrev.eval 31 high) value).toNat = if 2 ^ 31 ≤ high.toNat then value.toNat else 0 := by
  have sign : VOp2.ashrrev.eval 31 high = if 2 ^ 31 ≤ high.toNat then BitVec.allOnes 32 else 0 := by
    apply BitVec.eq_of_toInt_eq
    change (high.sshiftRight 31).toInt = _
    rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow, toInt_cases]
    have := high.isLt
    split_ifs
    · rw [show (BitVec.allOnes 32).toInt = -1 from rfl]; omega
    · rw [show (0 : Word).toInt = 0 from rfl]; omega
  rw [sign]
  change ((if 2 ^ 31 ≤ high.toNat then BitVec.allOnes 32 else 0) &&& value).toNat = _
  split_ifs
  · rw [BitVec.allOnes_and]
  · simp

theorem signed_high (a b : Nat) (smallA : a < 2 ^ 64) (smallB : b < 2 ^ 64) :
    RegWidth.wrap .w64 (RegWidth.toSigned .w64 a * RegWidth.toSigned .w64 b / 2 ^ 64) =
      ((((a * b / 2 ^ 64 : Nat) : Int) - (if 2 ^ 63 ≤ a then b else 0 : Nat)) -
        (if 2 ^ 63 ≤ b then a else 0 : Nat)) % 2 ^ 64 := by
  have expand : RegWidth.toSigned .w64 a * RegWidth.toSigned .w64 b = ((a * b : Nat) : Int) +
      2 ^ 64 * (-((if 2 ^ 63 ≤ a then b else 0 : Nat) : Int) - (if 2 ^ 63 ≤ b then a else 0 : Nat) +
        (if 2 ^ 63 ≤ a ∧ 2 ^ 63 ≤ b then 2 ^ 64 else 0)) := by
    simp only [RegWidth.toSigned, RegWidth.bits]
    norm_num only
    by_cases ha : 9223372036854775808 ≤ a <;> by_cases hb : 9223372036854775808 ≤ b <;>
      simp only [ha, hb, ite_true, ite_false, and_self, and_true, and_false] <;>
      push_cast <;> ring
  rw [expand, Int.add_mul_ediv_left _ _ (by norm_num)]
  simp only [RegWidth.wrap, RegWidth.bits]
  generalize a * b = p
  split_ifs <;> omega

theorem unsigned_high_wide (aLow aHigh bLow bHigh : Word) :
    RegWidth.wrap .w64 (IntType.read ⟨false, .w64⟩ (RegWidth.w64.value [aLow, aHigh]) *
      IntType.read ⟨false, .w64⟩ (RegWidth.w64.value [bLow, bHigh]) / 2 ^ 64) =
        RegWidth.w64.value [(highProduct aLow aHigh bLow bHigh).1, (highProduct aLow aHigh bLow bHigh).2] := by
  have product : RegWidth.w64.value
      [(highProduct aLow aHigh bLow bHigh).1, (highProduct aLow aHigh bLow bHigh).2] =
        RegWidth.w64.value [aLow, aHigh] * RegWidth.w64.value [bLow, bHigh] / 2 ^ 64 :=
    high_product aLow aHigh bLow bHigh
  have small := Nat.mul_lt_mul'' (value_bound .w64 [aLow, aHigh]) (value_bound .w64 [bLow, bHigh])
  rw [product]
  generalize RegWidth.w64.value [aLow, aHigh] = a at *
  generalize RegWidth.w64.value [bLow, bHigh] = b at *
  simp only [IntType.read, Bool.false_eq_true, ite_false, RegWidth.wrap, RegWidth.bits] at *
  rw [← Nat.cast_mul]
  generalize a * b = p at *
  omega

/-- The unsigned high product without the other operand of each negative one. -/
def signedHighProduct (aLow aHigh bLow bHigh : Word) : Word × Word :=
  let high := highProduct aLow aHigh bLow bHigh
  let signA := VOp2.ashrrev.eval 31 aHigh
  let signB := VOp2.ashrrev.eval 31 bHigh
  let first := Ops.subbU32 high.1 (VOp2.and.eval signA bLow) false
  let second := Ops.subbU32 high.2 (VOp2.and.eval signA bHigh) first.2
  let third := Ops.subbU32 first.1 (VOp2.and.eval signB aLow) false
  let fourth := Ops.subbU32 second.1 (VOp2.and.eval signB aHigh) third.2
  (third.1, fourth.1)

/-- The value of two words that are both masked by the sign of `high`. -/
theorem sign_select_wide (low high x y : Word) :
    (VOp2.and.eval (VOp2.ashrrev.eval 31 high) x).toNat +
        2 ^ 32 * (VOp2.and.eval (VOp2.ashrrev.eval 31 high) y).toNat =
      if 2 ^ 63 ≤ RegWidth.w64.value [low, high] then RegWidth.w64.value [x, y] else 0 := by
  have := low.isLt
  rw [sign_select, sign_select]
  simp only [RegWidth.value, List.getD_cons_zero, List.getD_cons_succ]
  split_ifs <;> omega

theorem signed_high_wide (aLow aHigh bLow bHigh : Word) :
    RegWidth.wrap .w64 (IntType.read ⟨true, .w64⟩ (RegWidth.w64.value [aLow, aHigh]) *
      IntType.read ⟨true, .w64⟩ (RegWidth.w64.value [bLow, bHigh]) / 2 ^ 64) =
        RegWidth.w64.value
          [(signedHighProduct aLow aHigh bLow bHigh).1, (signedHighProduct aLow aHigh bLow bHigh).2] := by
  have product : (highProduct aLow aHigh bLow bHigh).1.toNat +
      2 ^ 32 * (highProduct aLow aHigh bLow bHigh).2.toNat =
        RegWidth.w64.value [aLow, aHigh] * RegWidth.w64.value [bLow, bHigh] / 2 ^ 64 :=
    high_product aLow aHigh bLow bHigh
  have result := signed_high _ _ (value_bound .w64 [aLow, aHigh]) (value_bound .w64 [bLow, bHigh])
  have selectA := sign_select_wide aLow aHigh bLow bHigh
  have selectB := sign_select_wide bLow bHigh aLow aHigh
  apply Int.ofNat_inj.mp
  refine Eq.trans result ?_
  simp only [signedHighProduct, RegWidth.value, List.getD_cons_zero, List.getD_cons_succ] at product selectA selectB ⊢
  generalize highProduct aLow aHigh bLow bHigh = high at *
  generalize VOp2.and.eval (VOp2.ashrrev.eval 31 aHigh) bLow = maskLowA at *
  generalize VOp2.and.eval (VOp2.ashrrev.eval 31 aHigh) bHigh = maskHighA at *
  generalize VOp2.and.eval (VOp2.ashrrev.eval 31 bHigh) aLow = maskLowB at *
  generalize VOp2.and.eval (VOp2.ashrrev.eval 31 bHigh) aHigh = maskHighB at *
  have one := (difference_wide high.1 high.2 maskLowA maskHighA false).1
  have two := (difference_wide (Ops.subbU32 high.1 maskLowA false).1
    (Ops.subbU32 high.2 maskHighA (Ops.subbU32 high.1 maskLowA false).2).1 maskLowB maskHighB false).1
  simp only [Bool.toNat_false] at one two
  rw [one, product, selectA, selectB] at two
  rw [two]
  generalize (aLow.toNat + 2 ^ 32 * aHigh.toNat) * (bLow.toNat + 2 ^ 32 * bHigh.toNat) / 2 ^ 64 = p
  generalize (if 2 ^ 63 ≤ aLow.toNat + 2 ^ 32 * aHigh.toNat then bLow.toNat + 2 ^ 32 * bHigh.toNat else 0) = x
  generalize (if 2 ^ 63 ≤ bLow.toNat + 2 ^ 32 * bHigh.toNat then aLow.toNat + 2 ^ 32 * aHigh.toNat else 0) = y
  omega

theorem mulHi_row (type : IntType) :
    Implements (Binary.mulHi.code type) [type.width, type.width] 0 [type.width]
      fun operands _ => match operands with
        | [a, b] => word (type.width.wrap (Binary.mulHi.eval type (type.read a) (type.read b)))
        | _ => none := by
  obtain ⟨signed, width⟩ := type
  cases width <;> refine implements_word (by cases signed <;> decide) (by cases signed <;> rfl)
    (by cases signed <;> decide) (by cases signed <;> rfl) fun sources count => ?_
  · match sources, count with
    | [a, b], _ =>
      apply word_congr
      have product := product_wide signed (extended signed a) (extended signed b)
      rw [extended_reading, extended_reading] at product
      have value : ((Binary.mulHi.code ⟨signed, .w16⟩).eval [a, b] []).1 =
          [VOp2.lshrrev.eval 16 (VOp2.mulLoU32.eval (extended signed a) (extended signed b))] := by
        refine (onNarrow_eval signed a b [] _ 3).trans ?_
        cases signed <;> evaluate
      rw [value, value_half]
      change RegWidth.wrap .w16 (IntType.read ⟨signed, .w16⟩ (a.toNat % 2 ^ 16) *
        IntType.read ⟨signed, .w16⟩ (b.toNat % 2 ^ 16) / 2 ^ 16) = _
      rw [show VOp2.lshrrev.eval 16 (VOp2.mulLoU32.eval (extended signed a) (extended signed b)) =
        VOp2.mulLoU32.eval (extended signed a) (extended signed b) >>> 16 from rfl,
        BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      have := (VOp2.mulLoU32.eval (extended signed a) (extended signed b)).isLt
      simp only [RegWidth.wrap, RegWidth.bits] at product ⊢
      omega
  · match sources, count with
    | [a, b], _ =>
      apply word_congr
      have product := product_wide signed a b
      have value : ((Binary.mulHi.code ⟨signed, .w32⟩).eval [a, b] []).1 =
          [(if signed then VOp2.mulHiI32 else .mulHiU32).eval a b] := by
        simp only [Binary.code, oneOp]
        evaluate
      rw [value, value_word]
      change RegWidth.wrap .w32 (IntType.read ⟨signed, .w32⟩ a.toNat * IntType.read ⟨signed, .w32⟩ b.toNat / 2 ^ 32) = _
      rw [reading_word, reading_word]
      have := (VOp2.mulLoU32.eval a b).isLt
      have := ((if signed then VOp2.mulHiI32 else .mulHiU32).eval a b).isLt
      simp only [RegWidth.wrap, RegWidth.bits] at product ⊢
      omega
  · match sources, count with
    | [aLow, aHigh, bLow, bHigh], _ =>
      apply word_congr
      cases signed
      · have evaluated : ((Binary.mulHi.code ⟨false, .w64⟩).eval [aLow, aHigh, bLow, bHigh] []).1 =
            [(highProduct aLow aHigh bLow bHigh).1, (highProduct aLow aHigh bLow bHigh).2] := by
          simp only [Binary.code, mulHiWide]
          evaluate
          rfl
        rw [evaluated]
        exact unsigned_high_wide aLow aHigh bLow bHigh
      · have evaluated : ((Binary.mulHi.code ⟨true, .w64⟩).eval [aLow, aHigh, bLow, bHigh] []).1 =
            [(signedHighProduct aLow aHigh bLow bHigh).1, (signedHighProduct aLow aHigh bLow bHigh).2] := by
          simp only [Binary.code, mulHiWide]
          evaluate
          rfl
        rw [evaluated]
        exact signed_high_wide aLow aHigh bLow bHigh

/-! ### `min`, `max`, `max.relu` -/

theorem half_of_reading {signed : Bool} {result : Word} {value : Int} (same : reading signed result = value) :
    RegWidth.wrap .w16 value = result.toNat % 2 ^ 16 := by rw [← same, wrap_reading_half]

theorem word_of_reading {signed : Bool} {result : Word} {value : Int} (same : reading signed result = value) :
    RegWidth.wrap .w32 value = result.toNat := by rw [← same, wrap_reading]

theorem wide_of_reading {signed : Bool} {low high : Word} {value : Int}
    (same : readingWide signed low high = value) :
    RegWidth.wrap .w64 value = low.toNat + 2 ^ 32 * high.toNat := by rw [← same, wrap_readingWide]

/-- Choosing both words by one mask chooses the value. -/
theorem select_wide (signed : Bool) (mask : Bool) (aLow aHigh bLow bHigh : Word) :
    readingWide signed (if mask then bLow else aLow) (if mask then bHigh else aHigh) =
      if mask then readingWide signed bLow bHigh else readingWide signed aLow aHigh := by
  cases mask <;> rfl

theorem min_row (type : IntType) : Implements (Binary.min.code type) [type.width, type.width] 0 [type.width]
    fun operands _ => match operands with
      | [a, b] => word (type.width.wrap (Binary.min.eval type (type.read a) (type.read b)))
      | _ => none := by
  obtain ⟨signed, width⟩ := type
  cases width <;> refine implements_word (by cases signed <;> decide) (by cases signed <;> rfl)
    (by cases signed <;> decide) (by cases signed <;> rfl) fun sources count => ?_
  · match sources, count with
    | [a, b], _ =>
      apply word_congr
      have value := reading_min signed (extended signed a) (extended signed b)
      rw [extended_reading, extended_reading] at value
      have evaluated : ((Binary.min.code ⟨signed, .w16⟩).eval [a, b] []).1 =
          [(if signed then VOp2.minI32 else .minU32).eval (extended signed a) (extended signed b)] := by
        refine (onNarrow_eval signed a b [] _ 2).trans ?_
        cases signed <;> evaluate
      rw [evaluated]
      exact half_of_reading value
  · match sources, count with
    | [a, b], _ =>
      apply word_congr
      have value := reading_min signed a b
      rw [← reading_word signed a, ← reading_word signed b] at value
      have evaluated : ((Binary.min.code ⟨signed, .w32⟩).eval [a, b] []).1 =
          [(if signed then VOp2.minI32 else .minU32).eval a b] := by cases signed <;> rfl
      rw [evaluated]
      exact word_of_reading value
  · match sources, count with
    | [aLow, aHigh, bLow, bHigh], _ =>
      apply word_congr
      have value := select_wide signed (lessMask signed aLow aHigh bLow bHigh) bLow bHigh aLow aHigh
      have choice : (if lessMask signed aLow aHigh bLow bHigh then readingWide signed aLow aHigh
          else readingWide signed bLow bHigh) =
          min (readingWide signed aLow aHigh) (readingWide signed bLow bHigh) := by
        rw [less_reading]
        simp only [decide_eq_true_eq]
        split_ifs <;> omega
      rw [choice, ← read_wide signed aLow, ← read_wide signed bLow] at value
      have evaluated : ((Binary.min.code ⟨signed, .w64⟩).eval [aLow, aHigh, bLow, bHigh] []).1 =
          [if lessMask signed aLow aHigh bLow bHigh then aLow else bLow,
            if lessMask signed aLow aHigh bLow bHigh then aHigh else bHigh] := by cases signed <;> rfl
      rw [evaluated]
      exact wide_of_reading value

theorem max_choice (signed : Bool) (aLow aHigh bLow bHigh : Word) :
    (if lessMask signed aLow aHigh bLow bHigh then readingWide signed bLow bHigh
      else readingWide signed aLow aHigh) =
      max (readingWide signed aLow aHigh) (readingWide signed bLow bHigh) := by
  rw [less_reading]
  simp only [decide_eq_true_eq]
  split_ifs <;> omega

theorem max_row (type : IntType) : Implements (Binary.max.code type) [type.width, type.width] 0 [type.width]
    fun operands _ => match operands with
      | [a, b] => word (type.width.wrap (Binary.max.eval type (type.read a) (type.read b)))
      | _ => none := by
  obtain ⟨signed, width⟩ := type
  cases width <;> refine implements_word (by cases signed <;> decide) (by cases signed <;> rfl)
    (by cases signed <;> decide) (by cases signed <;> rfl) fun sources count => ?_
  · match sources, count with
    | [a, b], _ =>
      apply word_congr
      have value := reading_max signed (extended signed a) (extended signed b)
      rw [extended_reading, extended_reading] at value
      have evaluated : ((Binary.max.code ⟨signed, .w16⟩).eval [a, b] []).1 =
          [(if signed then VOp2.maxI32 else .maxU32).eval (extended signed a) (extended signed b)] := by
        refine (onNarrow_eval signed a b [] _ 2).trans ?_
        cases signed <;> evaluate
      rw [evaluated]
      exact half_of_reading value
  · match sources, count with
    | [a, b], _ =>
      apply word_congr
      have value := reading_max signed a b
      rw [← reading_word signed a, ← reading_word signed b] at value
      have evaluated : ((Binary.max.code ⟨signed, .w32⟩).eval [a, b] []).1 =
          [(if signed then VOp2.maxI32 else .maxU32).eval a b] := by cases signed <;> rfl
      rw [evaluated]
      exact word_of_reading value
  · match sources, count with
    | [aLow, aHigh, bLow, bHigh], _ =>
      apply word_congr
      have value := select_wide signed (lessMask signed aLow aHigh bLow bHigh) aLow aHigh bLow bHigh
      rw [max_choice, ← read_wide signed aLow, ← read_wide signed bLow] at value
      have evaluated : ((Binary.max.code ⟨signed, .w64⟩).eval [aLow, aHigh, bLow, bHigh] []).1 =
          [if lessMask signed aLow aHigh bLow bHigh then bLow else aLow,
            if lessMask signed aLow aHigh bLow bHigh then bHigh else aHigh] := by cases signed <;> rfl
      rw [evaluated]
      exact wide_of_reading value

theorem maxRelu_row (type : IntType) :
    Implements (Binary.maxRelu.code type) [type.width, type.width] 0 [type.width]
      fun operands _ => match operands with
        | [a, b] => word (type.width.wrap (Binary.maxRelu.eval type (type.read a) (type.read b)))
        | _ => none := by
  obtain ⟨signed, width⟩ := type
  cases width <;> refine implements_word (by cases signed <;> decide) (by cases signed <;> rfl)
    (by cases signed <;> decide) (by cases signed <;> rfl) fun sources count => ?_
  · match sources, count with
    | [a, b], _ =>
      apply word_congr
      have value := reading_max signed
        ((if signed then VOp2.maxI32 else .maxU32).eval (extended signed a) (extended signed b)) 0
      rw [reading_max signed (extended signed a), extended_reading, extended_reading, reading_zero] at value
      have evaluated : ((Binary.maxRelu.code ⟨signed, .w16⟩).eval [a, b] []).1 =
          [(if signed then VOp2.maxI32 else .maxU32).eval ((if signed then VOp2.maxI32 else .maxU32).eval (extended signed a) (extended signed b)) 0] := by
        refine (onNarrow_eval signed a b [] _ 3).trans ?_
        cases signed <;> evaluate
      rw [evaluated]
      exact half_of_reading value
  · match sources, count with
    | [a, b], _ =>
      apply word_congr
      have value := reading_max signed ((if signed then VOp2.maxI32 else .maxU32).eval a b) 0
      rw [reading_max signed a, reading_zero, ← reading_word signed a, ← reading_word signed b] at value
      have evaluated : ((Binary.maxRelu.code ⟨signed, .w32⟩).eval [a, b] []).1 =
          [(if signed then VOp2.maxI32 else .maxU32).eval ((if signed then VOp2.maxI32 else .maxU32).eval a b) 0] := by
        simp only [Binary.code]
        evaluate
      rw [evaluated]
      exact word_of_reading value
  · match sources, count with
    | [aLow, aHigh, bLow, bHigh], _ =>
      apply word_congr
      let less := lessMask signed aLow aHigh bLow bHigh
      let low := if less then bLow else aLow
      let high := if less then bHigh else aHigh
      have first := select_wide signed less aLow aHigh bLow bHigh
      have value := select_wide signed (lessMask signed low high 0 0) low high 0 0
      have zero : readingWide signed 0 0 = 0 := by cases signed <;> rfl
      rw [max_choice, zero, first, max_choice, ← read_wide signed aLow, ← read_wide signed bLow] at value
      have evaluated : ((Binary.maxRelu.code ⟨signed, .w64⟩).eval [aLow, aHigh, bLow, bHigh] []).1 =
          [if lessMask signed low high 0 0 then 0 else low,
            if lessMask signed low high 0 0 then 0 else high] := by
        simp only [Binary.code]
        evaluate
        rfl
      rw [evaluated]
      exact wide_of_reading value

/-! ### `neg`, `abs`, `not` -/

theorem not_nat (a : Word) : (VOp1.not.eval a).toNat = 2 ^ 32 - 1 - a.toNat := by
  change (~~~a).toNat = _
  rw [BitVec.toNat_not]

theorem negate_nat (a : Word) : (VOp2.subU32.eval 0 a).toNat = (2 ^ 32 - a.toNat) % 2 ^ 32 := by
  change (0 - a).toNat = _
  rw [BitVec.toNat_sub]
  rfl

theorem abs_word (a : Word) : (VOp2.maxI32.eval a (VOp2.subU32.eval 0 a)).toNat = a.toInt.natAbs :=
  (Ops.sub_expected a a).2.2

theorem abs_wide (low high : Word) :
    RegWidth.wrap .w64 |IntType.read ⟨true, .w64⟩ (RegWidth.w64.value [low, high])| =
      RegWidth.w64.value [if (VCmp.i32 .lt).eval high 0 then (Ops.subbU32 0 low false).1 else low,
        if (VCmp.i32 .lt).eval high 0 then
          (Ops.subbU32 0 high (Ops.subbU32 0 low false).2).1 else high] := by
  have value := (difference_wide 0 0 low high false).1
  have sign : (VCmp.i32 .lt).eval high 0 = decide (high.toInt < 0) := compare_reading true .lt high 0
  have zero : (0 : Word).toNat = 0 := rfl
  have := low.isLt
  have := high.isLt
  simp only [zero, Bool.toNat_false] at value
  have read := read_wide true low high
  simp only [RegWidth.value, List.getD_cons_zero, List.getD_cons_succ]
  rw [read, sign]
  simp only [decide_eq_true_eq, readingWide, reading, ite_true, RegWidth.wrap, RegWidth.bits]
  generalize (Ops.subbU32 0 low false).1 = x at *
  generalize (Ops.subbU32 0 high (Ops.subbU32 0 low false).2).1 = y at *
  have cases := toInt_cases high
  by_cases negative : high.toInt < 0
  · rw [ite_eq_left negative, ite_eq_left negative, abs_of_neg (by omega)]
    split_ifs at cases <;> omega
  · rw [ite_eq_right negative, ite_eq_right negative, abs_of_nonneg (by omega)]
    split_ifs at cases <;> omega

theorem unary_expected : UnaryExpected := by
  rintro op ⟨signed, width⟩
  cases op <;> cases width <;> refine implements_word (by cases signed <;> decide) (by cases signed <;> rfl)
    (by cases signed <;> decide) (by cases signed <;> rfl) fun sources count => ?_
  · match sources, count with
    | [a], _ =>
      apply word_congr
      change ((-((a.toNat % 2 ^ 16 : Nat) : Int)) % 2 ^ 16).toNat = (VOp2.subU32.eval 0 a).toNat % 2 ^ 16
      have := a.isLt
      rw [negate_nat]
      omega
  · match sources, count with
    | [a], _ =>
      apply word_congr
      change ((-(a.toNat : Int)) % 2 ^ 32).toNat = (VOp2.subU32.eval 0 a).toNat
      have := a.isLt
      rw [negate_nat]
      omega
  · match sources, count with
    | [low, high], _ =>
      apply word_congr
      have value := (difference_wide 0 0 low high false).1
      have zero : (0 : Word).toNat = 0 := rfl
      simp only [zero, Bool.toNat_false] at value
      change ((-((low.toNat + 2 ^ 32 * high.toNat : Nat) : Int)) % 2 ^ 64).toNat =
        (Ops.subbU32 0 low false).1.toNat + 2 ^ 32 * (Ops.subbU32 0 high (Ops.subbU32 0 low false).2).1.toNat
      generalize (Ops.subbU32 0 low false).1.toNat +
        2 ^ 32 * (Ops.subbU32 0 high (Ops.subbU32 0 low false).2).1.toNat = result at *
      omega
  · match sources, count with
    | [a], _ =>
      apply word_congr
      have read := extended_reading signed a
      change RegWidth.wrap .w16 |IntType.read ⟨signed, .w16⟩ (a.toNat % 2 ^ 16)| = _
      rw [← read]
      cases signed
      · have value : ((Unary.abs.code ⟨false, .w16⟩).eval [a] []).1 =
          [(VOp2.minU32.eval (extended false a) (extended false a))] := by
          simp only [Unary.code]
          evaluate
        rw [value, value_half]
        have least := reading_min false (extended false a) (extended false a)
        rw [min_self] at least
        have natural : |reading false (extended false a)| = reading false (extended false a) :=
          abs_of_nonneg (Int.natCast_nonneg _)
        rw [natural]
        exact half_of_reading least
      · have value : ((Unary.abs.code ⟨true, .w16⟩).eval [a] []).1 =
          [(VOp2.maxI32.eval (extended true a) (VOp2.subU32.eval 0 (extended true a)))] := by
          simp only [Unary.code]
          evaluate
        rw [value, value_half]
        rw [abs_word]
        simp only [RegWidth.wrap, RegWidth.bits, reading, ite_true]
        rw [Int.abs_eq_natAbs]
        omega
  · match sources, count with
    | [a], _ =>
      apply word_congr
      cases signed
      · change ((|(a.toNat : Int)|) % 2 ^ 32).toNat = a.toNat
        have := a.isLt
        rw [abs_of_nonneg (Int.natCast_nonneg _)]
        omega
      · change RegWidth.wrap .w32 |IntType.read ⟨true, .w32⟩ a.toNat| =
          (VOp2.maxI32.eval a (VOp2.subU32.eval 0 a)).toNat
        rw [reading_word, abs_word]
        change ((|a.toInt|) % 2 ^ 32).toNat = _
        have := BitVec.le_toInt a
        have := BitVec.toInt_lt (x := a)
        rw [Int.abs_eq_natAbs]
        omega
  · match sources, count with
    | [low, high], _ =>
      apply word_congr
      cases signed
      · change ((|((low.toNat + 2 ^ 32 * high.toNat : Nat) : Int)|) % 2 ^ 64).toNat =
          low.toNat + 2 ^ 32 * high.toNat
        have := value_bound .w64 [low, high]
        change low.toNat + 2 ^ 32 * high.toNat < 2 ^ 64 at this
        rw [abs_of_nonneg (Int.natCast_nonneg _)]
        omega
      · have evaluated : ((Unary.abs.code ⟨true, .w64⟩).eval [low, high] []).1 =
            [if (VCmp.i32 .lt).eval high 0 then (Ops.subbU32 0 low false).1 else low,
              if (VCmp.i32 .lt).eval high 0 then
                (Ops.subbU32 0 high (Ops.subbU32 0 low false).2).1 else high] := rfl
        rw [evaluated]
        exact abs_wide low high
  · match sources, count with
    | [a], _ =>
      apply word_congr
      change ((-((a.toNat % 2 ^ 16 : Nat) : Int) - 1) % 2 ^ 16).toNat = (VOp1.not.eval a).toNat % 2 ^ 16
      have := a.isLt
      rw [not_nat]
      omega
  · match sources, count with
    | [a], _ =>
      apply word_congr
      change ((-(a.toNat : Int) - 1) % 2 ^ 32).toNat = (VOp1.not.eval a).toNat
      have := a.isLt
      rw [not_nat]
      omega
  · match sources, count with
    | [low, high], _ =>
      apply word_congr
      change ((-((low.toNat + 2 ^ 32 * high.toNat : Nat) : Int) - 1) % 2 ^ 64).toNat =
        (VOp1.not.eval low).toNat + 2 ^ 32 * (VOp1.not.eval high).toNat
      have := low.isLt
      have := high.isLt
      rw [not_nat, not_nat]
      omega

/-! ### `mul.wide`, `mad.wide`, `mad.lo`, `addc` -/

theorem mul_wide_expected : MulWideExpected := by
  rintro ⟨signed, width⟩ double same
  cases width <;> cases same <;> refine implements_word (by cases signed <;> decide) (by cases signed <;> rfl)
    (by cases signed <;> decide) (by cases signed <;> rfl) fun sources count => ?_
  · match sources, count with
    | [a, b], _ =>
      apply word_congr
      have product := product_wide signed (extended signed a) (extended signed b)
      rw [extended_reading, extended_reading] at product
      have value : ((mulWideCode ⟨signed, .w16⟩).eval [a, b] []).1 =
          [(VOp2.mulLoU32.eval (extended signed a) (extended signed b))] := by cases signed <;> rfl
      rw [value, value_word]
      have := (VOp2.mulLoU32.eval (extended signed a) (extended signed b)).isLt
      change RegWidth.wrap .w32 (IntType.read ⟨signed, .w16⟩ (a.toNat % 2 ^ 16) *
        IntType.read ⟨signed, .w16⟩ (b.toNat % 2 ^ 16)) = _
      simp only [RegWidth.wrap, RegWidth.bits] at product ⊢
      omega
  · match sources, count with
    | [a, b], _ =>
      apply word_congr
      have product := product_wide signed a b
      rw [← reading_word signed a, ← reading_word signed b] at product
      have evaluated : ((mulWideCode ⟨signed, .w32⟩).eval [a, b] []).1 =
          [VOp2.mulLoU32.eval a b, (if signed then VOp2.mulHiI32 else .mulHiU32).eval a b] := by
        cases signed <;> rfl
      rw [evaluated]
      exact product.symm

theorem mad_wide_expected : MadWideExpected := by
  rintro ⟨signed, width⟩ double same
  cases width <;> cases same <;> refine implements_word (by cases signed <;> decide) (by cases signed <;> rfl)
    (by cases signed <;> decide) (by cases signed <;> rfl) fun sources count => ?_
  · match sources, count with
    | [a, b, c], _ =>
      apply word_congr
      have product := product_wide signed (extended signed a) (extended signed b)
      rw [extended_reading, extended_reading] at product
      have value : ((madWideCode ⟨signed, .w16⟩).eval [a, b, c] []).1 =
          [(VOp2.mulLoU32.eval (extended signed a) (extended signed b) + c)] := by cases signed <;> rfl
      rw [value, value_word]
      rw [BitVec.toNat_add]
      have := (VOp2.mulLoU32.eval (extended signed a) (extended signed b)).isLt
      have := c.isLt
      change RegWidth.wrap .w32 (IntType.read ⟨signed, .w16⟩ (a.toNat % 2 ^ 16) *
        IntType.read ⟨signed, .w16⟩ (b.toNat % 2 ^ 16) + c.toNat) = _
      simp only [RegWidth.wrap, RegWidth.bits] at product ⊢
      omega
  · match sources, count with
    | [a, b, cLow, cHigh], _ =>
      apply word_congr
      have product := product_wide signed a b
      rw [← reading_word signed a, ← reading_word signed b] at product
      let low := VOp2.mulLoU32.eval a b
      let high := (if signed then VOp2.mulHiI32 else .mulHiU32).eval a b
      have sum := (sum_wide low high cLow cHigh false).1
      have evaluated : ((madWideCode ⟨signed, .w32⟩).eval [a, b, cLow, cHigh] []).1 =
          [(Ops.addcU32 low cLow false).1,
            (Ops.addcU32 high cHigh (Ops.addcU32 low cLow false).2).1] := by cases signed <;> rfl
      rw [evaluated, value_wide, sum]
      change RegWidth.wrap .w64 (IntType.read ⟨signed, .w32⟩ a.toNat * IntType.read ⟨signed, .w32⟩ b.toNat +
        ((cLow.toNat + 2 ^ 32 * cHigh.toNat : Nat) : Int)) = _
      change low.toNat + 2 ^ 32 * high.toNat = _ at product
      rw [product]
      simp only [RegWidth.wrap, RegWidth.bits, Bool.toNat_false]
      omega

theorem mad_low_expected : MadLowExpected := by
  intro width
  cases width <;> refine implements_word (by decide) rfl (by decide) rfl fun sources count => ?_
  · match sources, count with
    | [a, b, c], _ =>
      apply word_congr
      change ((((a.toNat % 2 ^ 16 : Nat) : Int) * ((b.toNat % 2 ^ 16 : Nat) : Int) +
        ((c.toNat % 2 ^ 16 : Nat) : Int)) % 2 ^ 16).toNat = (VOp2.mulLoU32.eval a b + c).toNat % 2 ^ 16
      rw [BitVec.toNat_add, mulLo_nat, ← Nat.cast_mul]
      have := Nat.mul_mod a.toNat b.toNat (2 ^ 16)
      omega
  · match sources, count with
    | [a, b, c], _ =>
      apply word_congr
      change (((a.toNat : Int) * (b.toNat : Int) + (c.toNat : Int)) % 2 ^ 32).toNat =
        (VOp2.mulLoU32.eval a b + c).toNat
      rw [BitVec.toNat_add, mulLo_nat, ← Nat.cast_mul]
      omega
  · match sources, count with
    | [aLow, aHigh, bLow, bHigh, cLow, cHigh], _ =>
      apply word_congr
      have product := low_product aLow aHigh bLow bHigh
      let low := VOp2.mulLoU32.eval aLow bLow
      let high := VOp3.add3.eval (VOp2.mulHiU32.eval aLow bLow) (VOp2.mulLoU32.eval aLow bHigh)
        (VOp2.mulLoU32.eval aHigh bLow)
      have sum := (sum_wide low high cLow cHigh false).1
      refine Eq.trans ?_ sum.symm
      change (((((aLow.toNat + 2 ^ 32 * aHigh.toNat : Nat) : Int) *
        ((bLow.toNat + 2 ^ 32 * bHigh.toNat : Nat) : Int)) +
          ((cLow.toNat + 2 ^ 32 * cHigh.toNat : Nat) : Int)) % 2 ^ 64).toNat = _
      change low.toNat + 2 ^ 32 * high.toNat = _ at product
      rw [product, ← Nat.cast_mul]
      simp only [Bool.toNat_false]
      omega

theorem add_carry_expected : AddCarryExpected := by
  intro subtract carryIn carryOut width wide
  refine implements (by cases subtract <;> cases width <;> cases carryIn <;> cases carryOut <;> decide)
    (by cases width <;> rfl)
    (by cases subtract <;> cases width <;> cases carryIn <;> cases carryOut <;> decide) ?_
  intro sources bits count flags expected found
  match bits, flags with
  | [flag], _ =>
    have carry : ((if carryIn && flag then 1 else 0 : Int)) = (carryIn && flag).toNat := by
      cases carryIn <;> cases flag <;> rfl
    have used : ∀ env, (if carryIn then some (MaskArg.src 0) else none).any (·.eval [flag] env) =
        (carryIn && flag) := by
      intro env
      cases carryIn <;> rfl
    cases width with
    | w16 => contradiction
    | w32 =>
      match sources, count with
      | [a, b], _ =>
        cases found
        have evaluated : (addcCode subtract carryIn carryOut .w32).eval [a, b] [flag] =
            ([((if subtract then Ops.subbU32 else Ops.addcU32) a b (carryIn && flag)).1],
              if carryOut then [((if subtract then Ops.subbU32 else Ops.addcU32) a b (carryIn && flag)).2]
              else []) := by
          cases carryIn <;> cases carryOut <;> rfl
        rw [evaluated]
        have sum := add_carry a b (carryIn && flag)
        have difference := sub_borrow a b (carryIn && flag)
        simp only [carry]
        change [((if subtract then Ops.subbU32 else Ops.addcU32) a b (carryIn && flag)).1.toNat] =
          [RegWidth.wrap .w32 _] ∧ _ = (if carryOut then [_] else [])
        cases subtract
        · simp only [Bool.false_eq_true, ite_false, sum.1, sum.2]
          refine ⟨?_, ?_⟩
          · congr 1
          · cases carryOut
            · rfl
            · simp only [ite_true, List.cons.injEq, and_true]
              apply decide_eq_decide.mpr
              change _ ↔ (2 : Int) ^ 32 ≤ (a.toNat : Int) + b.toNat + (carryIn && flag).toNat
              omega
        · simp only [ite_true, difference.2]
          refine ⟨?_, ?_⟩
          · congr 1
            have := difference.1
            change _ = (((a.toNat : Int) - b.toNat - (carryIn && flag).toNat) % 2 ^ 32).toNat
            omega
          · cases carryOut <;> rfl
    | w64 =>
      match sources, count with
      | [aLow, aHigh, bLow, bHigh], _ =>
        cases found
        let op := if subtract then Ops.subbU32 else Ops.addcU32
        have evaluated : (addcCode subtract carryIn carryOut .w64).eval [aLow, aHigh, bLow, bHigh] [flag] =
            ([(op aLow bLow (carryIn && flag)).1, (op aHigh bHigh (op aLow bLow (carryIn && flag)).2).1],
              if carryOut then [(op aHigh bHigh (op aLow bLow (carryIn && flag)).2).2] else []) := by
          cases carryIn <;> cases carryOut <;> rfl
        rw [evaluated]
        have sum := sum_wide aLow aHigh bLow bHigh (carryIn && flag)
        have difference := difference_wide aLow aHigh bLow bHigh (carryIn && flag)
        simp only [carry]
        change [(op aLow bLow (carryIn && flag)).1.toNat +
          2 ^ 32 * (op aHigh bHigh (op aLow bLow (carryIn && flag)).2).1.toNat] =
            [RegWidth.wrap .w64 _] ∧ _ = (if carryOut then [_] else [])
        cases subtract
        · simp only [op, Bool.false_eq_true, ite_false, sum.1, sum.2]
          refine ⟨?_, ?_⟩
          · congr 1
          · cases carryOut
            · rfl
            · simp only [ite_true, List.cons.injEq, and_true]
              apply decide_eq_decide.mpr
              change _ ↔ (2 : Int) ^ 64 ≤ ((aLow.toNat + 2 ^ 32 * aHigh.toNat : Nat) : Int) +
                (bLow.toNat + 2 ^ 32 * bHigh.toNat : Nat) + (carryIn && flag).toNat
              omega
        · simp only [op, ite_true, difference.2]
          refine ⟨?_, ?_⟩
          · congr 1
            have := difference.1
            change _ = (((aLow.toNat + 2 ^ 32 * aHigh.toNat : Nat) - (bLow.toNat + 2 ^ 32 * bHigh.toNat : Nat) -
              (carryIn && flag).toNat : Int) % 2 ^ 64).toNat
            omega
          · cases carryOut <;> rfl

/-- All the binary operations. -/
theorem binary_expected : BinaryExpected := by
  intro op type
  have code : ∀ (op : VOp2) (type : IntType), (if type.width = .w64 then eachWord op else oneOp op) =
      match type.width with | .w64 => eachWord op | _ => oneOp op := by
    rintro op ⟨signed, width⟩
    cases width <;> rfl
  cases op with
  | add => exact add_row type
  | sub => exact sub_row type
  | mulLo => exact mulLo_row type
  | mulHi => exact mulHi_row type
  | min => exact min_row type
  | max => exact max_row type
  | maxRelu => exact maxRelu_row type
  | and =>
    have row := bitwise_row .and (· &&& ·) and rfl Nat.testBit_and (fun _ _ => BitVec.toNat_and ..) type
    obtain ⟨signed, width⟩ := type
    cases width <;> exact row
  | or =>
    have row := bitwise_row .or (· ||| ·) or rfl Nat.testBit_or (fun _ _ => BitVec.toNat_or ..) type
    obtain ⟨signed, width⟩ := type
    cases width <;> exact row
  | xor =>
    have row := bitwise_row .xor (· ^^^ ·) xor rfl Nat.testBit_xor (fun _ _ => BitVec.toNat_xor ..) type
    obtain ⟨signed, width⟩ := type
    cases width <;> exact row

end AMDGPU.Lowering.Rows
