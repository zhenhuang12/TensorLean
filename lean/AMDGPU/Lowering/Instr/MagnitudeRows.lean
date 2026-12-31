import AMDGPU.Lowering.Instr.DoubleOrder
import AMDGPU.Lowering.Instr.HalfOrder
import AMDGPU.Lowering.Instr.MagnitudeRowsSpec

/-! Proofs for `min.xorsign.abs`. -/

namespace AMDGPU.Lowering.Rows

open F32 (order decode)

/-- `v_bfi_b32` with the complement of the sign bits. -/
theorem bfi_sign (sign magnitude a b : Word) : VOp3.bfi.eval (~~~sign) magnitude (a ^^^ b) = withSign sign magnitude a b := by
  change (~~~sign &&& magnitude) ||| (~~~(~~~sign) &&& (a ^^^ b)) = _
  rw [BitVec.not_not]
  rfl

theorem withSign_magnitude {width : Nat} (sign magnitude a b : BitVec width) :
    withSign sign magnitude a b &&& ~~~sign = magnitude &&& ~~~sign := by
  apply BitVec.eq_of_getLsbD_eq
  intro i small
  simp only [withSign, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, small, decide_true, Bool.true_and]
  cases sign.getLsbD i <;> simp

theorem withSign_sign {width : Nat} (sign magnitude a b : BitVec width) (i : Nat) (small : i < width)
    (set : sign.getLsbD i = true) : (withSign sign magnitude a b).getLsbD i = (a.getLsbD i ^^ b.getLsbD i) := by
  simp only [withSign, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_xor, set, small, decide_true,
    Bool.not_true, Bool.and_false, Bool.false_and, Bool.true_and, Bool.false_or]

/-- What the bits of a format have to satisfy. -/
theorem smaller_of_choice {width : Nat} (read : BitVec width → Value) (top : Nat) (small : top < width) (sign : BitVec width)
    (set : sign.getLsbD top = true)
    (magnitudes : ∀ code, read (code &&& ~~~sign) = magnitudeValue (read code))
    (signs : ∀ code, read code ≠ .nan → signOf (read code) = code.getLsbD top) (a b : BitVec width) (other : Bool)
    (closer : ∀ p q, order (magnitudeValue (read a)) = some p → order (magnitudeValue (read b)) = some q →
      if other then q ≤ p else p ≤ q) :
    SmallerMagnitude (read a) (read b) (read (withSign sign (if other then b else a) a b)) := by
  intro p q first second
  have number : ∀ v : Value, ∀ s, order (magnitudeValue v) = some s → v ≠ .nan := fun v s some_ nan => by
    rw [nan] at some_
    cases some_
  have magnitude : magnitudeValue (read (withSign sign (if other then b else a) a b)) =
      magnitudeValue (read (if other then b else a)) := by
    rw [← magnitudes, withSign_magnitude, magnitudes]
  have order_ : order (magnitudeValue (read (withSign sign (if other then b else a) a b))) = some (p ⊓ q) := by
    rw [magnitude]
    have := closer p q first second
    cases other with
    | false => simpa [inf_eq_left.mpr this] using first
    | true => simpa [inf_eq_right.mpr this] using second
  refine ⟨order_, ?_⟩
  rw [signs _ (number _ _ order_), signs a (number _ _ first), signs b (number _ _ second), withSign_sign _ _ _ _ _ small set]

/-! ### `.f32` -/

theorem word_sign (code : Word) (number : decode code ≠ .nan) : signOf (decode code) = code.getLsbD 31 := by
  unfold F32.decode at number ⊢
  dsimp only at number ⊢
  split_ifs at number ⊢ <;> first | rfl | exact absurd rfl number

/-- `v_cmp_gt_f32` of two magnitudes. -/
theorem word_closer (x y : Word) (a b : Value) (first : decode x = a) (second : decode y = b) (p q : WithBot (WithTop ℚ))
    (one : order (magnitudeValue a) = some p) (two : order (magnitudeValue b) = some q) :
    if VCmp.gtF32.eval (0x7fffffff &&& x) (0x7fffffff &&& y) then q ≤ p else p ≤ q := by
  have left : order (decode (0x7fffffff &&& x)) = some p := by rw [decode_magnitude, first, one]
  have right : order (decode (0x7fffffff &&& y)) = some q := by rw [decode_magnitude, second, two]
  change if F32.less (0x7fffffff &&& y) (0x7fffffff &&& x) then q ≤ p else p ≤ q
  rcases compare_masks (0x7fffffff &&& x) (0x7fffffff &&& y) with ⟨s, t, hs, ht, greater, -⟩ | ⟨none_, -⟩
  · rw [left] at hs
    rw [right] at ht
    cases hs
    cases ht
    rw [greater]
    by_cases h : q < p
    · simp [h, h.le]
    · simp [h, not_lt.mp h]
  · rw [left, right] at none_
    simp at none_

theorem smaller_magnitude_expected : SmallerMagnitudeExpected := by
  let other (a b : Word) := VCmp.gtF32.eval (0x7fffffff &&& a) (0x7fffffff &&& b)
  refine ⟨fun a b => withSign 0x80000000 (if other a b then b else a) a b, ?_, fun a b => ?_⟩
  · refine implements (by decide) rfl (by decide) fun sources bits count none expected found => ?_
    match sources, count with
    | [a, b], _ =>
      cases found
      refine ⟨?_, rfl⟩
      change [(VOp3.bfi.eval (~~~(0x80000000 : Word)) (if other a b then b else a) (a ^^^ b)).toNat] =
        [(withSign 0x80000000 (if other (BitVec.ofNat 32 a.toNat) (BitVec.ofNat 32 b.toNat) then BitVec.ofNat 32 b.toNat
          else BitVec.ofNat 32 a.toNat) (BitVec.ofNat 32 a.toNat) (BitVec.ofNat 32 b.toNat)).toNat]
      rw [BitVec.ofNat_toNat, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.setWidth_eq, bfi_sign]
  · refine smaller_of_choice decode 31 (by decide) 0x80000000 (by decide) (fun code => ?_) word_sign a b _
      fun p q first second => word_closer a b _ _ rfl rfl p q first second
    rw [BitVec.and_comm]
    exact decode_magnitude code

/-! ### Halves -/

theorem half_sign {element : Element} (short : element = .f16 ∨ element = .bf16) :
    (∀ code : Half, element.value ((0 : Half) ++ (code &&& ~~~(0x8000 : Half))) 0 = magnitudeValue (element.value ((0 : Half) ++ code) 0)) ∧
      ∀ code : Half, element.value ((0 : Half) ++ code) 0 ≠ .nan → signOf (element.value ((0 : Half) ++ code) 0) = code.getLsbD 15 := by
  rcases short with rfl | rfl <;> simp only [Element.value, half_low]
  · refine ⟨fun code => (f16_sign code).2, fun code number => ?_⟩
    unfold F16.decode at number ⊢
    dsimp only at number ⊢
    split_ifs at number ⊢ <;> first | rfl | exact absurd rfl number
  · refine ⟨fun code => (bf16_sign code).2, fun code number => ?_⟩
    unfold F32.decodeBf16 at number ⊢
    dsimp only at number ⊢
    split_ifs at number ⊢ <;> first | rfl | exact absurd rfl number

theorem half_of_word (element : Element) (short : element = .f16 ∨ element = .bf16) (word : Word) (high : Bool) :
    element.value ((0 : Half) ++ half word high) 0 = halfValue element word high := by
  have same : half (halfWord word high) false = half word high := by
    cases high with
    | false => rfl
    | true =>
      apply BitVec.eq_of_getLsbD_eq
      intro i small
      simp [half, halfWord]
  rcases short with rfl | rfl <;> simp only [halfValue, Element.value, half_low, same]

/-- The halves of a word with combined signs. -/
theorem half_withSign (word a b : Word) (high : Bool) :
    half (withSign 0x80008000 word a b) high = withSign 0x8000 (half word high) (half a high) (half b high) := by
  simp only [half, withSign, BitVec.extractLsb'_or, BitVec.extractLsb'_and, BitVec.extractLsb'_xor]
  have sign : (0x80008000 : Word).extractLsb' (if high then 16 else 0) 16 = 0x8000 := by cases high <;> decide
  have rest : (~~~(0x80008000 : Word)).extractLsb' (if high then 16 else 0) 16 = ~~~(0x8000 : Half) := by cases high <;> decide
  rw [sign, rest]

theorem half_of_joined (low high : Word) (upper : Bool) :
    half (VOp3.bfi.eval 0xffff low high) upper = if upper then half high true else half low false := by
  rw [joined_bits]
  cases upper
  · exact Ops.halves_low _ _
  · exact Ops.halves_high _ _

theorem smaller_half_expected : SmallerHalfExpected := by
  intro element short
  have widened : ∀ (code : Half), ∃ x : Word, decode x = element.value ((0 : Half) ++ code) 0 := fun code => by
    rcases short with rfl | rfl
    · refine ⟨F16.toF32 .gfx950 ((0 : Half) ++ code), ?_⟩
      rw [F16.decode_toF32]
      rfl
    · exact ⟨VOp2.lshlrev.eval 16 ((0 : Half) ++ code), widen_bf16 _⟩
  choose wide wide_value using widened
  -- The comparison depends on the values only.
  let other (a b : Word) (high : Bool) := VCmp.gtF32.eval (0x7fffffff &&& wide (half a high)) (0x7fffffff &&& wide (half b high))
  have choice : ∀ (a b x y : Word) (high : Bool), decode x = halfValue element a high → decode y = halfValue element b high →
      VCmp.gtF32.eval (0x7fffffff &&& x) (0x7fffffff &&& y) = other a b high := fun a b x y high first second => by
    have equal : ∀ u v u' v' : Word, decode u = decode u' → decode v = decode v' → VCmp.gtF32.eval u v = VCmp.gtF32.eval u' v' :=
      fun u v u' v' one two => by
        change F32.less v u = F32.less v' u'
        simp only [F32.less, one, two]
    apply equal <;> rw [decode_magnitude, decode_magnitude, wide_value, half_of_word element short] <;> congr 1
  refine ⟨fun a b high => withSign 0x8000 (half (if other a b high then b else a) high) (half a high) (half b high), ?_, ?_,
    fun a b high => ?_⟩
  · refine half_implements short (by decide) rfl (by decide) fun a b la lb ha hb la' lb' _ _ => ⟨?_, rfl⟩
    have evaluated : smallerHalf.eval [a, b, la, lb, ha, hb] [] =
        ([withSign 0x80008000 (if other a b false then b else a) a b], []) := by
      rw [← choice a b la lb false la' lb', ← bfi_sign]
      simp only [smallerHalf, smallerSteps]
      evaluate
      rfl
    change values [.w16] (smallerHalf.eval [a, b, la, lb, ha, hb] []).1 = _
    rw [evaluated]
    beta_reduce
    rw [← half_withSign]
    change [(withSign 0x80008000 (if other a b false then b else a) a b).toNat % 2 ^ 16] = [_]
    rw [half, BitVec.extractLsb'_toNat]
    simp
  · refine half_implements short (by decide) rfl (by decide) fun a b la lb ha hb la' lb' ha' hb' => ⟨?_, rfl⟩
    have evaluated : smallerHalves.eval [a, b, la, lb, ha, hb] [] =
        ([withSign 0x80008000 (VOp3.bfi.eval 0xffff (if other a b false then b else a) (if other a b true then b else a)) a b], []) := by
      rw [← choice a b la lb false la' lb', ← choice a b ha hb true ha' hb', ← bfi_sign]
      simp only [smallerHalves, smallerSteps]
      evaluate
      rfl
    change values [.w32] (smallerHalves.eval [a, b, la, lb, ha, hb] []).1 = _
    rw [evaluated]
    refine congrArg (fun word : Word => [word.toNat]) ?_
    have both : ∀ word : Word, word = half word true ++ half word false := fun word => by
      apply BitVec.eq_of_getLsbD_eq
      intro i small
      refine Eq.trans ?_ (BitVec.getLsbD_append (x := half word true) (y := half word false) (i := i)).symm
      by_cases inside : i < 16
      · simp [half, inside]
      · have : 16 + (i - 16) = i := by omega
        simp [half, inside, this, show i - 16 < 16 by omega]
    rw [both (withSign _ _ _ _), half_withSign, half_withSign, half_of_joined, half_of_joined]
    rfl
  · obtain ⟨magnitudes, signs⟩ := half_sign short
    have := smaller_of_choice (fun code : Half => element.value ((0 : Half) ++ code) 0) 15 (by decide) 0x8000 (by decide)
      magnitudes signs (half a high) (half b high) (other a b high)
      fun p q first second => word_closer _ _ _ _ (wide_value _) (wide_value _) p q first second
    simp only [half_of_word element short] at this
    have same : half (if other a b high then b else a) high = if other a b high then half b high else half a high := by
      split_ifs <;> rfl
    beta_reduce
    rw [same]
    exact this

/-! ### `.f64` -/

theorem double_sign (code : Double) (number : F64.decode code ≠ .nan) : signOf (F64.decode code) = code.getLsbD 63 := by
  unfold F64.decode at number ⊢
  dsimp only at number ⊢
  split_ifs at number ⊢ <;> first | rfl | exact absurd rfl number

/-- The magnitude of a finite code by its fields. -/
def doubleMagnitude (exponent mantissa : ℕ) : ℚ :=
  if exponent = 0 then mantissa * (2 : ℚ) ^ (-1074 : ℤ) else (mantissa + 2 ^ 52) * (2 : ℚ) ^ ((exponent : ℤ) - 1075)

theorem double_magnitude_mono {e f m n : ℕ} (small : m < 2 ^ 52) (order_ : e < f ∨ e = f ∧ m ≤ n) :
    doubleMagnitude e m ≤ doubleMagnitude f n := by
  have small' : (m : ℚ) ≤ 2 ^ 52 := by exact_mod_cast small.le
  rcases order_ with below | ⟨rfl, le⟩
  · have positive : f ≠ 0 := by omega
    have lower : (2 : ℚ) ^ 52 * 2 ^ ((f : ℤ) - 1075) ≤ doubleMagnitude f n := by
      rw [doubleMagnitude, ite_eq_right positive]
      gcongr
      simp
    refine le_trans ?_ lower
    unfold doubleMagnitude
    split_ifs with zero
    · refine mul_le_mul small' (zpow_le_zpow_right₀ (by norm_num) (by omega)) (by positivity) (by positivity)
    · calc ((m : ℚ) + 2 ^ 52) * 2 ^ ((e : ℤ) - 1075) ≤ (2 ^ 52 + 2 ^ 52) * 2 ^ ((e : ℤ) - 1075) := by gcongr
        _ = 2 ^ 52 * 2 ^ ((e : ℤ) - 1075 + 1) := by rw [zpow_add_one₀ two_ne_zero]; ring
        _ ≤ _ := by
          gcongr
          · norm_num
          · omega
  · have : (m : ℚ) ≤ n := by exact_mod_cast le
    unfold doubleMagnitude
    split_ifs <;> gcongr

/-- The fields of a code, as its number without the sign. -/
theorem double_fields (code : Double) :
    (code &&& 0x7fffffffffffffff).toNat = F64.exponent code * 2 ^ 52 + (code.extractLsb' 0 52).toNat := by
  have masked : (code &&& 0x7fffffffffffffff).toNat = code.toNat % 2 ^ 63 := by
    rw [BitVec.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod code.toNat 63
  rw [masked, F64.exponent, BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have := code.isLt
  omega

/-- Magnitudes have the order of their codes. -/
theorem double_order_mono (a b : Double) (le : (a &&& 0x7fffffffffffffff).toNat ≤ (b &&& 0x7fffffffffffffff).toNat)
    (p q : WithBot (WithTop ℚ)) (first : order (magnitudeValue (F64.decode a)) = some p)
    (second : order (magnitudeValue (F64.decode b)) = some q) : p ≤ q := by
  rw [double_fields, double_fields] at le
  have boundA := (a.extractLsb' 0 52).isLt
  have boundB := (b.extractLsb' 0 52).isLt
  have topA : F64.exponent a < 2 ^ 11 := (a.extractLsb' 52 11).isLt
  have topB : F64.exponent b < 2 ^ 11 := (b.extractLsb' 52 11).isLt
  have value : ∀ code : Double, magnitudeValue (F64.decode code) =
      if F64.exponent code = 2047 then if (code.extractLsb' 0 52).toNat = 0 then .inf false else .nan
      else .finite false (doubleMagnitude (F64.exponent code) (code.extractLsb' 0 52).toNat) := fun code => by
    simp only [F64.decode, doubleMagnitude]
    split_ifs <;> rfl
  rw [value] at first second
  generalize F64.exponent a = e at *
  generalize F64.exponent b = f at *
  generalize (a.extractLsb' 0 52).toNat = m at *
  generalize (b.extractLsb' 0 52).toNat = n at *
  by_cases infinite : f = 2047
  · by_cases zero : n = 0
    · simp only [infinite, zero, ite_true, order, Option.some.injEq] at second
      rw [← second]
      exact le_top
    · simp only [infinite, zero, ite_true, ite_false, order, reduceCtorEq] at second
  · have finite : e ≠ 2047 := by omega
    simp only [infinite, finite, ite_false, order, F32.signed, Bool.false_eq_true, Option.some.injEq] at first second
    rw [← first, ← second]
    have := double_magnitude_mono (e := e) (f := f) (n := n) boundA (by omega)
    exact_mod_cast this

theorem smaller_double_expected : SmallerDoubleExpected := by
  let other (a b : Double) : Bool := decide ((b &&& 0x7fffffffffffffff).toNat < (a &&& 0x7fffffffffffffff).toNat)
  refine ⟨fun a b => withSign 0x8000000000000000 (if other a b then b else a) a b, ?_, fun a b => ?_⟩
  · refine implements (by decide) rfl (by decide) fun sources bits count none expected found => ?_
    match sources, count with
    | [a, a', b, b'], _ =>
      cases found
      refine ⟨?_, rfl⟩
      have back : ∀ c c' : Word, BitVec.ofNat 64 (c.toNat + 2 ^ 32 * c'.toNat) = c' ++ c := fun c c' => by
        rw [← wide_append]
        exact (BitVec.ofNat_toNat 64 _).trans (BitVec.setWidth_eq _)
      have borrow : (Ops.subbU32 (0x7fffffff &&& b') (0x7fffffff &&& a') (Ops.subbU32 b a false).2).2 = other (a' ++ a) (b' ++ b) := by
        have mask : ∀ c c' : Word, ((c' ++ c : Double) &&& 0x7fffffffffffffff).toNat = c.toNat + 2 ^ 32 * ((0x7fffffff : Word) &&& c').toNat := by
          intro c c'
          have join : (0x7fffffffffffffff : Double) = (0x7fffffff : Word) ++ BitVec.allOnes 32 := by decide
          rw [join, BitVec.and_append, BitVec.and_allOnes, wide_append, BitVec.and_comm]
        have := a.isLt
        have := b.isLt
        simp only [other, mask, Ops.subbU32, Bool.toNat_false, Nat.add_zero]
        apply decide_eq_decide.mpr
        by_cases h : b.toNat < a.toNat <;> simp only [h, decide_true, decide_false, Bool.toNat_true, Bool.toNat_false] <;> omega
      have evaluated : smallerDouble.eval [a, a', b, b'] bits =
          ([if other (a' ++ a) (b' ++ b) then b else a,
            withSign 0x80000000 (if other (a' ++ a) (b' ++ b) then b' else a') a' b'], []) := by
        rw [← borrow, ← bfi_sign]
        simp only [smallerDouble]
        evaluate
        rfl
      change values [.w64] (smallerDouble.eval [a, a', b, b'] bits).1 = _
      rw [evaluated, code_of_words]
      change _ = [(withSign _ (if other (BitVec.ofNat 64 (a.toNat + 2 ^ 32 * a'.toNat)) (BitVec.ofNat 64 (b.toNat + 2 ^ 32 * b'.toNat)) then
        (BitVec.ofNat 64 (b.toNat + 2 ^ 32 * b'.toNat)) else (BitVec.ofNat 64 (a.toNat + 2 ^ 32 * a'.toNat)))
        (BitVec.ofNat 64 (a.toNat + 2 ^ 32 * a'.toNat)) (BitVec.ofNat 64 (b.toNat + 2 ^ 32 * b'.toNat))).toNat]
      rw [back, back]
      refine congrArg (fun code : Double => [code.toNat]) ?_
      have sign : (0x8000000000000000 : Double) = (0x80000000 : Word) ++ (0 : Word) := by decide
      have rest : ~~~((0x80000000 : Word) ++ (0 : Word)) = (~~~(0x80000000 : Word)) ++ BitVec.allOnes 32 := by decide
      have parts : ∀ c c' : Word, withSign ((0x80000000 : Word) ++ (0 : Word)) (c' ++ c) (a' ++ a) (b' ++ b) =
          withSign 0x80000000 c' a' b' ++ c := fun c c' => by
        simp only [withSign]
        rw [rest, BitVec.and_append, BitVec.xor_append, BitVec.and_append, BitVec.or_append, BitVec.allOnes_and,
          show c ||| (0 : Word) &&& (a ^^^ b) = c by simp]
      rw [sign]
      cases other (a' ++ a) (b' ++ b) <;> exact (parts _ _).symm
  · refine smaller_of_choice F64.decode 63 (by decide) 0x8000000000000000 (by decide) (fun code => double_magnitude code) double_sign
      a b _ fun p q first second => ?_
    by_cases below : (b &&& 0x7fffffffffffffff).toNat < (a &&& 0x7fffffffffffffff).toNat
    · simp only [other, below, decide_true, ite_true]
      exact double_order_mono b a below.le q p second first
    · simp only [other, below, decide_false, Bool.false_eq_true, ite_false]
      exact double_order_mono a b (not_lt.mp below) p q first second

end AMDGPU.Lowering.Rows
