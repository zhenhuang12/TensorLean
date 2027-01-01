import AMDGPU.Lowering.Instr.ConversionRows
import AMDGPU.Lowering.Instr.ElementArithmetic
import AMDGPU.Lowering.Instr.FloatRows
import AMDGPU.Lowering.Instr.Half
import AMDGPU.Lowering.Instr.IdealSpec
import AMDGPU.Lowering.Instr.OnceRows
import AMDGPU.Lowering.Instr.RoundFacts
import AMDGPU.Reconstruct.Numerics.TensorCore
import AMDGPU.Symbolic.MetaTheory.Representable

/-! The rounded results of the float rows are the exact results of `IdealSpec`, rounded once. -/

namespace AMDGPU

open Spec.Numerics (FloatFormat roundTo)
open Rounding
open F32 (signed order)

/-! ### Rounding in any format -/

namespace Line

theorem format_neg (F : FloatFormat) (x : ℚ) : F.round (-x) = -F.round x := roundTo_neg _ _ x

theorem format_zero (F : FloatFormat) : F.round (0 : ℚ) = 0 := roundTo_zero _ _

theorem format_nonneg (F : FloatFormat) {x : ℚ} (h : 0 ≤ x) : 0 ≤ F.round x := roundTo_nonneg h

theorem format_abs (F : FloatFormat) (x : ℚ) : |F.round x| = F.round |x| := abs_roundTo _ _ x

/-- 1 is a number of the format, so rounding does not pass it. -/
theorem round_one_side {F : FloatFormat} (low : F.emin ≤ 0) {x : ℚ} (positive : 0 < x) :
    (1 ≤ x → 1 ≤ F.round x) ∧ (x ≤ 1 → F.round x ≤ 1) := by
  have side := F32.round_side (p := F.p) (emin := F.emin) (by unfold FloatFormat.p; omega) (2 ^ F.mbits) (-F.mbits)
    (by unfold FloatFormat.p; exact Nat.pow_lt_pow_right (by norm_num) (by omega)) (by unfold FloatFormat.p; push_cast; omega)
    positive
  have unit : ((2 ^ F.mbits : ℕ) : ℚ) * 2 ^ (-(F.mbits : ℤ)) = 1 := by
    push_cast
    rw [zpow_neg, zpow_natCast]
    exact mul_inv_cancel₀ (by positivity)
  rw [unit] at side
  exact side

theorem round_one {F : FloatFormat} (low : F.emin ≤ 0) : F.round (1 : ℚ) = 1 :=
  le_antisymm ((round_one_side low one_pos).2 le_rfl) ((round_one_side low one_pos).1 le_rfl)

/-- Clamping to [0, 1] and rounding can change places. -/
theorem round_clamp {F : FloatFormat} (low : F.emin ≤ 0) (x : ℚ) :
    F.round (max 0 (min 1 x)) = max 0 (min 1 (F.round x)) := by
  rcases le_or_gt x 0 with negative | positive
  · have below : F.round x ≤ 0 := by
      have := format_nonneg F (neg_nonneg.mpr negative)
      rw [format_neg] at this
      linarith
    rw [min_eq_right (by linarith), max_eq_left negative, min_eq_right (by linarith), max_eq_left below, format_zero]
  · have side := round_one_side low positive
    have above := format_nonneg F positive.le
    rcases le_total x 1 with small | large
    · rw [min_eq_right small, max_eq_right positive.le, min_eq_right (side.2 small), max_eq_right above]
    · rw [min_eq_left large, max_eq_right zero_le_one, min_eq_left (side.1 large), max_eq_right zero_le_one, round_one low]

theorem order_number (negative : Bool) (x : ℚ) : order (.finite negative x) = some (number (signed negative x)) := rfl

theorem signed_abs (x : ℚ) : signed (decide (x < 0)) |x| = x := by
  rcases lt_or_ge x 0 with negative | positive
  · simp [signed, negative, abs_of_neg negative]
  · simp [signed, not_lt.mpr positive, abs_of_nonneg positive]

theorem signed_round (F : FloatFormat) (x : ℚ) : signed (decide (x < 0)) |F.round x| = F.round x := by
  rw [format_abs]
  rcases lt_or_ge x 0 with negative | positive
  · simp [signed, negative, abs_of_neg negative, format_neg]
  · simp [signed, not_lt.mpr positive, abs_of_nonneg positive]

/-! ### The relation of a rounded value to its exact result -/

theorem rounded_number (F : FloatFormat) (x : ℚ) (value : Value) :
    (number x).RoundedTo F value ↔
      if |F.round x| ≤ F.maxFinite then order value = some (number (F.round x)) else value = .inf (x < 0) := Iff.rfl

theorem round_signed (F : FloatFormat) (negative : Bool) (x : ℚ) : F.round (signed negative x) = signed negative (F.round x) := by
  cases negative
  · rfl
  · exact format_neg F x

/-- Numbers with a rounded magnitude. The magnitude is not negative, or the range is not exceeded. -/
theorem rounded_magnitude {F : FloatFormat} (top : (0 : ℚ) ≤ F.maxFinite) (negative : Bool) {m : ℚ}
    (known : 0 ≤ m ∨ |F.round m| ≤ F.maxFinite) :
    (number (signed negative m)).RoundedTo F (if F.maxFinite < F.round m then .inf negative else .finite negative (F.round m)) := by
  have size : |F.round (signed negative m)| = |F.round m| := by
    rw [round_signed]; cases negative <;> simp [signed]
  rw [rounded_number, size]
  split_ifs with fits above above
  · exact absurd (le_abs_self _) (not_le.mpr (fits.trans_lt above))
  · rw [order_number, round_signed]
  · have nonneg : 0 ≤ m := known.resolve_right fits
    have positive : 0 < m := nonneg.lt_of_ne fun zero => by
      rw [← zero, format_zero] at above
      exact absurd above (not_lt.mpr top)
    cases negative <;> simp [signed, positive, positive.le]
  · have nonneg : 0 ≤ m := known.resolve_right fits
    rw [abs_of_nonneg (format_nonneg F nonneg)] at fits
    exact absurd (not_lt.mp above) fits

/-- Numbers that were rounded with their sign apart, as `F32.rounded` and `F64.rounded` do. -/
theorem rounded_exact {F : FloatFormat} (top : (0 : ℚ) ≤ F.maxFinite) (x : ℚ) (zeroNegative : Bool) {value : Value}
    (is : value = if x = 0 then .finite zeroNegative 0
      else if |F.round x| ≤ F.maxFinite then .finite (x < 0) |F.round x| else .inf (x < 0)) :
    (number x).RoundedTo F value := by
  subst is
  rw [rounded_number]
  split_ifs with fits zero zero
  · rw [zero, format_zero, order_number]; cases zeroNegative <;> simp [signed]
  · rw [order_number, signed_round]
  · rw [zero, format_zero, abs_zero] at fits
    exact absurd top fits
  · rfl

theorem maxFinite_ge_one (element : Lowering.Rows.Element) : (1 : ℚ) ≤ element.format.maxFinite := by
  cases element
  case f64 =>
    rw [Lowering.Rows.Element.format, F64.maxFinite_eq]
    exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_zpow₀ (by norm_num) (by norm_num))
  all_goals
    norm_num [Lowering.Rows.Element.format, FloatFormat.maxFinite, FloatFormat.emax, FloatFormat.fp32, FloatFormat.fp16,
      FloatFormat.bf16]

theorem emin_nonpos (element : Lowering.Rows.Element) : element.format.emin ≤ 0 := by
  cases element <;> decide

/-- A value clamped after it was rounded is the clamped exact result, rounded. -/
theorem rounded_sat {element : Lowering.Rows.Element} {exact : Line} {before after : Value}
    (rounded : exact.RoundedTo element.format before) (clamped : Lowering.Rows.Clamped before after) :
    exact.sat.RoundedTo element.format after := by
  have low := emin_nonpos element
  have top := maxFinite_ge_one element
  generalize element.format = F at *
  have unit (y : ℚ) (range : |F.round y| ≤ 1) (is : order after = some (number (F.round y))) : (number y).RoundedTo F after := by
    rw [rounded_number, ite_eq_left (range.trans top)]
    exact is
  have zero (is : order after = some (number 0)) : (number 0).RoundedTo F after :=
    unit 0 (by simp [format_zero]) (by rw [format_zero]; exact is)
  have one (is : order after = some (number 1)) : (number 1).RoundedTo F after :=
    unit 1 (by simp [round_one low]) (by rw [round_one low]; exact is)
  rcases exact with _ | _ | x
  · obtain rfl : before = .inf true := rounded
    exact zero (clamped ⊥ rfl)
  · obtain rfl : before = .inf false := rounded
    exact one (clamped ⊤ rfl)
  · change (number x).RoundedTo F before at rounded
    change (number (max 0 (min 1 x))).RoundedTo F after
    rw [rounded_number] at rounded
    split_ifs at rounded with fits
    · refine unit _ ?_ ?_
      · rw [round_clamp low, abs_le]
        exact ⟨by linarith [le_max_left 0 (min 1 (F.round x))], max_le zero_le_one (min_le_left _ _)⟩
      · rw [round_clamp low, clamped _ rounded]
        have swap : max 0 (min 1 (F.round x)) = min (max (F.round x) 0) 1 := by
          rw [max_min_distrib_left, max_eq_right (zero_le_one (α := ℚ)), max_comm, min_comm]
        rw [swap]
        rfl
    · subst rounded
      rcases lt_or_ge x 0 with negative | positive
      · rw [min_eq_right (by linarith), max_eq_left negative.le]
        exact zero (clamped ⊥ (by simp [negative, order]))
      · have large : 1 ≤ x := by
          by_contra small
          rw [not_le] at small
          refine fits ?_
          rcases positive.eq_or_lt with rfl | positive
          · rw [format_zero, abs_zero]; linarith
          · rw [abs_of_nonneg (format_nonneg F positive.le)]
            exact ((round_one_side low positive).2 small.le).trans top
        rw [min_eq_left large, max_eq_right zero_le_one]
        exact one (clamped ⊤ (by simp [not_lt.mpr positive, order]))

end Line

namespace Lowering.Rows

open Line

/-! ### Exact results -/

/-- The place of an exact result of the machine on the number line. -/
def place : Exact → Option Line
  | .nan => none
  | .inf negative => some (infinity !negative)
  | .number x _ => some (Line.number x)

theorem exact_order (e : Exact) : order e.value = place e := by
  rcases e with _ | negative | ⟨x, z⟩
  · rfl
  · cases negative <;> rfl
  · change some (Line.number (signed (if x = 0 then z else decide (x < 0)) |x|)) = some (Line.number x)
    split_ifs with zero
    · rw [zero, abs_zero]; cases z <;> simp [signed]
    · rw [Line.signed_abs]

/-- The magnitude of a number is not negative. -/
def Proper (value : Value) : Prop := ∀ negative magnitude, value = .finite negative magnitude → 0 ≤ magnitude

theorem add_ideal (a b : Value) :
    place (Exact.add a b) = (order a).bind fun x => (order b).bind fun y => Line.add x y := by
  rcases a with _ | s | ⟨s, x⟩ <;> rcases b with _ | t | ⟨t, y⟩
  all_goals first
    | rfl
    | (cases s <;> rfl)
    | (cases t <;> rfl)
    | (cases s <;> cases t <;> rfl)

theorem sub_ideal (a b : Value) :
    place (Exact.add a (F32.opposite b)) = (order a).bind fun x => (order b).bind fun y => Line.sub x y := by
  have negated : order (F32.opposite b) = (order b).map Line.neg := by
    rcases b with _ | t | ⟨t, y⟩
    · rfl
    · cases t <;> rfl
    · cases t
      · rfl
      · change some (Line.number y) = some (Line.number (- -y))
        rw [neg_neg]
  rw [add_ideal, negated]
  cases order a <;> cases order b <;> rfl

theorem infinite_product (s t : Bool) {y : ℚ} (nonneg : 0 ≤ y) :
    place (if y = 0 then .nan else .inf (s ^^ t)) =
      if signed t y = 0 then none else some (infinity ((!s) == decide (0 < signed t y))) := by
  rcases nonneg.eq_or_lt with rfl | positive
  · cases t <;> simp [signed, place]
  · cases s <;> cases t <;> simp [signed, place, positive, positive.ne', not_lt.mpr positive.le]

theorem mul_ideal {a b : Value} (ha : Proper a) (hb : Proper b) :
    place (Exact.mul a b) = (order a).bind fun x => (order b).bind fun y => Line.mul x y := by
  rcases a with _ | s | ⟨s, x⟩ <;> rcases b with _ | t | ⟨t, y⟩
  case inf.finite =>
    refine (infinite_product s t (hb _ _ rfl)).trans ?_
    cases s <;> rfl
  case finite.inf =>
    have swapped := infinite_product t s (ha _ _ rfl)
    refine swapped.trans ?_
    cases t <;> rfl
  all_goals first
    | rfl
    | (cases s <;> rfl)
    | (cases t <;> rfl)
    | (cases s <;> cases t <;> rfl)

theorem infinite_sum (negative : Bool) (c : Value) :
    place (Exact.fma.infPlus negative c) = (order c).bind fun z => Line.add (infinity !negative) z := by
  rcases c with _ | u | _
  · rfl
  · cases negative <;> cases u <;> rfl
  · cases negative <;> rfl

/-- The product, and then the sum. -/
theorem fma_steps (a b c : Value) :
    place (Exact.fma a b c) = (place (Exact.mul a b)).bind fun product => (order c).bind fun z => Line.add product z := by
  have mixed (negative : Bool) (y : ℚ) : place (if y = 0 then .nan else Exact.fma.infPlus negative c) =
      (place (if y = 0 then .nan else .inf negative)).bind fun product => (order c).bind fun z => Line.add product z := by
    split_ifs
    · rfl
    · exact infinite_sum negative c
  have missing (negative : Bool) (y : ℚ) :
      none = (place (if y = 0 then .nan else .inf negative)).bind fun _ => (none : Option Line) := by
    split_ifs <;> rfl
  rcases a with _ | s | ⟨s, x⟩ <;> rcases b with _ | t | ⟨t, y⟩
  case inf.inf =>
    rcases c with _ | u | ⟨u, z⟩
    · rfl
    · exact infinite_sum (s ^^ t) (.inf u)
    · exact infinite_sum (s ^^ t) (.finite u z)
  case inf.finite =>
    rcases c with _ | _ | _
    · exact missing _ y
    · exact mixed _ y
    · exact mixed _ y
  case finite.inf =>
    rcases c with _ | _ | _
    · exact missing _ x
    · exact mixed _ x
    · exact mixed _ x
  case finite.finite =>
    rcases c with _ | u | _
    · rfl
    · cases u <;> rfl
    · rfl
  all_goals rcases c with _ | _ | _ <;> rfl

/-- The exact results of the machine are those of the number line. -/
theorem exact_ideal (op : ElementOp) {a b : Value} (c : Value) (ha : Proper a) (hb : Proper b) :
    place (op.exact a b c) = op.ideal a b c := by
  cases op with
  | add => exact add_ideal a b
  | sub => exact sub_ideal a b
  | mul => exact mul_ideal ha hb
  | fma =>
    refine (fma_steps a b c).trans ?_
    rw [mul_ideal ha hb]
    change _ = (order a).bind fun x => (order b).bind fun y => (order c).bind fun z => Line.fma x y z
    cases order a with
    | none => rfl
    | some x =>
      cases order b with
      | none => rfl
      | some y =>
        cases order c with
        | none =>
          change (Line.mul x y).bind (fun _ => none) = none
          cases Line.mul x y <;> rfl
        | some z => rfl

/-! ### Codes of the types -/

theorem decode_double (code : Double) : F64.decode code = FloatCode.decode F64.format code := by
  have sign : decide (code.toNat / 2 ^ 63 = 1) = code.getLsbD 63 := by
    rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
    have := code.isLt
    congr 1
    exact propext ⟨fun h => by omega, fun h => by omega⟩
  have exponent : (code.extractLsb' 52 11).toNat = code.toNat / 2 ^ 52 % 2 ^ 11 := by
    simp [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have fraction : (code.extractLsb' 0 52).toNat = code.toNat % 2 ^ 52 := by
    simp [BitVec.extractLsb'_toNat]
  rw [F64.decode, F64.exponent, exponent, fraction, ← sign]
  change _ = FloatCode.valueOf F64.format (decide (code.toNat / 2 ^ 63 = 1)) (code.toNat / 2 ^ 52 % 2 ^ 11) (code.toNat % 2 ^ 52)
  generalize code.toNat / 2 ^ 52 % 2 ^ 11 = e
  generalize code.toNat % 2 ^ 52 = f
  simp only [FloatCode.valueOf, FloatCode.magnitudeOf, F64.format, FloatFormat.emin]
  norm_num
  split_ifs <;> first | rfl | (congr 2; congr 1; ring)

/-- The registers hold a code of the type. -/
theorem element_code (element : Element) (low high : Word) :
    ∃ code : BitVec (FloatCode.width element.format), element.value low high = FloatCode.decode element.format code := by
  cases element with
  | f32 => exact ⟨low, (FloatCode.register_formats_expected.1 low).symm⟩
  | f16 => exact ⟨half low false, (Symbolic.decode_fp16 _).trans (Reconstruct.Numerics.codeValue_eq .fp16 (half low false))⟩
  | bf16 => exact ⟨half low false, (FloatCode.register_formats_expected.2 _).symm⟩
  | f64 => exact ⟨high ++ low, decode_double _⟩

theorem format_ieee (element : Element) : element.format.nonFinite = .ieee := by cases element <;> rfl

/-- A finite code has a short significand on the grid of its format, below the largest number. -/
theorem code_number {F : FloatFormat} (kind : F.nonFinite = .ieee) (range : F.emin ≤ F.emax) {code : BitVec (FloatCode.width F)} {negative : Bool} {m : ℚ}
    (value : FloatCode.decode F code = .finite negative m) :
    ∃ (n : ℕ) (k : ℤ), n < 2 ^ (F.mbits + 1) ∧ F.emin - F.mbits ≤ k ∧ k ≤ F.emax - F.mbits ∧ m = n * 2 ^ k := by
  obtain ⟨s, e, f, he, hf, rfl⟩ := FloatCode.exists_fields F code
  rw [FloatCode.decode_ofFields F s he hf] at value
  have finite : e ≠ 2 ^ F.ebits - 1 := by
    rintro rfl
    simp only [FloatCode.valueOf, kind, ite_true] at value
    split_ifs at value
  obtain ⟨_, rfl, _⟩ := FloatCode.valueOf_finite value
  have top : F.emax = 2 ^ F.ebits - 2 - F.bias := by simp [FloatFormat.emax, kind]
  have most : (e : ℤ) + 2 ≤ 2 ^ F.ebits := by
    have : e + 2 ≤ 2 ^ F.ebits := by omega
    exact_mod_cast this
  have power : 2 ^ (F.mbits + 1) = 2 * 2 ^ F.mbits := by ring
  rw [FloatCode.magnitudeOf]
  split_ifs with zero
  · exact ⟨f, F.emin - F.mbits, by omega, le_rfl, by omega, rfl⟩
  · refine ⟨f + 2 ^ F.mbits, e - F.bias - F.mbits, by omega, ?_, by rw [top]; linarith, by push_cast; rfl⟩
    unfold FloatFormat.emin
    omega

theorem emin_le_emax (element : Element) : element.format.emin ≤ element.format.emax := by cases element <;> decide

/-- A number of the format is not changed by rounding and is not out of range. -/
theorem number_held {F : FloatFormat} (kind : F.nonFinite = .ieee) {n : ℕ} {k : ℤ} (short : n < 2 ^ (F.mbits + 1))
    (low : F.emin - F.mbits ≤ k) (high : k ≤ F.emax - F.mbits) :
    F.round ((n : ℚ) * 2 ^ k) = n * 2 ^ k ∧ (n : ℚ) * 2 ^ k ≤ F.maxFinite := by
  constructor
  · rcases Nat.eq_zero_or_pos n with rfl | positive
    · rw [Nat.cast_zero, zero_mul, format_zero]
    · have side := F32.round_side (p := F.p) (emin := F.emin) (by unfold FloatFormat.p; omega) n k short
        (by unfold FloatFormat.p; push_cast; omega) (x := n * 2 ^ k) (by positivity)
      exact le_antisymm (side.2 le_rfl) (side.1 le_rfl)
  · have largest : (F.maxFinite : ℚ) = (2 ^ (F.mbits + 1) - 1) * 2 ^ (F.emax - F.mbits) := by
      rw [FloatFormat.maxFinite, ite_eq_right (by rw [kind]; decide), zpow_sub₀ two_ne_zero, zpow_neg, zpow_natCast, pow_succ]
      field_simp
    have count : (n : ℚ) ≤ 2 ^ (F.mbits + 1) - 1 := by
      have : n + 1 ≤ 2 ^ (F.mbits + 1) := short
      have : ((n + 1 : ℕ) : ℚ) ≤ ((2 ^ (F.mbits + 1) : ℕ) : ℚ) := by exact_mod_cast this
      push_cast at this
      linarith
    rw [largest]
    exact mul_le_mul count (zpow_le_zpow_right₀ (by norm_num) high) (by positivity) (le_trans (Nat.cast_nonneg n) count)

theorem element_number {element : Element} {low high : Word} {negative : Bool} {m : ℚ}
    (value : element.value low high = .finite negative m) :
    0 ≤ m ∧ element.format.round m = m ∧ m ≤ element.format.maxFinite := by
  obtain ⟨code, is⟩ := element_code element low high
  obtain ⟨n, k, short, least, most, rfl⟩ := code_number (format_ieee element) (emin_le_emax element) (is ▸ value)
  exact ⟨by positivity, number_held (format_ieee element) short least most⟩

theorem element_proper (element : Element) (low high : Word) : Proper (element.value low high) :=
  fun _ _ value => (element_number value).1

theorem word_proper (word : Word) : Proper (F32.decode word) := element_proper .f32 word 0

theorem rounded_held_expected : RoundedHeldExpected := by
  intro element ideal value low high held rounded
  cases is : element.value low high with
  | nan => rw [is] at held; cases held
  | inf negative =>
    rw [is] at held
    cases negative <;> obtain rfl := Option.some.inj held
    · obtain rfl : value = .inf false := rounded
      rfl
    · obtain rfl : value = .inf true := rounded
      rfl
  | finite negative m =>
    obtain ⟨nonneg, fixed, most⟩ := element_number is
    rw [is, order_number] at held
    obtain rfl := Option.some.inj held
    have same : element.format.round (signed negative m) = signed negative m := by rw [round_signed, fixed]
    have size : |signed negative m| = m := by cases negative <;> simp [signed, abs_of_nonneg nonneg]
    rw [rounded_number, same, size, ite_eq_left most] at rounded
    exact rounded

/-! ### Rounded results -/

theorem top_nonneg (element : Element) : (0 : ℚ) ≤ element.format.maxFinite := zero_le_one.trans (maxFinite_ge_one element)

/-- A binary32 result that is rounded once. -/
theorem word_rounded (e : Exact) : Element.f32.Result false (place e) (e.round F32.rounded) := by
  rcases e with _ | negative | ⟨x, z⟩
  · rfl
  · cases negative <;> rfl
  · refine rounded_exact (top_nonneg .f32) x z ?_
    simp only [Exact.round, F32.rounded, F32.noOverflow_expected x]
    rfl

/-- A binary64 result that is rounded once. -/
theorem double_rounded (e : Exact) : Element.f64.Result false (place e) (e.round F64.rounded) := by
  rcases e with _ | negative | ⟨x, z⟩
  · rfl
  · cases negative <;> rfl
  · refine rounded_exact (top_nonneg .f64) x z ?_
    simp only [Exact.round, F64.rounded, Element.format, ← not_lt, ite_not]

theorem clamped_result {element : Element} {ideal : Option Line} {before after : Value} (result : element.Result false ideal before)
    (clamped : Clamped before after) : element.Result true ideal after := by
  cases ideal with
  | none => trivial
  | some exact => exact rounded_sat result clamped

/-- The place of a clamped value. -/
theorem clamp_line (p : Line) : (p ⊔ ((0 : ℚ) : WithTop ℚ)) ⊓ ((1 : ℚ) : WithTop ℚ) = p.sat := by
  rcases p with _ | _ | x
  · rfl
  · rfl
  · have swap : max 0 (min 1 x) = min (max x 0) 1 := by
      rw [max_min_distrib_left, max_eq_right (zero_le_one (α := ℚ)), max_comm, min_comm]
    change _ = Line.number (max 0 (min 1 x))
    rw [swap]
    rfl

theorem sat_unit {element : Element} (p : Line) :
    ∃ y : ℚ, p.sat = Line.number y ∧ |element.format.round y| ≤ element.format.maxFinite := by
  have low := emin_nonpos element
  have top := maxFinite_ge_one element
  rcases p with _ | _ | x
  · exact ⟨0, rfl, by rw [format_zero, abs_zero]; linarith⟩
  · exact ⟨1, rfl, by rw [round_one low, abs_one]; exact top⟩
  · refine ⟨max 0 (min 1 x), rfl, ?_⟩
    rw [round_clamp low, abs_of_nonneg (le_max_left _ _)]
    exact (max_le zero_le_one (min_le_left _ _)).trans top

/-- A value of a 16-bit type that is rounded once from a number. -/
theorem short_rounded {element : Element} (short : element = .f16 ∨ element = .bf16) {exact : Value} {ideal : Line} {word : Word}
    (holds : element.HoldsOnce exact word) (is : order exact = some ideal)
    (known : Proper exact ∨ ∃ y, ideal = Line.number y ∧ |element.format.round y| ≤ element.format.maxFinite) :
    ideal.RoundedTo element.format (element.value word 0) := by
  have shape : element.value word 0 = match exact with
      | .nan => .nan
      | .inf negative => .inf negative
      | .finite negative m =>
        if element.format.maxFinite < element.format.round m then .inf negative else .finite negative (element.format.round m) := by
    rcases short with rfl | rfl <;> refine Eq.trans holds ?_ <;> cases exact <;> rfl
  rw [shape]
  rcases exact with _ | negative | ⟨negative, m⟩
  · cases is
  · cases negative <;> obtain rfl := Option.some.inj is <;> rfl
  · obtain rfl := Option.some.inj is
    refine rounded_magnitude (top_nonneg element) negative ?_
    rcases known with proper | ⟨y, same, fits⟩
    · exact .inl (proper _ _ rfl)
    · have same : signed negative m = y := WithTop.coe_injective (WithBot.coe_injective same)
      rw [← same, round_signed] at fits
      refine .inr (le_trans (le_of_eq ?_) fits)
      cases negative <;> simp [signed]

theorem once_result {element : Element} (short : element = .f16 ∨ element = .bf16) {sat : Bool} {e : Exact} {word : Word}
    (once : element.Once sat e word) : element.Result sat (place e) (element.value word 0) := by
  obtain ⟨exact, is, holds⟩ := once
  cases sat with
  | false =>
    obtain rfl : exact = e.value := is
    have ordered := exact_order e
    cases at_ : place e with
    | none =>
      obtain rfl : e = .nan := by
        rcases e with _ | _ | _
        · rfl
        · cases at_
        · cases at_
      rcases short with rfl | rfl <;> exact holds
    | some ideal =>
      refine short_rounded short holds (ordered.trans at_) (.inl ?_)
      rcases e with _ | _ | ⟨x, z⟩
      · intro _ _ h; cases h
      · intro _ _ h; cases h
      · intro _ _ h; cases h; exact abs_nonneg x
  | true =>
    cases at_ : place e with
    | none => trivial
    | some ideal =>
      have clamped := is ideal ((exact_order e).trans at_)
      rw [clamp_line] at clamped
      exact short_rounded short holds clamped (.inr (sat_unit ideal))

/-! ### The rows -/

theorem FloatResult.mono {code : List Instr} {r : Regs} {dst : Nat} {temps : List Nat} {before after : Fin 64 → Word → Prop}
    (result : FloatResult code r dst temps before) (weaker : ∀ lane value, before lane value → after lane value) :
    FloatResult code r dst temps after := by
  obtain ⟨r', value, run, writes, correct, keeps⟩ := result
  exact ⟨r', value, run, writes, fun lane => weaker lane _ (correct lane), keeps⟩

theorem ideal_word_expected : IdealWordExpected := by
  intro target op sat dst a b c r
  obtain ⟨add, mul, fma⟩ := F64.exact_word_expected
  have single (lane : Fin 64) (value : Word) (is : F32.decode value =
      (op.exact (F32.decode (r.vsrc lane a)) (F32.decode (r.vsrc lane b)) (F32.decode (r.vsrc lane c))).round F32.rounded) :
      Element.f32.Result false (op.ideal (F32.decode (r.vsrc lane a)) (F32.decode (r.vsrc lane b)) (F32.decode (r.vsrc lane c)))
        (F32.decode value) := by
    rw [is, ← exact_ideal op _ (word_proper _) (word_proper _)]
    exact word_rounded _
  obtain ⟨binary, fused⟩ := float_clamp_expected target dst a b c r
  cases sat with
  | false =>
    cases op with
    | fma => exact (float_fma_expected target dst a b c r).mono fun lane value is => single lane value (is.trans (fma _ _ _))
    | add => exact (float_binary_expected target .add dst a b r).mono fun lane value is => single lane value (is.trans (add _ _))
    | sub => exact (float_binary_expected target .sub dst a b r).mono fun lane value is => single lane value (is.trans (add _ _))
    | mul => exact (float_binary_expected target .mul dst a b r).mono fun lane value is => single lane value (is.trans (mul _ _))
  | true =>
    cases op with
    | fma => exact fused.mono fun lane value ⟨_, is, clamped⟩ => clamped_result (single lane _ (is.trans (fma _ _ _))) clamped.1
    | add => exact (binary .add).mono fun lane value ⟨_, is, clamped⟩ => clamped_result (single lane _ (is.trans (add _ _))) clamped.1
    | sub => exact (binary .sub).mono fun lane value ⟨_, is, clamped⟩ => clamped_result (single lane _ (is.trans (add _ _))) clamped.1
    | mul => exact (binary .mul).mono fun lane value ⟨_, is, clamped⟩ => clamped_result (single lane _ (is.trans (mul _ _))) clamped.1

theorem ideal_mixed_expected : IdealMixedExpected := by
  intro target element sat dst temp a b c r short hb hc hc'
  obtain ⟨r₁, value, run₁, writes₁, correct, keeps₁⟩ : FloatResult (mixedWord target element false dst temp a b c) r dst
      [temp, temp + 1] fun lane value => F32.decode value = F32.fmaExpected (element.value (r.vsrc lane a) 0)
        (element.value (r.vsrc lane b) 0) (F32.decode (r.vsrc lane c)) := by
    rcases short with rfl | rfl
    · exact fma_half_expected target dst temp a b c r hb hc hc'
    · exact float_fma_mix_expected target dst temp a b c r hb hc hc'
  have exact_ (lane : Fin 64) : Element.f32.Result false (ElementOp.fma.ideal (element.value (r.vsrc lane a) 0)
      (element.value (r.vsrc lane b) 0) (F32.decode (r.vsrc lane c))) (F32.decode (value lane)) := by
    rw [correct lane, F64.exact_word_expected.2.2, ← exact_ideal .fma _ (element_proper element _ 0) (element_proper element _ 0)]
    exact word_rounded _
  cases sat with
  | false => exact ⟨r₁, value, run₁, writes₁, fun lane _ => exact_ lane, keeps₁⟩
  | true =>
    obtain ⟨r₂, clamped, run₂, writes₂, clamp, keeps₂⟩ := float_saturate_expected target dst (.vgpr dst) r₁
    have same : r₁.exec = r.exec := keeps₁.sameExec (by simp)
    refine ⟨r₂, clamped, ?_, fun lane => ?_, fun lane on => ?_, (keeps₁.append keeps₂).mono (by simp) (by simp)⟩
    · have run := run₁.append run₂
      simp only [mixedWord, Bool.false_eq_true, ite_false, List.append_nil] at run
      exact run
    · rw [writes₂ lane, same]
      cases on : r.exec[lane] with
      | true => rfl
      | false =>
        have := writes₁ lane
        rw [on] at this
        exact this
    · refine clamped_result (exact_ lane) fun p is => clamp lane p ?_
      change order (F32.decode (r₁.vgpr dst)[lane]) = _
      rw [writes₁.active lane on]
      exact is

theorem ideal_double_expected : IdealDoubleExpected := by
  intro target op sat dst a b c temp p r free apart vector scalar
  obtain ⟨r', low, high, run, writesLow, writesHigh, values, keeps⟩ :=
    element_arithmetic_expected target op .f64 sat dst a b c temp p r free apart vector scalar
  refine ⟨r', low, high, run, writesLow, writesHigh rfl, fun lane on => ?_, keeps⟩
  obtain ⟨value, is, holds⟩ := values lane on
  have proper (source : VSrc × VSrc) : Proper (F64.decode (r.vsrc lane source.2 ++ r.vsrc lane source.1)) :=
    element_proper .f64 (r.vsrc lane source.1) (r.vsrc lane source.2)
  dsimp only
  rw [show F64.decode (high lane ++ low lane) = value from holds, ← exact_ideal op _ (proper a) (proper b)]
  cases sat with
  | false =>
    obtain rfl := is
    exact double_rounded _
  | true => exact clamped_result (double_rounded _) is

theorem ideal_pair_expected : IdealPairExpected := by
  intro target op sat dst a b c r
  obtain ⟨r', low, high, run, writesLow, writesHigh, values, keeps⟩ := pair_arithmetic_expected target op sat dst a b c r
  refine ⟨r', low, high, run, writesLow, writesHigh, fun lane on upper => ?_, keeps⟩
  have is := values lane on upper
  dsimp only at is ⊢
  rw [← exact_ideal op _ (word_proper _) (word_proper _)]
  cases sat with
  | false =>
    simp only [Bool.false_eq_true, ite_false] at is
    rw [is]
    exact word_rounded _
  | true => exact clamped_result (word_rounded _) is

/-- The operands that a list gives, and NaN for the missing ones. -/
theorem listed_proper (element : Element) (words : List Word) (index : Nat) :
    Proper ((words.map (element.value · 0)).getD index .nan) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases words[index]? with
  | none => intro _ _ h; cases h
  | some word => exact element_proper element word 0

theorem ideal_short_expected : IdealShortExpected := by
  intro op target element sat temp p short free dst sources r arity apart vector scalar
  obtain ⟨r', value, run, writes, correct, keeps⟩ := once_row_expected (.fused op) target element sat temp p
    (short.elim .inl fun h => .inr (.inl h)) free (fun h => by cases h) dst sources r arity apart vector scalar
  refine ⟨r', value, run, writes, fun lane on => ?_, keeps⟩
  dsimp only
  rw [← exact_ideal op _ (listed_proper element _ 0) (listed_proper element _ 1)]
  exact once_result short (correct lane on)

theorem ideal_packed_expected : IdealPackedExpected := by
  intro op target element sat dst hold temp p sources r short free arity order_ apart vector scalar
  obtain ⟨r', value, run, writes, correct, keeps⟩ := packed_once_expected (.fused op) target element sat dst hold temp p sources r
    short free (fun h => by cases h) arity order_ apart vector scalar
  refine ⟨r', value, run, writes, fun lane on high => ?_, keeps⟩
  have proper (index : Nat) :
      Proper ((sources.map fun source => element.value (halfWord (r.vsrc lane source) high) 0).getD index .nan) := by
    have := listed_proper element (sources.map fun source => halfWord (r.vsrc lane source) high) index
    rwa [List.map_map] at this
  dsimp only
  rw [← exact_ideal op _ (proper 0) (proper 1)]
  exact once_result short (correct lane on high)

end Lowering.Rows

end AMDGPU
