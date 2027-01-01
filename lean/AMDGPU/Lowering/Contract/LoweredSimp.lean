import AMDGPU.Lowering.Contract.Lower
import AMDGPU.Lowering.Contract.LoweredSimpSpec

namespace AMDGPU.Lowering.Contract

open Spec Spec.Numerics

theorem index_quantifiers_expected : IndexQuantifiersExpected := by
  intro m n P shape at'
  constructor
  · simp only [shape, at', forall_index_dim, forall_index_scalar, Fin.forall_iff]
  · simp only [shape, at', exists_index_dim, exists_index_scalar, Fin.exists_iff, exists_prop]

theorem index_integers_expected : IndexIntegersExpected := by
  refine ⟨fun m n a b c => ⟨?_, ?_, ?_, ?_⟩, fun shape ints => ⟨fun inside => ?_, ?_⟩⟩
  · simp only [InShape]
    constructor
    · rintro ⟨inA, inB, -⟩
      exact ⟨⟨a.toNat, by omega⟩, by simp [inA.1], inB⟩
    · rintro ⟨i, rfl, inB⟩
      exact ⟨⟨by omega, by omega⟩, by simpa using inB, trivial⟩
  · simp [InShape]
  · simp [InShape]
  · simp [InShape]
  · obtain ⟨i, same⟩ := inside.exists_index
    exact ⟨i, same, fun j other => Index.toInts_injective (other.trans same.symm)⟩
  · rintro ⟨i, rfl, -⟩
    exact inShape_toInts i

theorem index_ints_exact : IndexIntsExact := ⟨fun _ => rfl, fun _ _ _ _ => rfl⟩

theorem in_shape_exact : InShapeExact := by
  refine ⟨fun ints => ?_, fun size rest ints => ?_⟩
  · cases ints <;> simp [InShape]
  · cases ints with
    | nil => simp [InShape]
    | cons first inner =>
      simp only [InShape]
      constructor
      · rintro ⟨place, inside⟩
        exact ⟨⟨first.toNat, by omega⟩, inner, by simp [place.1], inside⟩
      · rintro ⟨i, _, same, inside⟩
        cases same
        exact ⟨⟨by omega, by omega⟩, by simpa using inside⟩

theorem loadInt_signed {n : ℕ} (memory : Memory) (address : ℕ) (width : Width) (code : BitVec n)
    (bits : width.bits = n) (stored : loadNat memory address width.bytes = code.toNat) :
    loadInt memory address width true = code.toInt := by
  subst bits
  have half : 2 ^ width.bits = 2 * 2 ^ (width.bits - 1) := by cases width <;> rfl
  simp only [loadInt, stored, true_and, BitVec.toInt_eq_toNat_cond]
  split_ifs <;> first | omega | (push_cast; rfl)

theorem loadInt_unsigned {n : ℕ} (memory : Memory) (address : ℕ) (width : Width) (code : BitVec n)
    (stored : loadNat memory address width.bytes = code.toNat) :
    loadInt memory address width false = code.toNat := by
  simp [loadInt, stored]

theorem load_int_expected : LoadIntExpected := by
  intro memory address low double half
  have byte : loadNat memory address 1 = (memory address).toNat := by simp [loadNat]
  exact ⟨loadInt_signed _ _ _ _ rfl byte, loadInt_unsigned _ _ _ _ byte,
    loadInt_signed _ _ _ _ rfl (loadNat_half _ _), loadInt_unsigned _ _ _ _ (loadNat_half _ _),
    loadInt_signed _ _ _ _ rfl (loadNat_word _ _), loadInt_unsigned _ _ _ _ (loadNat_word _ _),
    loadInt_signed _ _ _ _ rfl (loadNat_double _ _), loadInt_unsigned _ _ _ _ (loadNat_double _ _)⟩

theorem element_holds_expected : ElementHoldsExpected := by
  intro a b p q real close
  have finite (x : ℝ) : (real x).bind SrcValue.toReal? = some x := rfl
  have infinite : (some (.real ⊤) : Option (SrcValue ℝ)).bind SrcValue.toReal? = none := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [close, ElementHolds, finite]
  · simp [close, ElementHolds, infinite, SrcValue.Same]
  · simp [close, ElementHolds, infinite, SrcValue.Same]
  · simp [close, ElementHolds, infinite, real, SrcValue.Same, ExtReal.ofReal]
  · simp [close, ElementHolds, finite, infinite]
  · simp [close, ElementHolds, finite]
  · simp only [ElementHolds, real, same_real_iff, ExtReal.ofReal_injective.eq_iff]

theorem scaled_holds_expected : ScaledHoldsExpected := by
  intro a b s p q real choice
  have finite (x : ℝ) : (real x).bind SrcValue.toReal? = some x := rfl
  have infinite : (some (.real ⊤) : Option (SrcValue ℝ)).bind SrcValue.toReal? = none := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [ScaledHolds, finite]
  · simp [ScaledHolds, finite]
  · simp [ScaledHolds, finite]
  · simp [ScaledHolds, finite, infinite]
  · simp [ScaledHolds, infinite, real, SrcValue.Same, ExtReal.ofReal]
  · change ElementHolds (some (.allclose p q)) (real a) (real b) ↔ _
    simp [ElementHolds, finite]
  · change ScaledHolds p q (real a) (real b) (real s) ↔ _
    simp [ScaledHolds, finite]
  · exact id
  · change (real a).bind SrcValue.toReal? = some b ↔ _
    simp [finite]
  · change (real a).bind SrcValue.toReal? = some b ↔ _
    simp [finite]

/-! ### What the remaining terms mean -/

theorem load_terms_expected : LoadTermsExpected :=
  fun memory address => ⟨loadNat_littleEndian memory address, load_int memory address,
    load_bool memory address, load_pointer memory address, load_float memory address⟩

theorem tolerance_terms_expected : ToleranceTermsExpected := by
  intro 𝕜 _ _ ι _ stored exact scale format holds meets every
  have both {condition : ι → Prop} {tolerance : Option Tolerance}
      (holdsEach : holds tolerance ↔ ∀ i, condition i) : every condition tolerance :=
    ⟨holdsEach, (tolerance_exact ..).symm.trans holdsEach⟩
  exact ⟨both (toleranceHolds_none ..), both (toleranceHolds_intermediate ..),
    fun p q => both (toleranceHolds_allclose p q ..), fun p q => both (toleranceHolds_scaled p q ..),
    fun choices => both (toleranceHolds_byFormat choices ..)⟩

/-- What the tactic leaves of a stored real, as the code in the bytes. -/
theorem stored_code (L : Dispatch) (memory : Memory) (format : FloatFormat) (bytes i : ℕ) (x : ℝ) :
    (0 ≤ (loadNat L.kernarg 0 8 : ℤ) + (i : ℤ) * (bytes : ℤ) ∧
      ∃ value, floatValue format (loadNat memory
        ((loadNat L.kernarg 0 8 : ℤ) + (i : ℤ) * (bytes : ℤ)).toNat bytes) = some value ∧
          value.cast = ExtReal.ofReal x) ↔
      ∃ r : ℚ, (r : ℝ) = x ∧ registerValue (FloatCode.decode format (.ofNat _ (littleEndian memory
        (((L.kernarg.read 4 ++ L.kernarg.read 0).toNat : ℤ) + bytes * (i : ℤ)).toNat bytes))) =
          some (.ofReal r) := by
  rw [show loadNat L.kernarg 0 8 = (L.kernarg.read 4 ++ L.kernarg.read 0).toNat from
    loadNat_double _ _, mul_comm (i : ℤ), stored_real, loadNat_littleEndian]
  simp only [floatValue, numberValue_eq]
  exact and_iff_right (by positivity)

theorem tolerance_views_expected : ToleranceViewsExpected := by
  intro n p q L memory binding place code holds
  constructor
  · intro x s choices meets
    have none : (∀ _ : Fin n, False) ↔ n = 0 := by
      cases n with
      | zero => simp
      | succ n => exact iff_of_false (fun never => never 0) (Nat.succ_ne_zero n)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> amd_lowered_simp [meets, binding, vectorView, choices]
    · exact forall_congr' fun i => stored_code L memory .bf16 2 i (x i)
    · exact none
    · exact none
    · exact forall_congr' fun i => stored_code L memory .e5m2 1 i (x i)
    · exact forall_congr' fun i => exists_congr fun a =>
        and_congr_left fun _ => stored_code L memory .fp32 4 i a
  · intro x s
    constructor <;> amd_lowered_simp [binding, vectorView]
    · exact forall_congr' fun i => exists_congr fun a =>
        and_congr_left fun _ => stored_code L memory .fp32 4 i a
    · refine forall_congr' fun i => ?_
      have wide (address : ℕ) : loadInt memory address .w64 true =
          (BitVec.ofNat 64 (littleEndian memory address 8)).toInt := by
        refine loadInt_signed _ _ _ _ rfl ?_
        have bound : loadNat memory address 8 < 2 ^ 64 := by
          rw [loadNat_double]
          exact BitVec.isLt _
        rw [← loadNat_littleEndian, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
        rfl
      have same : (loadNat L.kernarg 0 8 : ℤ) + (i : ℤ) * ((8 : ℕ) : ℤ) = place 8 i := by
        rw [loadNat_double, mul_comm]
      have inside : 0 ≤ place 8 i := by simp only [place]; positivity
      simp only [same, wide, inside, true_and, exists_eq_left', code]

theorem wide_arguments_expected : WideArgumentsExpected := by
  intro n k x L memory stride place
  amd_lowered_simp []
  have wide : loadInt L.kernarg 8 .w64 true = stride.toInt :=
    loadInt_signed _ _ _ _ rfl (loadNat_double _ _)
  have base : loadNat L.kernarg 0 8 = (L.kernarg.read 4 ++ L.kernarg.read 0).toNat :=
    loadNat_double _ _
  rw [wide, base]
  refine and_congr_right fun _ => forall_congr' fun i => ?_
  rw [loadInt_word, show ((L.kernarg.read 4 ++ L.kernarg.read 0).toNat : ℤ) +
    (i : ℤ) * stride.toInt * ((4 : ℕ) : ℤ) = place i by simp only [place]; push_cast; ring]

theorem feature_views_expected : FeatureViewsExpected := by
  rintro m n p q ⟨matrix, small, length, groups, bias, result⟩ L memory pointer stride holds
  have half (k : ℤ) : k * 2 = 2 * k := mul_comm k 2
  have word (k : ℤ) : k * 4 = 4 * k := mul_comm k 4
  cases bias <;>
  · amd_lowered_simp [featureViews, featureBinding]
    simp only [stored_real, half, word, holds, pointer, stride, Nat.cast_ofNat, Nat.cast_one,
      mul_one, reduceCtorEq, false_implies, implies_true, true_and, forall_eq']

theorem notation_views_expected : NotationViewsExpected := by
  rintro n views ⟨allocated, boxed, scale⟩ L memory listed holds pointer
  obtain rfl := Option.some.inj listed
  have word (k : ℤ) : k * 4 = 4 * k := mul_comm k 4
  amd_lowered_simp [notationBinding]
  simp only [stored_real, word, holds, pointer, Nat.cast_ofNat, mul_one]

/-! ### Each rewriting -/

theorem index_terms_expected : IndexTermsExpected := by
  refine ⟨fun m n a b c => ⟨?_, ?_, ?_, ?_⟩, fun a => ?_, fun m n i j ints => ?_, fun P => ?_⟩
  all_goals amd_lowered_simp []
  all_goals simp only [and_false, exists_false, not_false_eq_true, Nat.cast_ofNat]

/-- What the tactic leaves of a stored real. -/
theorem holdsReal_iff (format : FloatFormat) (bytes : ℕ) (memory : Memory) {address place : ℤ}
    (same : address = place) (x : ℝ) :
    (0 ≤ address ∧ ∃ value, floatValue format (loadNat memory address.toNat bytes) = some value ∧
      value.cast = ExtReal.ofReal x) ↔ HoldsReal memory format bytes place x := by
  subst same
  rw [stored_real, HoldsReal]

theorem format_views_expected : FormatViewsExpected := by
  simp only [FormatViewsExpected, storedFormats, List.forall_mem_cons, List.not_mem_nil,
    false_implies, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro values L memory <;> amd_lowered_simp [] <;>
    simp only [stored_real, HoldsReal, pointerAt, Nat.cast_ofNat]

theorem entry_views_expected : EntryViewsExpected := by
  intro size width values L memory holds
  amd_lowered_simp []
  simp only [holds, pointerAt, zero_mul, one_mul, add_zero, Nat.cast_ofNat]

theorem pointer_views_expected : PointerViewsExpected := by
  intro n flags x L memory base flag
  have inTable : ¬(loadNat L.kernarg 8 8 : ℤ) + 2 * ((8 : ℕ) : ℤ) < 0 := by omega
  have inFlags : ¬(loadNat L.kernarg 0 8 : ℤ) + 5 * ((1 : ℕ) : ℤ) < 0 := by omega
  constructor
  · amd_lowered_simp [pointerBinding]
    simp only [inTable, not_false_eq_true, true_implies, true_and]
    refine and_congr (forall_congr' fun i => ?_) (forall_congr' fun i => ?_)
    · simp only [pointerAt, Nat.cast_one, mul_one]
      with_reducible exact and_iff_right (by positivity)
    · with_reducible exact holdsReal_iff _ _ _ (by simp only [base, pointerAt]; push_cast; ring_nf) _
  · intro z
    amd_lowered_simp [pointerBinding]
    simp only [inTable, inFlags, false_implies, not_false_eq_true, true_implies, true_and]
    have chosen : ((loadNat memory ((loadNat L.kernarg 0 8 : ℤ) + 5 * ((1 : ℕ) : ℤ)).toNat 1 : ℕ) : ℤ) = 0 ↔
        flag = 0 := by
      simp only [flag, pointerAt, Nat.cast_one, mul_one]
      exact Int.natCast_eq_zero
    have table : (loadNat L.kernarg 8 8 : ℤ) + 2 * ((8 : ℕ) : ℤ) = pointerAt L 8 + 16 := by
      simp only [pointerAt]; norm_num
    rw [table]
    with_reducible
      refine and_congr (imp_congr chosen ?_) (imp_congr (not_congr chosen) ?_)
    · with_reducible exact holdsReal_iff _ _ _ (by simp only [base]; norm_num) _
    · with_reducible exact holdsReal_iff _ _ _ (by simp only [base]; norm_num) _

theorem expr_views_expected : ExprViewsExpected := by
  intro n views input L memory listed stride shift entry
  obtain rfl := Option.some.inj listed
  amd_lowered_simp []
  have table : (loadNat L.kernarg 16 8 : ℤ) + loadInt L.kernarg 12 .w32 true * ((4 : ℕ) : ℤ) =
      pointerAt L 16 + 4 * shift := by
    simp only [pointerAt, shift]; push_cast; ring
  simp only [table]
  refine forall_congr' fun i => ?_
  by_cases nonneg : 0 ≤ shift
  · have inside : ¬pointerAt L 16 + 4 * shift < 0 := by simp only [pointerAt]; omega
    simp only [inside, not_false_eq_true, true_implies, true_and]
    with_reducible refine and_congr_right fun _ => holdsReal_iff _ _ _ ?_ _
    simp only [pointerAt, stride, shift, entry]
    push_cast
    ring
  · exact iff_of_false (fun holds => nonneg (holds.2 holds.1).1) (fun holds => nonneg holds.1)

set_option maxHeartbeats 1000000 in
theorem condition_views_expected : ConditionViewsExpected := by
  intro 𝕜 _ _ r s z L memory a b holds word chosen third
  have wordOne : (0 ≤ (loadNat L.kernarg 0 8 : ℤ) + 1 * ((4 : ℕ) : ℤ) ∧
      loadInt memory ((loadNat L.kernarg 0 8 : ℤ) + 1 * ((4 : ℕ) : ℤ)).toNat .w32 true = z) ↔
        word 1 := by
    rw [show ((loadNat L.kernarg 0 8 : ℤ) + 1 * ((4 : ℕ) : ℤ)).toNat = loadNat L.kernarg 0 8 + 4 * 1 by
      omega]
    exact and_iff_right (by omega)
  have wordTwo : (0 ≤ (loadNat L.kernarg 0 8 : ℤ) + 2 * ((4 : ℕ) : ℤ) ∧
      loadInt memory ((loadNat L.kernarg 0 8 : ℤ) + 2 * ((4 : ℕ) : ℤ)).toNat .w32 true = z) ↔
        word 2 := by
    rw [show ((loadNat L.kernarg 0 8 : ℤ) + 2 * ((4 : ℕ) : ℤ)).toNat = loadNat L.kernarg 0 8 + 4 * 2 by
      omega]
    exact and_iff_right (by omega)
  have thirdPlace (array : ℕ) :
      ((loadNat L.kernarg array 8 : ℤ) + 3 * ((4 : ℕ) : ℤ)).toNat = loadNat L.kernarg array 8 + 12 := by
    omega
  have inside (array : ℕ) : ¬(loadNat L.kernarg array 8 : ℤ) + 3 * ((4 : ℕ) : ℤ) < 0 := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    amd_lowered_simp [holds, conditionBinding, chosenView, nestedCondition]
  all_goals simp only [wordOne, wordTwo, thirdPlace, inside, chosen, third, a, b, pointerAt,
    Int.cast_ofNat, not_false_eq_true, true_implies, false_implies, true_and]
  -- what is left are the cases of a condition that is itself conditional
  all_goals by_cases none : loadInt L.kernarg 16 .w32 true = 0
  all_goals simp [none, and_comm]

theorem cast_views_expected : CastViewsExpected := by
  refine ⟨?_, ?_⟩ <;> simp only [List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true]
  · refine ⟨?_, ?_, ?_⟩ <;> intro x L memory <;> amd_lowered_simp [] <;>
      with_reducible exact holdsReal_iff _ _ _ (by simp only [pointerAt]) _
  · have place (base bytes : ℕ) : ((base : ℤ) + 2 * (bytes : ℤ)).toNat = base + 2 * bytes := by omega
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro k L memory <;> amd_lowered_simp [] <;> rw [place]
    all_goals with_reducible refine and_iff_right ?_
    all_goals positivity

theorem compiled_real_expected : CompiledRealExpected := by
  intro r x L memory
  amd_lowered_simp []
  rw [ExtReal.ofReal_injective.eq_iff]

theorem written_views_expected : WrittenViewsExpected := by
  intro L memory
  refine ⟨fun {𝕜} _ _ n k x => ?_, fun x => ?_, fun bias => ?_⟩
  · amd_lowered_simp []
    refine forall_congr' fun i => ?_
    rw [show (loadNat L.kernarg 0 8 : ℤ) + (i : ℤ) * (k : ℤ) * ((4 : ℕ) : ℤ) =
      ((loadNat L.kernarg 0 8 + 4 * (i * k) : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
    with_reducible refine and_iff_right ?_
    positivity
  · amd_lowered_simp []
    with_reducible exact holdsReal_iff _ _ _ (by simp only [pointerAt]; norm_num) _
  · cases bias with
    | none =>
      amd_lowered_simp []
      simp only [reduceCtorEq, false_implies, implies_true]
    | some y =>
      amd_lowered_simp []
      simp only [forall_eq']
      with_reducible refine and_congr (imp_congr Iff.rfl ?_) (imp_congr Iff.rfl ?_)
      all_goals with_reducible exact holdsReal_iff _ _ _ (by simp only [pointerAt]; norm_num) _

theorem conditional_argument_expected : ConditionalArgumentExpected := by
  intro x p q L memory
  amd_lowered_simp []
  simp only [or_and_right, exists_or, and_assoc, exists_and_left, exists_eq_left', Int.cast_ofNat]
  tauto

theorem pointwise_views_expected : PointwiseViewsExpected := by
  intro n c d
  simp only [pointwiseOperations, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true]
  repeat' refine And.intro ?_ ?_
  all_goals intro x L memory
  all_goals amd_lowered_simp []
  all_goals refine forall_congr' fun i => ?_
  all_goals rw [holdsReal_iff _ _ _ (show _ = pointerAt L 0 + 4 * (i : ℤ) by
    simp only [pointerAt]; push_cast; ring)]

end AMDGPU.Lowering.Contract
