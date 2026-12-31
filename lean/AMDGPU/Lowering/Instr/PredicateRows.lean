import AMDGPU.Lowering.Instr.ShiftRows

/-! Proofs for the PTX `setp`, `and.pred`, `or.pred`, `xor.pred`, `not.pred`, `mov.pred` and `selp`. -/

namespace AMDGPU.Lowering.Rows

/-- An instruction with one result predicate and no register. -/
theorem implements_bit {code : Code} {inputs : List RegWidth} {predicates : Nat}
    {result : List Nat → List Bool → Option (List Nat × List Bool)} (closed : code.Closed predicates)
    (size : code.words = []) (small : code.Allocatable)
    (correct : ∀ (sources : List Word) (bits : List Bool), sources.length = regCount inputs →
      bits.length = predicates →
      ∃ value, result (values inputs sources) bits = bit value ∧ (code.eval sources bits).2 = [value]) :
    Implements code inputs predicates [] result := by
  refine implements closed (by rw [size]; rfl) small ?_
  intro sources bits count flags expected found
  obtain ⟨value, same, evaluated⟩ := correct sources bits count flags
  rw [same] at found
  cases found
  exact ⟨rfl, evaluated⟩

theorem equal_wide (signed : Bool) (aLow aHigh bLow bHigh : Word) :
    ((VCmp.u32 .eq).eval aLow bLow && (VCmp.u32 .eq).eval aHigh bHigh) =
      decide (readingWide signed aLow aHigh = readingWide signed bLow bHigh) := by
  have := aLow.isLt
  have := bLow.isLt
  have high : (VCmp.u32 .eq).eval aHigh bHigh = decide (reading signed aHigh = reading signed bHigh) := by
    have equal := compare_reading signed .eq aHigh bHigh
    cases signed <;> exact equal
  rw [equal_limit, high]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, readingWide]
  refine Iff.trans ?_ decide_eq_true_iff.symm
  omega

theorem true_mask : (VCmp.u32 .eq).eval 0 0 = true := rfl

theorem set_predicate_expected : SetPredicateExpected := by
  rintro compare ⟨signed, width⟩
  cases width with
  | w16 =>
    refine implements_bit (by cases signed <;> cases compare <;> decide) rfl (by cases signed <;> cases compare <;> decide)
      fun sources bits count flags => ?_
    match sources, count with
    | [a, b], _ =>
      refine ⟨_, rfl, ?_⟩
      have value : ((setpCode compare ⟨signed, .w16⟩).eval [a, b] bits).2 =
          [(compareFor signed compare).eval (extended signed a) (extended signed b)] := by
        simp only [setpCode]
        evaluate
      rw [value, compare_reading, extended_reading, extended_reading]
      rfl
  | w32 =>
    refine implements_bit (by cases signed <;> cases compare <;> decide) rfl (by cases signed <;> cases compare <;> decide)
      fun sources bits count flags => ?_
    match sources, count with
    | [a, b], _ =>
      refine ⟨_, rfl, ?_⟩
      have value : ((setpCode compare ⟨signed, .w32⟩).eval [a, b] bits).2 =
          [(compareFor signed compare).eval a b] := by
        simp only [setpCode]
        evaluate
      rw [value, compare_reading, ← reading_word signed a, ← reading_word signed b]
      rfl
  | w64 =>
    refine implements_bit (by cases signed <;> cases compare <;> decide)
      (by cases compare <;> rfl) (by cases signed <;> cases compare <;> decide)
      fun sources bits count flags => ?_
    match sources, count with
    | [aLow, aHigh, bLow, bHigh], _ =>
      refine ⟨_, rfl, ?_⟩
      have less := less_reading signed aLow aHigh bLow bHigh
      have greater := less_reading signed bLow bHigh aLow aHigh
      have equal := equal_wide signed aLow aHigh bLow bHigh
      have value : ((setpCode compare ⟨signed, .w64⟩).eval [aLow, aHigh, bLow, bHigh] bits).2 =
          [match compare with
            | .lt => lessMask signed aLow aHigh bLow bHigh
            | .gt => lessMask signed bLow bHigh aLow aHigh
            | .eq => (VCmp.u32 .eq).eval aLow bLow && (VCmp.u32 .eq).eval aHigh bHigh
            | .le => true ^^ lessMask signed bLow bHigh aLow aHigh
            | .ge => true ^^ lessMask signed aLow aHigh bLow bHigh
            | .ne => true ^^ ((VCmp.u32 .eq).eval aLow bLow && (VCmp.u32 .eq).eval aHigh bHigh)] := by
        cases compare <;> simp only [setpCode] <;> evaluate <;> rfl
      rw [value, less, greater, equal, ← read_wide signed aLow, ← read_wide signed bLow]
      change _ = [compareValue compare (IntType.read ⟨signed, .w64⟩ (aLow.toNat + 2 ^ 32 * aHigh.toNat))
        (IntType.read ⟨signed, .w64⟩ (bLow.toNat + 2 ^ 32 * bHigh.toNat))]
      generalize IntType.read ⟨signed, .w64⟩ (aLow.toNat + 2 ^ 32 * aHigh.toNat) = x
      generalize IntType.read ⟨signed, .w64⟩ (bLow.toNat + 2 ^ 32 * bHigh.toNat) = y
      cases compare <;> simp only [compareValue, Bool.true_xor, ← decide_not, not_lt, ne_eq]

theorem predicate_expected : PredicateExpected := by
  intro op
  cases op with
  | not | mov =>
    refine implements_bit (by decide) rfl (by decide) fun sources bits _ flags => ?_
    match bits, flags with
    | [a], _ => exact ⟨_, rfl, by cases a <;> rfl⟩
  | _ =>
    refine implements_bit (by decide) rfl (by decide) fun sources bits _ flags => ?_
    match bits, flags with
    | [a, b], _ => exact ⟨_, rfl, by cases a <;> cases b <;> rfl⟩

theorem predicate_constant_expected : PredicateConstantExpected := by
  intro value
  exact implements_bit (by cases value <;> decide) rfl (by cases value <;> decide)
    fun _ _ _ _ => ⟨value, rfl, by cases value <;> rfl⟩

theorem select_expected : SelectExpected := by
  intro width
  refine implements (by cases width <;> decide) (by cases width <;> rfl) (by cases width <;> decide) ?_
  intro sources bits count flags expected found
  match bits, flags with
  | [flag], _ =>
    cases width with
    | w64 =>
      match sources, count with
      | [aLow, aHigh, bLow, bHigh], _ =>
        cases found
        cases flag <;> exact ⟨rfl, rfl⟩
    | _ =>
      match sources, count with
      | [a, b], _ =>
        cases found
        cases flag <;> exact ⟨rfl, rfl⟩

end AMDGPU.Lowering.Rows
