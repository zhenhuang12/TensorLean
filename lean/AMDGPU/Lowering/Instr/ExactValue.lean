import AMDGPU.Lowering.Instr.ExactValueSpec

namespace AMDGPU.Lowering.Rows

open Spec.Numerics (FloatFormat)

/-- A rounded number is the exact one just where the format has a code for it. An infinity is the result of a format that has one. -/
theorem rounded_exact {format : FloatFormat} {exact : Line} {value : Value} (rounded : exact.RoundedTo format value)
    (reach : format.nonFinite = .ieee ∨ ∃ x, exact = Line.number x) : F32.order value = some exact ↔ exact.HasCode format := by
  match exact with
  | some (some x) =>
    have cast (y : ℚ) : Line.number y = (some (some y) : Option (Option ℚ)) := rfl
    simp only [Line.RoundedTo] at rounded
    simp only [Line.HasCode]
    split at rounded
    · rename_i small
      rw [rounded]
      constructor
      · intro same
        have same : format.round x = x := by injection same with same; injection same with same; injection same
        exact ⟨same, by rw [← same]; exact small⟩
      · rintro ⟨same, _⟩; rw [same]; rfl
    · rename_i large
      refine iff_of_false ?_ fun ⟨same, small⟩ => large (by rw [same]; exact small)
      rw [rounded]
      intro same
      cases negative : decide (x < 0) <;> simp only [negative] at same <;> cases same
  | some none =>
    subst rounded
    exact iff_of_true rfl (reach.resolve_right fun ⟨_, same⟩ => by cases same)
  | none =>
    subst rounded
    exact iff_of_true rfl (reach.resolve_right fun ⟨_, same⟩ => by cases same)

/-- A clamped number is finite. -/
theorem clamp_number (format : FloatFormat) (a : Line) : ∃ x, Line.clampTo format a = Line.number x := by
  unfold Line.clampTo Line.number
  rcases a with _ | _ | x
  · exact ⟨-format.maxFinite, sup_eq_left.mpr (le_trans inf_le_right bot_le)⟩
  · refine ⟨-format.maxFinite ⊔ format.maxFinite, ?_⟩
    change _ ⊔ (_ ⊓ (⊤ : Line)) = _
    rw [inf_top_eq]
    rfl
  · exact ⟨-format.maxFinite ⊔ (format.maxFinite ⊓ x), rfl⟩

theorem step_reach {row : ExactRow} {step : ExactStep} (has : row.Has step) {a b c exact : Line} (is : step.exact a b c = some exact) :
    step.result.nonFinite = .ieee ∨ ∃ x, exact = Line.number x := by
  have registers : ∀ format ∈ registerFormats, format.nonFinite = .ieee := by decide
  cases row with
  | ffma => exact .inl (registers _ has.2.1)
  | ffmaMix => left; rw [has.2.2.2]; rfl
  | fbin => exact .inl (registers _ has.2.1)
  | fmax3 => exact .inl (registers _ has.2.2.1)
  | cvt => exact .inl (registers _ has.2)
  | cvtPack => exact .inl (registers _ (by have := has.2.2.2; simp only [registerFormats, List.mem_cons, List.not_mem_nil, or_false] at this ⊢; tauto))
  | cvtFromF8x2 => left; rw [has.2.2.2]; rfl
  | cvtToF8x2 =>
    right
    obtain ⟨op, sat, -, -⟩ := has
    simp only [ExactStep.exact, op, sat, Bool.false_eq_true, ite_false, Option.map_some, Option.some.injEq] at is
    rw [← is]
    exact clamp_number _ _

theorem exact_value_expected : ExactValueExpected := by
  intro row step has a b c exact value first second third is rounded
  rw [rounded_exact rounded (step_reach has is)]
  constructor
  · exact fun code => ⟨first, second, third, exact, is, code⟩
  · rintro ⟨-, -, -, other, same, code⟩
    rw [is] at same
    rwa [Option.some.inj same]

theorem exact_value_example : ExactValueExample := by
  have round_ (x : ℚ) (word : Word) (small : |FloatFormat.fp32.round x| ≤ FloatFormat.fp32.maxFinite)
      (is : F32.order (F32.decode word) = some (Line.number (FloatFormat.fp32.round x))) : (Line.number x).RoundedTo .fp32 (F32.decode word) := by
    change if _ then _ else _
    rw [ite_eq_left small]
    exact is
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · refine ⟨?_, ?_⟩ <;> decide +kernel
  · rintro ⟨same, _⟩; revert same; decide +kernel
  · exact round_ _ _ (by decide +kernel) (by decide +kernel)
  · exact WithBot.coe_lt_coe.mpr (WithTop.coe_lt_coe.mpr (by norm_num))
  · decide +kernel
  · decide +kernel
  · refine ⟨?_, ?_⟩ <;> decide +kernel
  · exact round_ _ _ (by decide +kernel) (by decide +kernel)
  · exact round_ _ _ (by decide +kernel) (by decide +kernel)
  · decide +kernel
  · exact fun same => by cases same

end AMDGPU.Lowering.Rows
