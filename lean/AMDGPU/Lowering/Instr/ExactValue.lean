import AMDGPU.Lowering.Instr.ExactValueSpec

namespace AMDGPU.Lowering.Rows

open Spec.Numerics (FloatFormat)

theorem exact_value_expected : ExactValueExpected := by
  intro format exact value rounded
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
  | some none => subst rounded; exact iff_of_true rfl trivial
  | none => subst rounded; exact iff_of_true rfl trivial

theorem exact_value_example : ExactValueExample := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩ <;> decide +kernel
  · rintro ⟨same, _⟩; revert same; decide +kernel
  · change if _ then _ else _
    rw [if_pos (by decide +kernel)]
    decide +kernel
  · exact WithBot.coe_lt_coe.mpr (WithTop.coe_lt_coe.mpr (by norm_num))
  · decide +kernel
  all_goals
    change if _ then _ else _
    rw [if_pos (by decide +kernel)]
    decide +kernel

end AMDGPU.Lowering.Rows
