import AMDGPU.Symbolic.Contracts.ValueEvalSpec

namespace AMDGPU.Symbolic.Contracts

theorem exact_arithmetic_expected : ExactArithmeticExpected := fun _ _ _ _ _ _ _ =>
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem exact_maximum_expected : ExactMaximumExpected := by
  intro target a b x y quiet quiet'
  have value : (Exact.finite x).max (.finite y) = .finite (max x y) := by
    unfold Exact.max
    by_cases less : x < y
    · rw [max_eq_right less.le]; exact if_pos less
    · rw [max_eq_left (not_lt.mp less)]; exact if_neg less
  have value' : (Exact.finite x).min (.finite y) = .finite (min x y) := by
    unfold Exact.min
    by_cases less : x < y
    · rw [min_eq_left less.le]; exact if_pos less
    · rw [min_eq_right (not_lt.mp less)]; exact if_neg less
  simp only [LaneOp.exact, number, exactMax, exactMin, quiet, quiet', Bool.or_self, Bool.false_eq_true,
    if_false, value, value', and_self]

theorem log_eq {base x : ℝ} (positive : 0 < x) : Exact.log base (.finite x) =
    .finite (Real.logb base x) := by
  simp only [Exact.log, if_neg positive.ne', if_neg positive.not_gt]

theorem natural (x : ℝ) : Real.logb (Real.exp 1) x = Real.log x := by
  rw [Real.logb, Real.log_exp, div_one]

theorem exact_functions_expected : ExactFunctionsExpected := by
  intro target a b x y
  refine ⟨?_, fun positive => ⟨?_, ?_, ?_⟩, fun nonzero => ?_⟩
  · simp [LaneOp.exact, number, Exact.math, Exact.power]
  · simp [LaneOp.exact, number, Exact.math, log_eq positive, natural]
  · simp [LaneOp.exact, number, Exact.math, log_eq positive, natural, Exact.add]
  · simp [LaneOp.exact, number, Exact.math, log_eq positive]
  · simp [LaneOp.exact, number, Exact.math, Exact.div, nonzero]

theorem exact_instructions_expected : ExactInstructionsExpected := by
  intro target a x
  refine ⟨rfl, fun positive => ?_, fun nonzero => ?_, fun nonneg => ?_, fun positive => ?_⟩
  · simp [LaneOp.exact, number, Exact.approx, log_eq positive]
  · simp [LaneOp.exact, number, Exact.approx, Exact.div, nonzero]
  · simp [LaneOp.exact, number, Exact.approx, Exact.sqrt, nonneg.not_gt]
  · simp [LaneOp.exact, number, Exact.approx, Exact.sqrt, positive.not_gt, Exact.div,
      (Real.sqrt_pos.mpr positive).ne']

theorem packing_expected : PackingExpected := by
  intro env target a b sixteen mask lane shift upper bits packed
  refine ⟨rfl, rfl, ?_, ?_⟩
  · simp only [Op.exact, shift, if_true]; rfl
  · simp only [Op.exact, upper, if_true]; rfl

theorem exact_dot_expected : ExactDotExpected := by
  intro pairs
  induction pairs with
  | nil => intro addend; simp [Exact.dot]
  | cons pair rest ih =>
    intro addend
    have step := ih (pair.1 * pair.2 + addend)
    simp only [Exact.dot, List.map_cons, List.foldl_cons, List.sum_cons] at step ⊢
    refine step.trans ?_
    congr 1
    ring

end AMDGPU.Symbolic.Contracts
