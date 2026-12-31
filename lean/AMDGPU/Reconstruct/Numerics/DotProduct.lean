import AMDGPU.Reconstruct.Numerics.DotProductSpec
import AMDGPU.Reconstruct.Numerics.StandardModel

namespace AMDGPU.Reconstruct.Numerics

theorem unit32_pos : 0 < unit32 := by unfold unit32; positivity

theorem eta32_pos : 0 < eta32 := by unfold eta32; positivity

/-- An error within the model splits into a relative and an absolute part. -/
theorem split_error {rounded exact u eta : ℚ} (hu : 0 ≤ u) (heta : 0 ≤ eta)
    (h : |rounded - exact| ≤ u * |exact| + eta) :
    ∃ delta, |delta| ≤ u ∧ |rounded - exact * (1 + delta)| ≤ eta := by
  rcases le_or_gt |rounded - exact| (u * |exact|) with small | large
  · rcases eq_or_ne exact 0 with rfl | ne
    · refine ⟨0, by simpa, ?_⟩
      simp only [abs_zero, mul_zero, sub_zero] at small
      simpa using small.trans heta
    · refine ⟨(rounded - exact) / exact, ?_, ?_⟩
      · rw [abs_div, div_le_iff₀ (abs_pos.mpr ne)]
        exact small
      · rw [mul_add, mul_div_cancel₀ _ ne]
        simpa using heta
  · obtain ⟨lower, upper⟩ := abs_le.mp h
    rcases abs_cases exact with ⟨eq, _⟩ | ⟨eq, _⟩ <;>
      rcases abs_cases (rounded - exact) with ⟨eq', _⟩ | ⟨eq', _⟩ <;>
      rw [eq] at large lower upper <;> rw [eq'] at large
    · exact ⟨u, (abs_of_nonneg hu).le, by rw [abs_le]; constructor <;> linarith⟩
    · exact ⟨-u, by rw [abs_neg, abs_of_nonneg hu], by rw [abs_le]; constructor <;> linarith⟩
    · exact ⟨-u, by rw [abs_neg, abs_of_nonneg hu], by rw [abs_le]; constructor <;> linarith⟩
    · exact ⟨u, (abs_of_nonneg hu).le, by rw [abs_le]; constructor <;> linarith⟩

/-- The sum with a factor on each product. -/
def scaledSum (pairs : List (Word × Word)) (factors : List ℚ) : ℚ :=
  (List.zipWith (fun pair factor => product pair * factor) pairs factors).sum

def magnitudeOf (pairs : List (Word × Word)) : ℚ := (pairs.map fun pair => |product pair|).sum

theorem magnitudeOf_nonneg (pairs : List (Word × Word)) : 0 ≤ magnitudeOf pairs := by
  apply List.sum_nonneg
  simp only [List.mem_map]
  rintro _ ⟨pair, _, rfl⟩
  exact abs_nonneg _

theorem scaledSum_error {pairs : List (Word × Word)} {factors : List ℚ} {g : ℚ}
    (same : factors.length = pairs.length) (near : ∀ factor ∈ factors, |factor - 1| ≤ g) :
    |scaledSum pairs factors - (pairs.map product).sum| ≤ g * magnitudeOf pairs := by
  induction pairs generalizing factors with
  | nil => simp [scaledSum, magnitudeOf]
  | cons pair pairs ih =>
    obtain _ | ⟨factor, factors⟩ := factors
    · simp at same
    have rest := ih (by simpa using same) fun f hf => near f (List.mem_cons_of_mem _ hf)
    have first := near factor List.mem_cons_self
    simp only [scaledSum, magnitudeOf, List.zipWith_cons_cons, List.sum_cons, List.map_cons]
      at rest ⊢
    have step : |product pair * factor - product pair| ≤ g * |product pair| := by
      rw [show product pair * factor - product pair = (factor - 1) * product pair by ring, abs_mul]
      gcongr
    calc _ = |(product pair * factor - product pair) +
          ((List.zipWith (fun pair factor => product pair * factor) pairs factors).sum -
            (pairs.map product).sum)| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add step rest)
      _ = _ := by ring

theorem scaledSum_mul (pairs : List (Word × Word)) (factors : List ℚ) (scale : ℚ) :
    scaledSum pairs factors * scale = scaledSum pairs (factors.map (· * scale)) := by
  induction pairs generalizing factors with
  | nil => simp [scaledSum]
  | cons pair pairs ih =>
    obtain _ | ⟨factor, factors⟩ := factors
    · simp [scaledSum]
    have := ih factors
    simp only [scaledSum, List.zipWith_cons_cons, List.sum_cons, List.map_cons] at this ⊢
    rw [← this]
    ring

theorem scaledSum_append {left right : List (Word × Word)} {f g : List ℚ}
    (same : f.length = left.length) :
    scaledSum (left ++ right) (f ++ g) = scaledSum left f + scaledSum right g := by
  simp [scaledSum, List.zipWith_append same.symm]

/-- One more rounding on factors within `g - 1` of 1. -/
theorem factor_step {g factor delta : ℚ} (near : |factor - 1| ≤ g - 1) (hdelta : |delta| ≤ unit32) :
    |factor * (1 + delta) - 1| ≤ g * (1 + unit32) - 1 := by
  rw [show factor * (1 + delta) - 1 = (factor - 1) + (factor - 1) * delta + delta by ring]
  calc _ ≤ |factor - 1| + |factor - 1| * |delta| + |delta| := by
        refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) le_rfl)
        rw [abs_mul]
    _ ≤ (g - 1) + (g - 1) * unit32 + unit32 := by
        have : 0 ≤ g - 1 := (abs_nonneg _).trans near
        gcongr
    _ = _ := by ring

/-- A value known as a perturbed sum. -/
structure Perturbed (pairs : List (Word × Word)) (g : ℚ) (result : ℚ) : Prop where
  intro ::
  witness : ∃ factors : List ℚ, factors.length = pairs.length ∧
    (∀ factor ∈ factors, |factor - 1| ≤ g - 1) ∧
    |result - scaledSum pairs factors| ≤ g * pairs.length * eta32

theorem Perturbed.error {pairs : List (Word × Word)} {g result : ℚ}
    (h : Perturbed pairs g result) :
    |result - (pairs.map product).sum| ≤ (g - 1) * magnitudeOf pairs + g * pairs.length * eta32 := by
  obtain ⟨factors, same, near, close⟩ := h.witness
  have := scaledSum_error same near
  have := abs_sub_le result (scaledSum pairs factors) (pairs.map product).sum
  linarith

theorem Perturbed.size {pairs : List (Word × Word)} {g result : ℚ}
    (h : Perturbed pairs g result) :
    |result| ≤ g * magnitudeOf pairs + g * pairs.length * eta32 := by
  have error := h.error
  have total : |(pairs.map product).sum| ≤ magnitudeOf pairs := by
    clear h error
    induction pairs with
    | nil => simp [magnitudeOf]
    | cons pair pairs ih =>
      simp only [magnitudeOf, List.map_cons, List.sum_cons] at ih ⊢
      exact (abs_add_le _ _).trans (add_le_add le_rfl ih)
  have := abs_sub_abs_le_abs_sub result (pairs.map product).sum
  linarith

/-- Rounding a perturbed sum whose absolute error leaves room for this rounding's `eta`. -/
theorem Perturbed.round {pairs : List (Word × Word)} {g exact result eta : ℚ}
    (heta : 0 ≤ eta) (rounded : |result - exact| ≤ unit32 * |exact| + eta)
    (h : ∃ factors : List ℚ, factors.length = pairs.length ∧
      (∀ factor ∈ factors, |factor - 1| ≤ g - 1) ∧
      |exact - scaledSum pairs factors| ≤ g * pairs.length * eta32 - eta) :
    Perturbed pairs (g * (1 + unit32)) result := by
  obtain ⟨factors, same, near, close⟩ := h
  obtain ⟨delta, small, absolute⟩ := split_error unit32_pos.le heta rounded
  refine ⟨factors.map (· * (1 + delta)), by simpa using same, ?_, ?_⟩
  · simp only [List.mem_map]
    rintro _ ⟨factor, member, rfl⟩
    exact factor_step (near factor member) small
  · rw [← scaledSum_mul]
    have grow : |1 + delta| ≤ 1 + unit32 := by
      have := abs_add_le 1 delta
      rw [abs_one] at this
      linarith
    have room : 0 ≤ g * pairs.length * eta32 - eta := (abs_nonneg _).trans close
    calc _ = |(result - exact * (1 + delta)) +
          (exact - scaledSum pairs factors) * (1 + delta)| := by congr 1; ring
      _ ≤ eta + (g * pairs.length * eta32 - eta) * (1 + unit32) := by
          refine (abs_add_le _ _).trans (add_le_add absolute ?_)
          rw [abs_mul]
          gcongr
      _ ≤ _ := by nlinarith [mul_nonneg heta unit32_pos.le]

theorem Perturbed.mono {pairs : List (Word × Word)} {g g' result : ℚ} (h : Perturbed pairs g result)
    (le : g ≤ g') : Perturbed pairs g' result := by
  obtain ⟨factors, same, near, close⟩ := h.witness
  refine ⟨factors, same, fun f hf => (near f hf).trans (by linarith), close.trans ?_⟩
  have := eta32_pos
  gcongr

theorem number?_numberOf {bits : Word} (h : (F32.number? bits).isSome) :
    F32.number? bits = some (numberOf bits) := by
  obtain ⟨x, eq⟩ := Option.isSome_iff_exists.mp h
  simp [numberOf, eq]

theorem noOverflow_mono {x y : ℚ} (h : F32.NoOverflow y) (le : |x| ≤ y) : F32.NoOverflow x :=
  lt_of_le_of_lt (le.trans (le_abs_self y)) h

namespace DotTree

theorem one_le_growth (tree : DotTree) : 1 ≤ tree.growth :=
  one_le_pow₀ (by linarith [unit32_pos])

theorem size_mono {g g' : ℚ} (le : g ≤ g') {small large : List (Word × Word)}
    (magnitudes : magnitudeOf small ≤ magnitudeOf large) (lengths : small.length ≤ large.length)
    (nonneg : 0 ≤ g) :
    g * magnitudeOf small + g * small.length * eta32 ≤
      g' * magnitudeOf large + g' * large.length * eta32 := by
  have := eta32_pos
  have := magnitudeOf_nonneg small
  have lengths' : (small.length : ℚ) ≤ large.length := by exact_mod_cast lengths
  have nonneg' := nonneg.trans le
  gcongr

theorem perturbed (target : Target) (tree : DotTree) (finite : tree.FiniteOperands) (range : tree.InRange) :
    ∃ result, F32.number? (tree.value target) = some result ∧
      Perturbed tree.pairs tree.growth result := by
  have uPos := unit32_pos
  have etaPos := eta32_pos
  have zeroNumber : F32.number? 0 = some 0 := by decide +kernel
  induction tree with
  | mul a b =>
    obtain ⟨ha, hb⟩ := finite (a, b) (by simp [pairs])
    have ha := number?_numberOf ha
    have hb := number?_numberOf hb
    have small : |numberOf a * numberOf b| ≤
        (mul a b).growth * (mul a b).magnitude + (mul a b).underflow := by
      have : 0 ≤ |numberOf a * numberOf b| := abs_nonneg _
      simp only [growth, magnitude, underflow, depth, pairs, product, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, List.length_singleton]
      push_cast
      nlinarith [mul_nonneg uPos.le this, mul_pos uPos etaPos]
    obtain ⟨result, value, error⟩ :=
      (operation_error_expected target a b 0 _ _ 0 ha hb zeroNumber).2.1 (noOverflow_mono range small)
    refine ⟨result, value, ?_⟩
    have := Perturbed.round (pairs := [(a, b)]) (g := 1) etaPos.le error
      ⟨[1], by simp, by simp, by simp [scaledSum, product]⟩
    simpa [growth, depth, pairs] using this
  | fma a b addend ih =>
    have finiteAddend : addend.FiniteOperands := fun pair member =>
      finite pair (List.mem_cons_of_mem _ member)
    obtain ⟨ha, hb⟩ := finite (a, b) List.mem_cons_self
    have ha := number?_numberOf ha
    have hb := number?_numberOf hb
    have hg := addend.one_le_growth
    have growthEq : (fma a b addend).growth = addend.growth * (1 + unit32) := pow_succ _ _
    have magnitudeEq : (fma a b addend).magnitude =
        |numberOf a * numberOf b| + magnitudeOf addend.pairs := rfl
    have sizeNonneg : 0 ≤ addend.growth * magnitudeOf addend.pairs +
        addend.growth * addend.pairs.length * eta32 := by
      have := magnitudeOf_nonneg addend.pairs
      positivity
    have productNonneg := abs_nonneg (numberOf a * numberOf b)
    have total : |numberOf a * numberOf b| + (addend.growth * magnitudeOf addend.pairs +
        addend.growth * addend.pairs.length * eta32) ≤
        (fma a b addend).growth * (fma a b addend).magnitude + (fma a b addend).underflow := by
      rw [underflow, growthEq, magnitudeEq]
      simp only [pairs, List.length_cons]
      push_cast
      have first : 1 ≤ addend.growth * (1 + unit32) := by nlinarith
      nlinarith [mul_nonneg uPos.le sizeNonneg,
        mul_le_mul_of_nonneg_right first productNonneg,
        mul_le_mul_of_nonneg_right first etaPos.le]
    obtain ⟨inner, innerValue, innerPerturbed⟩ := ih finiteAddend (noOverflow_mono range (by
      change |addend.growth * magnitudeOf addend.pairs +
        addend.growth * addend.pairs.length * eta32| ≤ _
      rw [abs_of_nonneg sizeNonneg]
      linarith))
    have small : |numberOf a * numberOf b + inner| ≤
        (fma a b addend).growth * (fma a b addend).magnitude + (fma a b addend).underflow :=
      (abs_add_le _ _).trans ((add_le_add le_rfl innerPerturbed.size).trans total)
    obtain ⟨result, value, error⟩ :=
      (operation_error_expected target a b (addend.value target) _ _ inner ha hb innerValue).2.2
        (noOverflow_mono range small)
    refine ⟨result, value, ?_⟩
    rw [growthEq]
    obtain ⟨factors, same, near, close⟩ := innerPerturbed.witness
    refine Perturbed.round etaPos.le error ⟨1 :: factors, by simp [pairs, same], ?_, ?_⟩
    · intro factor member
      rcases List.mem_cons.mp member with rfl | member
      · simpa using hg
      · exact near factor member
    · have split : scaledSum (fma a b addend).pairs (1 :: factors) =
          numberOf a * numberOf b + scaledSum addend.pairs factors := by
        simp [scaledSum, pairs, product]
      rw [split, add_sub_add_left_eq_sub]
      refine close.trans ?_
      simp only [pairs, List.length_cons]
      push_cast
      nlinarith
  | add left right ihLeft ihRight =>
    have finiteLeft : left.FiniteOperands := fun pair member =>
      finite pair (List.mem_append_left _ member)
    have finiteRight : right.FiniteOperands := fun pair member =>
      finite pair (List.mem_append_right _ member)
    set g := max left.growth right.growth with hgrowth
    have hg : 1 ≤ g := left.one_le_growth.trans (le_max_left _ _)
    have growthEq : (add left right).growth = g * (1 + unit32) := by
      have base : 1 ≤ 1 + unit32 := by linarith
      rw [growth, depth, pow_succ, hgrowth]
      congr 1
      rcases le_total left.depth right.depth with le | le
      · rw [max_eq_right le]; exact (max_eq_right (pow_le_pow_right₀ base le)).symm
      · rw [max_eq_left le]; exact (max_eq_left (pow_le_pow_right₀ base le)).symm
    have magnitudeEq : magnitudeOf (add left right).pairs =
        magnitudeOf left.pairs + magnitudeOf right.pairs := by
      simp [magnitudeOf, pairs]
    have leftNonneg := magnitudeOf_nonneg left.pairs
    have rightNonneg := magnitudeOf_nonneg right.pairs
    have lengthEq : (add left right).pairs.length = left.pairs.length + right.pairs.length := by
      simp [pairs]
    have grow : g ≤ (add left right).growth := by rw [growthEq]; nlinarith
    have total : g * magnitudeOf (add left right).pairs +
        g * (add left right).pairs.length * eta32 ≤
        (add left right).growth * (add left right).magnitude + (add left right).underflow :=
      size_mono grow le_rfl le_rfl (by linarith)
    have leftSize := size_mono (le_max_left left.growth right.growth)
      (small := left.pairs) (large := (add left right).pairs) (by linarith) (by omega)
      (by linarith [left.one_le_growth])
    have rightSize := size_mono (le_max_right left.growth right.growth)
      (small := right.pairs) (large := (add left right).pairs) (by linarith) (by omega)
      (by linarith [right.one_le_growth])
    obtain ⟨x, leftValue, leftPerturbed⟩ := ihLeft finiteLeft (noOverflow_mono range (by
      rw [abs_of_nonneg]
      · exact leftSize.trans total
      · have := left.one_le_growth
        change 0 ≤ left.growth * magnitudeOf left.pairs + left.growth * _ * eta32
        positivity))
    obtain ⟨y, rightValue, rightPerturbed⟩ := ihRight finiteRight (noOverflow_mono range (by
      rw [abs_of_nonneg]
      · exact rightSize.trans total
      · have := right.one_le_growth
        change 0 ≤ right.growth * magnitudeOf right.pairs + right.growth * _ * eta32
        positivity))
    have leftPerturbed := leftPerturbed.mono (le_max_left _ _ : left.growth ≤ g)
    have rightPerturbed := rightPerturbed.mono (le_max_right _ _ : right.growth ≤ g)
    have small : |x + y| ≤
        (add left right).growth * (add left right).magnitude + (add left right).underflow := by
      refine ((abs_add_le _ _).trans (add_le_add leftPerturbed.size rightPerturbed.size)).trans ?_
      refine le_trans (le_of_eq ?_) total
      rw [magnitudeEq, lengthEq]
      push_cast
      ring
    obtain ⟨result, value, error⟩ :=
      (operation_error_expected target (left.value target) (right.value target) 0 x y 0 leftValue rightValue
        zeroNumber).1
        (noOverflow_mono range small)
    refine ⟨result, value, ?_⟩
    rw [growthEq]
    obtain ⟨f, sameF, nearF, closeF⟩ := leftPerturbed.witness
    obtain ⟨h, sameH, nearH, closeH⟩ := rightPerturbed.witness
    refine Perturbed.round le_rfl (by simpa using error)
      ⟨f ++ h, by simp [pairs, sameF, sameH], ?_, ?_⟩
    · intro factor member
      rcases List.mem_append.mp member with member | member
      · exact nearF factor member
      · exact nearH factor member
    · rw [pairs, scaledSum_append sameF, sub_zero, List.length_append]
      push_cast
      calc _ = |(x - scaledSum left.pairs f) + (y - scaledSum right.pairs h)| := by
            congr 1; ring
        _ ≤ _ := (abs_add_le _ _).trans (add_le_add closeF closeH)
        _ = _ := by ring

end DotTree

theorem forward_error_expected : ForwardErrorExpected := by
  intro target tree finite range
  obtain ⟨result, value, perturbed⟩ := tree.perturbed target finite range
  exact ⟨result, value, perturbed.error⟩

theorem backward_error_expected : BackwardErrorExpected := by
  intro target tree finite range
  obtain ⟨result, value, perturbed⟩ := tree.perturbed target finite range
  exact ⟨result, value, perturbed.witness⟩

end AMDGPU.Reconstruct.Numerics
