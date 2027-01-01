import AMDGPU.AITER.BwdNoncausalLayout
import AMDGPU.Symbolic.MetaTheory.GradientRuns
import AMDGPU.AITER.BwdNoncausalShared.Contract

/-!
The gradients of the contract as sums over rows that are numbered by naturals, as the loops of the kernel add them up.
-/

noncomputable section

namespace AMDGPU.AITER.BwdNoncausalShared

open Lowering Symbolic AMDGPU.AITER.BwdNoncausal Spec Spec.Numerics AMDGPU.Shared AMDGPU.Shared.Flash2 Finset

variable {B Lq Lk : ℕ}

/-! ### The tensors of one head -/

/-- A family that is 0 behind its end. -/
def extend {n : ℕ} (f : Fin n → ℝ) (i : ℕ) : ℝ := if h : i < n then f ⟨i, h⟩ else 0

theorem extend_fin {n : ℕ} (f : Fin n → ℝ) (i : Fin n) : extend f i = f i := dite_eq_left i.isLt

theorem extend_in {n : ℕ} (f : Fin n → ℝ) {i : ℕ} (small : i < n) : extend f i = f ⟨i, small⟩ := dite_eq_left small

theorem extend_out {n : ℕ} (f : Fin n → ℝ) {i : ℕ} (large : n ≤ i) : extend f i = 0 := dite_eq_right
    (Nat.not_lt.mpr large)

theorem extend_abs {n : ℕ} {f : Fin n → ℝ} {bound : ℝ} (positive : 0 ≤ bound) (each : ∀ i, |f i| ≤ bound) (i : ℕ) :
    |extend f i| ≤ bound := by
  unfold extend
  split
  · exact each _
  · simpa using positive

open Classical in
/-- The rational number that is `x`. -/
def rational (x : ℝ) : ℚ := if h : ∃ q : ℚ, (q : ℝ) = x then h.choose else 0

theorem rational_eq {x : ℝ} {q : ℚ} (same : (q : ℝ) = x) : rational x = q := by
  have found : ∃ q : ℚ, (q : ℝ) = x := ⟨q, same⟩
  unfold rational
  rw [dite_eq_left found]
  exact_mod_cast found.choose_spec.trans same.symm

variable (input : Input B Lq Lk) (b : Fin B) (h : Fin 2)

/-- The elements of `Q`, `K`, `V` and `DO` for the tags 0 to 3. -/
def elementOf (tag i d : ℕ) : ℝ := match tag with
  | 0 => extend (fun i : Fin Lq => extend (fun d : Fin 128 => input.q b i h d) d) i
  | 1 => extend (fun j : Fin Lk => extend (fun d : Fin 128 => input.k b j h d) d) i
  | 2 => extend (fun j : Fin Lk => extend (fun d : Fin 128 => input.v b j h d) d) i
  | 3 => extend (fun i : Fin Lq => extend (fun d : Fin 128 => input.dout b i h d) d) i
  | _ => 0

/-- `M` and `Delta` for the tags 7 and 8. -/
def numberOf (tag i : ℕ) : ℚ := match tag with
  | 7 => rational (extend (fun i : Fin Lq => input.softmax_lse b h i) i)
  | 8 => rational (extend (fun i : Fin Lq => input.delta b h i) i)
  | _ => 0

def problemOf : Problem := ⟨elementOf input b h, numberOf input b h, rational input.scale_softmax, Lq, Lk⟩

/-- The numbers that memory holds are rational. -/
structure Rational : Prop where
  sums : ∀ i, ∃ q : ℚ, (q : ℝ) = input.softmax_lse b h i
  deltas : ∀ i, ∃ q : ℚ, (q : ℝ) = input.delta b h i
  scale : ∃ q : ℚ, (q : ℝ) = input.scale_softmax

variable {input b h} (rationals : Rational input b h)

include rationals

theorem number_sums (i : ℕ) : ((problemOf input b h).number 7 i : ℝ) = extend
    (fun i : Fin Lq => input.softmax_lse b h i) i := by
  show ((rational _ : ℚ) : ℝ) = _
  by_cases small : i < Lq
  · rw [extend_in _ small]
    obtain ⟨q, same⟩ := rationals.sums ⟨i, small⟩
    rw [rational_eq same, same]
  · rw [extend_out _ (Nat.not_lt.mp small), rational_eq (q := 0) (by norm_num)]
    norm_num

theorem number_deltas (i : ℕ) : ((problemOf input b h).number 8 i : ℝ) = extend (fun i : Fin Lq => input.delta b h i)
    i := by
  show ((rational _ : ℚ) : ℝ) = _
  by_cases small : i < Lq
  · rw [extend_in _ small]
    obtain ⟨q, same⟩ := rationals.deltas ⟨i, small⟩
    rw [rational_eq same, same]
  · rw [extend_out _ (Nat.not_lt.mp small), rational_eq (q := 0) (by norm_num)]
    norm_num

theorem scale_same : ((problemOf input b h).scale : ℝ) = input.scale_softmax := by
  obtain ⟨q, same⟩ := rationals.scale
  show ((rational _ : ℚ) : ℝ) = _
  rw [rational_eq same, same]

/-! ### Weights and gradients -/

omit rationals in
theorem scoreSum_rows {x y : ℕ → ℝ} {f g : Fin 128 → ℝ} (first : ∀ d : Fin 128, x d = f d)
    (second : ∀ d : Fin 128, y d = g d) :
    scoreSum x y = ∑ d, f d * g d := by
  rw [scoreSum, sum_range]
  exact sum_congr rfl fun d _ => by rw [first, second]

omit rationals in
theorem scoreSize_rows {x y : ℕ → ℝ} {f g : Fin 128 → ℝ} (first : ∀ d : Fin 128, x d = f d)
    (second : ∀ d : Fin 128, y d = g d) :
    scoreSize x y = ∑ d, |f d| * |g d| := by
  rw [scoreSize, sum_range]
  exact sum_congr rfl fun d _ => by rw [first, second]

section

variable (uncapped : input.softcap = 0) (plain : input.alibi_slopes = none) (left : input.window_size_left = -1)
  (right : input.window_size_right = -1) (i : Fin Lq) (j : Fin Lk)

omit rationals in
theorem kvHead_same : kvHead (Hk := 2) (G := 1) h = h := Fin.ext (Nat.div_one _)

include uncapped plain left right

theorem weight_same : (problemOf input b h).weight i j = AMDGPU.AITER.BwdNoncausal.probability input b h i j := by
  have sees : Sees (input.problem b) i j :=
    ⟨fun wide => absurd (left ▸ wide : (0 : ℤ) ≤ -1) (by decide), fun wide => absurd (right ▸ wide : (0 : ℤ) ≤ -1)
        (by decide)⟩
  have product : scoreSum (elementOf input b h 0 i) (elementOf input b h 1 j) = dotProduct (input.problem b) h i j := by
    refine (scoreSum_rows (f := fun d => input.q b i h d) (g := fun d => input.k b j (kvHead (G := 1) h) d)
        (fun d => ?_)
      (fun d => ?_)).trans rfl
    · simp only [elementOf, extend_fin]
    · simp only [elementOf, extend_fin, kvHead_same]
  have value : score (input.problem b) h i j = input.scale_softmax * dotProduct (input.problem b) h i j := by
    have cap : (input.problem b).softcap = 0 := uncapped
    have bias : alibiBias (input.problem b) h i j = 0 := by
      have none : (input.problem b).alibi_slopes = none := by
        show input.alibi_slopes.map _ = none
        rw [plain]
        rfl
      rw [alibiBias, none]
    rw [score, bias, softcapped, ite_eq_left cap, sub_zero]
    rfl
  rw [AMDGPU.AITER.BwdNoncausal.probability, ite_eq_left sees, value, Problem.weight, scale_same rationals,
      number_sums rationals, extend_fin]
  rw [show (problemOf input b h).element = elementOf input b h from rfl, product]

theorem gradient_same : input.scale_softmax * (problemOf input b h).gradient i j = scoreGradient input b h i j := by
  have product : scoreSum (elementOf input b h 3 i) (elementOf input b h 2 j) = ∑ d, input.dout b i h d * input.v b j
      h d :=
    scoreSum_rows (fun d => by simp only [elementOf, extend_fin]) (fun d => by simp only [elementOf, extend_fin])
  rw [Problem.gradient, weight_same rationals uncapped plain left right, number_deltas rationals, extend_fin,
    show (problemOf input b h).element = elementOf input b h from rfl, product, scoreGradient, kvHead_same]
  ring

theorem size_same : |input.scale_softmax| * (problemOf input b h).size i j = scoreMagnitude input b h i j := by
  have product : scoreSize (elementOf input b h 3 i) (elementOf input b h 2 j) = ∑ d, |input.dout b i h d| * |input.v
      b j h d| :=
    scoreSize_rows (fun d => by simp only [elementOf, extend_fin]) (fun d => by simp only [elementOf, extend_fin])
  rw [Problem.size, weight_same rationals uncapped plain left right, number_deltas rationals, extend_fin,
    show (problemOf input b h).element = elementOf input b h from rfl, product, scoreMagnitude, kvHead_same]
  ring

end

/-! ### Gradients -/

omit rationals in
theorem overGroup_one (term : Fin 2 → ℝ) : overGroup (Hk := 2) (G := 1) h term = term h := by
  unfold overGroup
  rw [Finset.sum_eq_single (a := (h : Fin (2 * 1)))]
  · exact ite_eq_left (kvHead_same (h := h))
  · intro other _ different
    exact ite_eq_right fun same => different ((kvHead_same (h := other)).symm.trans same)
  · exact fun missing => absurd (Finset.mem_univ _) missing

section

variable (uncapped : input.softcap = 0) (plain : input.alibi_slopes = none) (left : input.window_size_left = -1)
  (right : input.window_size_right = -1) (i : Fin Lq) (j : Fin Lk) (d : Fin 128)

include uncapped plain left right

abbrev exactGradients (input : Input B Lq Lk) : Outputs ℝ B 2 1 128 Lq Lk := (spec (𝕜 := ℝ) B 2 1 128 Lq Lk).f_math ()
    input

omit uncapped plain left right rationals in
theorem elements_same : (problemOf input b h).element 0 i d = input.q b i h d ∧ (problemOf input b h).element 1 j d =
    input.k b j h d ∧
    (problemOf input b h).element 3 i d = input.dout b i h d := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [problemOf, elementOf, extend_fin]

theorem exact_dq : (exactGradients input).dq b i h d = input.scale_softmax *
    ∑ j ∈ range Lk, (problemOf input b h).element 1 j d * (problemOf input b h).gradient i j := by
  have value : (exactGradients input).dq b i h d = ∑ j, scoreGradient input b h i j * input.k b j (kvHead (G := 1) h)
      d :=
    sum_congr (s₁ := univ) rfl fun j _ =>
      congrArg (· * input.k b j (kvHead (G := 1) h) d) (scoreGradient_eq input b h i j uncapped)
  rw [value, sum_range, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← gradient_same rationals uncapped plain left right, kvHead_same]
  rw [(elements_same i j d).2.1]
  ring

theorem exact_dk : (exactGradients input).dk b j h d = input.scale_softmax *
    ∑ i ∈ range Lq, (problemOf input b h).element 0 i d * (problemOf input b h).gradient i j := by
  have whole : (exactGradients input).dk b j h d =
      overGroup (Hk := 2) (G := 1) h (fun h => ∑ i, scoreGradient input b h i j * input.q b i h d) := by
    rw [← overGroup_eq]
    exact sum_congr (s₁ := univ) rfl fun r _ => sum_congr (s₁ := univ) rfl
      fun i _ => congrArg (· * input.q b i (queryHead h r) d) (scoreGradient_eq input b _ i j uncapped)
  rw [whole, overGroup_one, sum_range, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← gradient_same rationals uncapped plain left right]
  rw [(elements_same i j d).1]
  ring

theorem exact_dv : (exactGradients input).dv b j h d =
    ∑ i ∈ range Lq, (problemOf input b h).element 3 i d * (problemOf input b h).weight i j := by
  have whole : (exactGradients input).dv b j h d =
      overGroup (Hk := 2) (G := 1) h
          (fun h => ∑ i, AMDGPU.AITER.BwdNoncausal.probability input b h i j * input.dout b i h d) := by
    rw [← overGroup_eq]
    exact sum_congr (s₁ := univ) rfl fun r _ => sum_congr (s₁ := univ) rfl
      fun i _ => congrArg (· * input.dout b i (queryHead h r) d)
          (AMDGPU.AITER.BwdNoncausal.probability_eq input b _ i j)
  rw [whole, overGroup_one, sum_range]
  refine sum_congr rfl fun i _ => ?_
  rw [← weight_same rationals uncapped plain left right]
  rw [(elements_same i j d).2.2]
  ring

theorem size_dq : input.scale.dq b i h d = |input.scale_softmax| *
    ∑ j ∈ range Lk, |(problemOf input b h).element 1 j d| * (problemOf input b h).size i j := by
  rw [dq_magnitude input b uncapped i h d, sum_range, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← size_same rationals uncapped plain left right, kvHead_same]
  rw [(elements_same i j d).2.1]
  ring

theorem size_dk : input.scale.dk b j h d = |input.scale_softmax| *
    ∑ i ∈ range Lq, |(problemOf input b h).element 0 i d| * (problemOf input b h).size i j := by
  rw [dk_magnitude input b uncapped j h d, overGroup_one, sum_range, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← size_same rationals uncapped plain left right]
  rw [(elements_same i j d).1]
  ring

theorem size_dv : input.scale.dv b j h d =
    ∑ i ∈ range Lq, |(problemOf input b h).element 3 i d| * (problemOf input b h).weight i j := by
  rw [dv_magnitude input b j h d, overGroup_one, sum_range]
  refine sum_congr rfl fun i _ => ?_
  rw [← weight_same rationals uncapped plain left right]
  rw [(elements_same i j d).2.2]
  ring

end

/-! ### Ranges -/

/-- The ranges of the contract and the bound of the weights that the tolerances take for granted. -/
theorem problem_range (uncapped : input.softcap = 0) (plain : input.alibi_slopes = none)
    (left : input.window_size_left = -1)
    (right : input.window_size_right = -1) (pre : (toleranceSpec (𝕜 := ℝ) B 2 1 128 Lq Lk).Pre () input) :
    (problemOf input b h).InRange := by
  obtain ⟨whole, weights⟩ := pre
  obtain ⟨q, k, v, scale, dout, delta, sums, few⟩ := (pre_expected _ _ _ _ _ _ _).mp whole
  have matrix {n : ℕ} {f : Fin n → Fin 128 → ℝ} (each : ∀ i d, |f i d| ≤ 6) (i d : ℕ) :
      |extend (fun i => extend (f i) d) i| ≤ 6 :=
    extend_abs (by norm_num) (fun i => extend_abs (by norm_num) (each i) d) i
  have sumsSmall (i : ℕ) : |((problemOf input b h).number 7 i : ℝ)| ≤ 1200 := by
    rw [number_sums rationals]
    refine extend_abs (by norm_num) (fun i => abs_le.mpr ?_) i
    have := sums b h i
    constructor <;> linarith
  refine ⟨fun tag i d => ?_, sumsSmall, fun i => ?_, ?_, fun i j inside => ?_, few b⟩
  · show |elementOf input b h tag i d| ≤ 6
    unfold elementOf
    split
    · exact matrix (fun i d => q b i h d) i d
    · exact matrix (fun i d => k b i h d) i d
    · exact matrix (fun i d => v b i h d) i d
    · exact matrix (fun i d => dout b i h d) i d
    · norm_num
  · rw [number_deltas rationals]
    exact extend_abs (by norm_num) (fun i => delta b h i) i
  · rw [scale_same rationals]
    exact ⟨(by positivity : (0 : ℝ) ≤ 1 / 2 ^ 126).trans scale.1, scale.2⟩
  · by_cases row : i < Lq
    · have here := weights b h ⟨i, row⟩ ⟨j, inside⟩
      rw [AMDGPU.AITER.BwdNoncausal.probability_eq, ← weight_same rationals uncapped plain left right] at here
      exact here
    · have zero (d : ℕ) : (problemOf input b h).element 0 i d = 0 := by
        show elementOf input b h 0 i d = 0
        simp only [elementOf, extend_out _ (Nat.not_lt.mp row)]
      rw [Problem.weight, number_sums rationals, extend_out _ (Nat.not_lt.mp row)]
      simp only [scoreSum, zero, zero_mul, sum_const_zero, mul_zero, sub_zero, Real.exp_zero]
      norm_num

end AMDGPU.AITER.BwdNoncausalShared
