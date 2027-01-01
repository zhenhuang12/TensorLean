import AMDGPU.AITER.BwdNoncausalShared.Numbers
import AMDGPU.AITER.BwdNoncausalShared.Placement

/-!
Gradients in memory that are close to the exact ones are what the contract asks for.
-/

noncomputable section

namespace AMDGPU.AITER.BwdNoncausalShared

open Lowering Symbolic AMDGPU.AITER.BwdNoncausal Spec Spec.Numerics Finset

/-! ### The gradients of a problem -/

/-- Element `column` of row `row` of a gradient. -/
def total (P : Problem) : Gradient → ℕ → ℕ → ℝ
  | .dq, i, d => P.scale * ∑ j ∈ range P.keys, P.element 1 j d * P.gradient i j
  | .dk, j, d => P.scale * ∑ i ∈ range P.queries, P.element 0 i d * P.gradient i j
  | .dv, j, d => ∑ i ∈ range P.queries, P.element 3 i d * P.weight i j

/-- The same sums over the magnitudes of the terms. -/
def magnitude (P : Problem) : Gradient → ℕ → ℕ → ℝ
  | .dq, i, d => P.scale * ∑ j ∈ range P.keys, |P.element 1 j d| * P.size i j
  | .dk, j, d => P.scale * ∑ i ∈ range P.queries, |P.element 0 i d| * P.size i j
  | .dv, j, d => ∑ i ∈ range P.queries, |P.element 3 i d| * P.weight i j

/-- The half word is an element of a gradient within its tolerance. -/
def Close (P : Problem) (t : Gradient) (row column : ℕ) (half : Half) : Prop :=
  ∃ y, IsCode half y ∧ |y - total P t row column| ≤ 7 / 100 * magnitude P t row column + 1 / 100000

/-! ### The postcondition -/

theorem scaled_holds {ι : Type} [Fintype ι] {stored exact scale : ι → Option (SrcValue ℝ)}
    {format : ι → Option FloatFormat}
    {tol floor : ℚ} (each : ∀ i, ∃ x y s : ℝ, stored i = some (.real (.ofReal x)) ∧ exact i = some (.real (.ofReal y)) ∧
      scale i = some (.real (.ofReal s)) ∧ |x - y| ≤ tol * |s| + floor) :
    ToleranceHolds (some (.scaled tol floor)) stored exact scale format := by
  constructor <;> intro i <;> obtain ⟨x, y, s, h1, h2, h3, close⟩ := each i
  · simp [h1, h2, SrcValue.toReal?, ExtReal.toReal?, ExtReal.ofReal]
  · simpa [h1, h2, h3, SrcValue.toReal?, ExtReal.toReal?, ExtReal.ofReal] using close

theorem read_code {memory : Memory} {address : ℤ} {y : ℝ} (positive : 0 ≤ address)
    (code : IsCode (halfAt memory address.toNat) y) :
    deref memory (some (SrcValue.pointer (𝕜 := ℝ) address (.float .bf16))) = some (.real (.ofReal y)) := by
  obtain ⟨q, number, rfl⟩ := code
  refine (read_float_eq floatWidth_bf16 _ _ _).mpr ⟨positive, ExtReal.ofReal q, ?_, rfl⟩
  show floatValue .bf16 (loadNat memory address.toNat 2) = _
  rw [Contract.loadNat_half]
  exact (floatValue_half _ _).mpr number

theorem bound_le {size bound : ℝ} (same : size = bound) :
    7 / 100 * bound + 1 / 100000 ≤ ((7 / 100 : ℚ) : ℝ) * |size| + ((1 / 100000 : ℚ) : ℝ) := by
  subst same
  have below := le_abs_self size
  push_cast
  linarith

variable {L : Dispatch} {before after : Memory} {B Lq Lk : ℕ} {input : Input B Lq Lk}

theorem exits_of (launched : Launched L before B Lq Lk input) (rationals : ∀ b h, Rational input b h)
    (positive : 0 ≤ input.scale_softmax)
    (each : ∀ (t : Gradient) (b : Fin B) (h : Fin 2) (i d : ℕ), i < t.rows Lq Lk → d < 128 →
      0 ≤ t.matrix.cell L b i h d ∧ Close (problemOf input b h) t i d (halfAt after (t.matrix.cell L b i h d).toNat)) :
    ExitHolds ℝ (toleranceSpec (𝕜 := ℝ) B 2 1 128 Lq Lk) binding L () input after := by
  intro view member
  rcases List.mem_cons.mp (List.mem_filter.mp member).1 with rfl | member
  · refine scaled_holds (tol := 7 / 100) (floor := 1 / 100000) ?_
    rintro ⟨b, i, h, d, ⟨⟩⟩
    obtain ⟨nonneg, y, code, close⟩ := each .dq b h i d i.isLt d.isLt
    refine ⟨y, _, _, ?_, srcValue_real _, srcValue_real _, ?_⟩
    · exact (congrArg (deref after)
          (eval_place (binding := binding) (memory := after) (tensor := "DQ") (z := "stride_dqb")
        (h := "stride_dqh") (m := "stride_dqm") (d := "stride_dqd") rfl rfl rfl rfl rfl _ _ _ _)).trans
            (read_code nonneg code)
    · have value := exact_dq (rationals b h) launched.softcap launched.plain launched.left launched.right i d
      have size := size_dq (rationals b h) launched.softcap launched.plain launched.left launched.right i d
      rw [total, magnitude, scale_same (rationals b h)] at close
      rw [abs_of_nonneg positive] at size
      exact (Eq.le (congrArg (fun z => |y - z|) value)).trans (close.trans (bound_le size))
  rcases List.mem_cons.mp member with rfl | member
  · refine scaled_holds (tol := 7 / 100) (floor := 1 / 100000) ?_
    rintro ⟨b, j, h, d, ⟨⟩⟩
    obtain ⟨nonneg, y, code, close⟩ := each .dk b h j d j.isLt d.isLt
    refine ⟨y, _, _, ?_, srcValue_real _, srcValue_real _, ?_⟩
    · exact (congrArg (deref after)
          (eval_place (binding := binding) (memory := after) (tensor := "DK") (z := "stride_dkb")
        (h := "stride_dkh") (m := "stride_dkn") (d := "stride_dkd") rfl rfl rfl rfl rfl _ _ _ _)).trans
            (read_code nonneg code)
    · have value := exact_dk (rationals b h) launched.softcap launched.plain launched.left launched.right j d
      have size := size_dk (rationals b h) launched.softcap launched.plain launched.left launched.right j d
      rw [total, magnitude, scale_same (rationals b h)] at close
      rw [abs_of_nonneg positive] at size
      exact (Eq.le (congrArg (fun z => |y - z|) value)).trans (close.trans (bound_le size))
  · obtain rfl := List.mem_singleton.mp member
    refine scaled_holds (tol := 7 / 100) (floor := 1 / 100000) ?_
    rintro ⟨b, j, h, d, ⟨⟩⟩
    obtain ⟨nonneg, y, code, close⟩ := each .dv b h j d j.isLt d.isLt
    refine ⟨y, _, _, ?_, srcValue_real _, srcValue_real _, ?_⟩
    · exact (congrArg (deref after)
          (eval_place (binding := binding) (memory := after) (tensor := "DV") (z := "stride_dvb")
        (h := "stride_dvh") (m := "stride_dvn") (d := "stride_dvd") rfl rfl rfl rfl rfl _ _ _ _)).trans
            (read_code nonneg code)
    · have value := exact_dv (rationals b h) launched.softcap launched.plain launched.left launched.right j d
      have size := size_dv (rationals b h) launched.softcap launched.plain launched.left launched.right j d
      rw [total, magnitude] at close
      exact (Eq.le (congrArg (fun z => |y - z|) value)).trans (close.trans (bound_le size))

end AMDGPU.AITER.BwdNoncausalShared
