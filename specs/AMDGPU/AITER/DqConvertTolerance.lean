import AMDGPU.AITER.DqConvertCompose

/-!
The result of AITER's two kernels is within the tolerance that FA2's specification of
`flash_bwd_convert_dq_kernel` gives BF16. `tolerances` reads the tolerance off that specification.
`gradientBudget` is the error that the tolerance leaves to the gradient kernel, which is not proved.
-/

namespace AMDGPU.AITER.DqConvert

open Spec
open Spec.Numerics (FloatFormat)
open CUDA.flash_attention_2.src.csrc.flash_attn.src.flash_bwd_launch_template

/-- The tolerance of every output in the specification of the PTX kernel. -/
noncomputable def tolerances (B H D : ℕ) (seqlen_q : Fin B → ℕ) : List (Option Tolerance) :=
  ((flash_bwd_convert_dq_kernel_spec (𝕜 := ℝ) 1 B H D seqlen_q).Layout.map
    fun layout => layout.outputs.map (·.tolerance)).getD []

theorem tolerances_eq (B H D : ℕ) (seqlen_q : Fin B → ℕ) :
    tolerances B H D seqlen_q =
      [some (.byFormat [(.bf16, .scaled (16 / 1000) (1 / 100000)),
        (.fp16, .scaled (1 / 1000) (1 / 100000))])] := rfl

/-- What the tolerance leaves to the gradient kernel at an element of magnitude `scale`. -/
noncomputable def gradientBudget (scale : ℝ) : ℝ :=
  ((16 / 1000 - 1 / 2 ^ 8) * scale + (1 / 100000 - 1 / 2 ^ 126)) / (1 + 1 / 2 ^ 8)

/-- Where the gradient kernel keeps to its budget, dQ is within the tolerance that the specification gives
BF16: `tol` times `input.scale`, its magnitude there, and `floor`. The inequality is the one of `scaled` in
`Tolerance.Holds`, which the certificates of PTX use. -/
def ToleranceExpected : Prop :=
  ∀ (B H D : ℕ) (seqlen_q : Fin B → ℕ), ∃ choices tol floor,
    tolerances B H D seqlen_q = [some (.byFormat choices)] ∧
    choices.lookup FloatFormat.bf16 = some (.scaled tol floor) ∧
    ∀ (x : Input) (input : Unscaled B H D seqlen_q)
      (accumulator dq : ℕ) (error : Elements B H D seqlen_q) (before after : Memory),
      GradientLeaves x input accumulator error before →
      ConvertsTo x B H D seqlen_q accumulator dq before after →
      (∀ b i h d, error b i h d ≤ gradientBudget (input.scale b i h d)) →
      ∀ (b : Fin B) (i : Fin (seqlen_q b)) (h : Fin H) (d : Fin D),
        let expected := ((flash_bwd_convert_dq_kernel_spec (𝕜 := ℝ) 1 B H D seqlen_q).f_math () input).dq b i h d
        ∃ result : ℚ,
          F32.number? (F32.ofBf16 (after (dq + x.storeExact b h i + 2 * d + 1) ++
            after (dq + x.storeExact b h i + 2 * d))) = some result ∧
          |(result : ℝ) - expected| ≤ (tol : ℝ) * |input.scale b i h d| + (floor : ℝ)

/-- What is left of the tolerance after the rounding of an exact accumulator. -/
def MarginExpected : Prop :=
  ∀ scale : ℝ, 0 ≤ scale →
    16 / 1000 * scale + 1 / 100000 - roundingError scale =
        (16 / 1000 - 1 / 2 ^ 8) * scale + (1 / 100000 - 1 / 2 ^ 126) ∧
      99999 / 10000000000 < 16 / 1000 * scale + 1 / 100000 - roundingError scale

theorem margin_expected : MarginExpected := by
  intro scale positive
  have equal : 16 / 1000 * scale + 1 / 100000 - roundingError scale =
      (16 / 1000 - 1 / 2 ^ 8) * scale + (1 / 100000 - 1 / 2 ^ 126) := by
    rw [roundingError, abs_of_nonneg positive]
    ring
  refine ⟨equal, equal ▸ ?_⟩
  have : (0 : ℝ) ≤ (16 / 1000 - 1 / 2 ^ 8) * scale := mul_nonneg (by norm_num) positive
  have : (99999 / 10000000000 : ℝ) < 1 / 100000 - 1 / 2 ^ 126 := by norm_num
  linarith

theorem budget_fits {error scale : ℝ} (small : error ≤ gradientBudget scale) :
    error + ((scale + error) / 2 ^ 8 + 1 / 2 ^ 126) ≤ 16 / 1000 * scale + 1 / 100000 := by
  rw [gradientBudget, le_div_iff₀ (by norm_num)] at small
  linarith

theorem tolerance_expected : ToleranceExpected := by
  intro B H D seqlen_q
  refine ⟨_, 16 / 1000, 1 / 100000, tolerances_eq B H D seqlen_q, rfl, ?_⟩
  intro x input accumulator dq error before after gradient converts small b i h d expected
  obtain ⟨result, read, close⟩ := compose_expected B H D seqlen_q x input accumulator dq error
    before after gradient converts b i h d
  refine ⟨result, read, close.trans ?_⟩
  have value : ((flash_bwd_convert_dq_kernel_spec (𝕜 := ℝ) 1 B H D seqlen_q).f_math () input).dq b i h d =
      input.scale_softmax_rp_dropout * input.dq_accum 0 b i h d := by
    simpa using Shared.Flash2.convert_dq_expected 1 B H D seqlen_q input b i h d
  have scale : input.scale b i h d = |input.scale_softmax_rp_dropout * input.dq_accum 0 b i h d| := by
    simp [flash_bwd_convert_dq_kernel_In.scale, abs_mul]
  have nonnegative : 0 ≤ error b i h d := by
    obtain ⟨_, _, bound⟩ := gradient b i h d
    exact (abs_nonneg _).trans bound
  have fits := budget_fits (small b i h d)
  rw [value, scale, abs_abs, roundingError, abs_of_nonneg (by positivity)]
  rw [scale] at fits
  push_cast
  exact fits

end AMDGPU.AITER.DqConvert
