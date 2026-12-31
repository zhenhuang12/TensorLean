import AMDGPU.AITER.DqConvertDomain
import AMDGPU.Semantics.FloatArith
import AMDGPU.Semantics.Machine
import AMDGPU.Shared.KernelFlash2Bwd

/-!
How AITER's two kernels give the result of FA2's `flash_bwd_convert_dq_kernel`, `dq = c * ∑ accum`.
FA2 leaves `c` to that kernel. AITER's gradient kernel multiplies by `c` before it adds to the
accumulator, and `dq_convert` only sums and converts. `GradientLeaves` is what the gradient kernel has
to be proved to leave, `ConvertsTo` what `dq_convert` has to be proved to store. Neither is proved
here. `ComposeExpected` says that the two give the PTX statement.
-/

namespace AMDGPU.AITER.DqConvert

open CUDA.flash_attention_2.src.csrc.flash_attn.src.flash_bwd_launch_template

variable {B H D : ℕ} {seqlen_q : Fin B → ℕ}

/-- FA2's input for a call that AITER gives to `dq_convert`: one split of unscaled sums, and `c`. -/
abbrev Unscaled (B H D : ℕ) (seqlen_q : Fin B → ℕ) := flash_bwd_convert_dq_kernel_In ℝ 1 B H D seqlen_q

/-- A number for every element of dQ. -/
abbrev Elements (B H D : ℕ) (seqlen_q : Fin B → ℕ) := (b : Fin B) → Fin (seqlen_q b) → Fin H → Fin D → ℝ

/-- The gradient kernel's obligation. Its accumulator lies at `accumulator` in AITER's layout, which
`dq_convert` reads. Every element is a number within its `error` of `c` times the unscaled sum. -/
def GradientLeaves (x : Input) (input : Unscaled B H D seqlen_q) (accumulator : ℕ)
    (error : Elements B H D seqlen_q) (memory : Memory) : Prop :=
  ∀ (b : Fin B) (i : Fin (seqlen_q b)) (h : Fin H) (d : Fin D),
    ∃ held : ℚ, F32.number? (memory.read (accumulator + x.loadExact b h i + 4 * d)) = some held ∧
      |(held : ℝ) - input.scale_softmax_rp_dropout * input.dq_accum 0 b i h d| ≤ error b i h d

/-- One rounding to BF16, to either neighbour at a tie: half a unit of its 8-bit significand. The mode of the
kernel makes a denormal operand zero, which loses less than the smallest normal number. That is more than
half of the smallest BF16 denormal. -/
noncomputable def roundingError (value : ℝ) : ℝ := |value| / 2 ^ 8 + 1 / 2 ^ 126

/-- `dq_convert`'s obligation for one split: every element of dQ is one rounding of the accumulator. -/
def ConvertsTo (x : Input) (B H D : ℕ) (seqlen_q : Fin B → ℕ) (accumulator dq : ℕ)
    (before after : Memory) : Prop :=
  ∀ (b : Fin B) (i : Fin (seqlen_q b)) (h : Fin H) (d : Fin D) (held : ℚ),
    F32.number? (before.read (accumulator + x.loadExact b h i + 4 * d)) = some held →
    ∃ result : ℚ,
      F32.number? (F32.ofBf16 (after (dq + x.storeExact b h i + 2 * d + 1) ++
        after (dq + x.storeExact b h i + 2 * d))) = some result ∧
      |(result : ℝ) - held| ≤ roundingError held

/-- Then dQ is what FA2's specification computes, up to the two errors. -/
def ComposeExpected : Prop :=
  ∀ (B H D : ℕ) (seqlen_q : Fin B → ℕ) (x : Input) (input : Unscaled B H D seqlen_q)
    (accumulator dq : ℕ) (error : Elements B H D seqlen_q) (before after : Memory),
    GradientLeaves x input accumulator error before →
    ConvertsTo x B H D seqlen_q accumulator dq before after →
    ∀ (b : Fin B) (i : Fin (seqlen_q b)) (h : Fin H) (d : Fin D),
      let expected := ((flash_bwd_convert_dq_kernel_spec (𝕜 := ℝ) 1 B H D seqlen_q).f_math () input).dq b i h d
      ∃ result : ℚ,
        F32.number? (F32.ofBf16 (after (dq + x.storeExact b h i + 2 * d + 1) ++
          after (dq + x.storeExact b h i + 2 * d))) = some result ∧
        |(result : ℝ) - expected| ≤ error b i h d + roundingError (|expected| + error b i h d)

theorem compose_expected : ComposeExpected := by
  intro B H D seqlen_q x input accumulator dq error before after gradient converts b i h d expected
  obtain ⟨held, read, close⟩ := gradient b i h d
  obtain ⟨result, stored, rounded⟩ := converts b i h d held read
  have value : expected = input.scale_softmax_rp_dropout * input.dq_accum 0 b i h d := by
    have := Shared.Flash2.convert_dq_expected 1 B H D seqlen_q input b i h d
    simpa using this
  rw [← value] at close
  refine ⟨result, stored, ?_⟩
  have size : |(held : ℝ)| ≤ |expected| + error b i h d := by
    have := abs_sub_abs_le_abs_sub (held : ℝ) expected
    linarith
  have positive : 0 ≤ |expected| + error b i h d := (abs_nonneg _).trans size
  have total := abs_sub_le (result : ℝ) held expected
  unfold roundingError at rounded ⊢
  rw [abs_of_nonneg positive]
  have : |(held : ℝ)| / 2 ^ 8 ≤ (|expected| + error b i h d) / 2 ^ 8 := by gcongr
  linarith

end AMDGPU.AITER.DqConvert
