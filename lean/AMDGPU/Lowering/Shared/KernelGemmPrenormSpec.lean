import AMDGPU.Lowering.Shared.KernelGemmSpec
import CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm100_tf32_hc_prenorm_gemm

/-!
Expected behaviour of the HyperConnection prenorm GEMMs of sm90 and sm100: the product and the sum of
squares of each row, each over the part of `K` that a split takes.
-/

noncomputable section

namespace AMDGPU.Shared.Gemm

open Spec CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls
open sm90_tf32_hc_prenorm_gemm sm100_tf32_hc_prenorm_gemm

/-- Column `k` belongs to split `s`. -/
def InSplit {S K : ℕ} (split : Tensor.Varlen S K) (s : Fin S) (k : Fin K) : Prop :=
  split.cu s.castSucc ≤ k ∧ (k : ℕ) < split.cu s.succ

open Classical in
/-- `d` is `A @ B.T` and `sqr_sum` the sum of the squares of `A`'s rows, over the columns of the
split. -/
def PrenormValues {𝕜 : Type} [Field 𝕜] {M N K S : ℕ} (input : HcPrenormIn 𝕜 M N K S)
    (output : HcPrenormOut 𝕜 M N S) : Prop :=
  ∀ (s : Fin S) (m : Fin M),
    (∀ n, output.d s m n = ∑ k, if InSplit input.kSplit s k then input.a m k * input.b n k else 0) ∧
    output.sqr_sum s m = ∑ k, if InSplit input.kSplit s k then input.a m k * input.a m k else 0

def PrenormExpected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] (M N K S : ℕ) (input),
    PrenormValues input ((sm90_tf32_hc_prenorm_gemm_impl_spec (𝕜 := 𝕜) M N K S).f_math () input) ∧
    PrenormValues input ((sm100_tf32_hc_prenorm_gemm_impl_spec (𝕜 := 𝕜) M N K S).f_math () input)

/-- The first and last splits begin and end with `K`, so with their order every column is in exactly
one split. -/
def PrenormCoverExpected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] (M N K S : ℕ) (input : HcPrenormIn 𝕜 M N K S), input.Valid →
    ∀ k, ∃! s, InSplit input.kSplit s k

/-- The first column of split `s`: whole blocks are dealt out in order, one more to each of the first
`blocks % splits` splits, and the last block may be short. -/
def splitStart (env : SourceEnv) (s : ℕ) : ℤ :=
  let blocks := (env.value "SHAPE_K" + env.value "BLOCK_K" - 1).tdiv (env.value "BLOCK_K")
  let splits := env.value "kNumSplits"
  min ((s * blocks.tdiv splits + min (s : ℤ) (blocks.tmod splits)) * env.value "BLOCK_K")
    (env.value "SHAPE_K")

/-- Where the operands and results are: rows by the stride of their tensor map, the splits of `d` in a
third dimension when there are several, and `sqr_sum` split after split. -/
def PrenormLayout {𝕜 : Type} {M N K S : ℕ}
    (layout : Spec.Layout Unit (HcPrenormIn 𝕜 M N K S) (HcPrenormOut 𝕜 M N S))
    (f : HcPrenormIn 𝕜 M N K S → HcPrenormOut 𝕜 M N S) : Prop :=
  layout.outputs.length = 2 ∧
  ∀ (env : SourceEnv) (input) (m : Fin M) (n : Fin N) (k : Fin K) (s : Fin S) (edge : Fin (S + 1)),
    let outcome : Outcome _ _ _ := ⟨(), input, (), f input⟩
    Passes layout () input "shape_m" M ∧ Passes layout () input "SHAPE_N" N ∧
    Passes layout () input "SHAPE_K" K ∧ Passes layout () input "kNumSplits" S ∧
    Reads layout env () input [m, k] (input.a m k) (env.value "tensor_map_a")
      (m * env.array "tensor_map_a.stride" 1 + k) ∧
    Reads layout env () input [n, k] (input.b n k) (env.value "tensor_map_b")
      (n * env.array "tensor_map_b.stride" 1 + k) ∧
    Derives layout env () input [edge] (input.kSplit.cu edge) (splitStart env edge) ∧
    Writes layout env outcome [s, m, n] (outcome.output.d s m n) (env.value "tensor_map_d")
      (n + m * env.array "tensor_map_d.stride" 1 +
        if env.value "kNumSplits" = 1 then 0 else s * env.array "tensor_map_d.stride" 2) ∧
    Writes layout env outcome [s, m] (outcome.output.sqr_sum s m) (env.value "sqr_sum")
      (s * env.value "shape_m" + m)

def PrenormLayoutExpected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] (M N K S : ℕ),
    (∃ layout, (sm90_tf32_hc_prenorm_gemm_impl_spec (𝕜 := 𝕜) M N K S).Layout = some layout ∧
      PrenormLayout layout ((sm90_tf32_hc_prenorm_gemm_impl_spec M N K S).f_math ())) ∧
    ∃ layout, (sm100_tf32_hc_prenorm_gemm_impl_spec (𝕜 := 𝕜) M N K S).Layout = some layout ∧
      PrenormLayout layout ((sm100_tf32_hc_prenorm_gemm_impl_spec M N K S).f_math ())

/-- The sizes and ranges the two kernels accept. -/
def PrenormInputExpected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] (M N K S : ℕ) (input : HcPrenormIn 𝕜 M N K S),
    let accepts (columns : ℕ) := input.Valid ∧ N ≤ columns ∧ N % 8 = 0 ∧
      (∀ m k, |input.a m k| ≤ Numerics.sigmaRange) ∧ ∀ n k, |input.b n k| ≤ Numerics.sigmaRange
    ((sm90_tf32_hc_prenorm_gemm_impl_spec M N K S).Pre () input ↔ accepts 32) ∧
    ((sm100_tf32_hc_prenorm_gemm_impl_spec M N K S).Pre () input ↔ accepts 128)

end AMDGPU.Shared.Gemm
