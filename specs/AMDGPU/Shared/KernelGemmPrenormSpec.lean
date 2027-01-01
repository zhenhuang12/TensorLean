import AMDGPU.Shared.KernelGemmSpec
import AMDGPU.Shared.KernelLayout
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

/-- The map of an operand over `sizes`: boxes one 128-byte swizzle atom of `atom` elements wide and
`rows` high. -/
def prenormMap (atom rows : ℤ) (sizes : List ℤ) : Storage where
  box := some [atom, rows]
  swizzle := some 128
  extent := some sizes

/-- The map of `d`, of FP32: boxes of one swizzle atom and a block of rows, and one split where the
kernel's map has a dimension `layers` for them. The error of the TF32 product is relative to the product
of the magnitudes. -/
def prenormResult (env : SourceEnv) (M N : ℤ) (layers : List ℤ) : Storage where
  tolerance := some (.scaled (31 / 1000) (1 / 2 ^ 119))
  box := some ((env.value "kSwizzleCDMode").tdiv 4 :: env.value "BLOCK_M" :: layers.map fun _ => 1)
  swizzle := some (env.value "kSwizzleCDMode")
  extent := some (N :: M :: layers)

open Classical in
/-- Where the operands and results are: rows by the stride of their tensor map, the splits of `d` in a
third dimension when there are several, and `sqr_sum` split after split. -/
def PrenormLayout {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] {M N K S : ℕ} (layers : List ℤ)
    (layout : Spec.Layout Unit (HcPrenormIn 𝕜 M N K S) (HcPrenormOut 𝕜 M N S))
    (f : HcPrenormIn 𝕜 M N K S → HcPrenormOut 𝕜 M N S) : Prop :=
  Shaped layout ([dims [M, K], dims [N, K], dims [S + 1]] ++ scalars 4 ++ [dims [3], dims [3]])
      [dims [S, M, N], dims [S, M]] ∧
  ∀ (env : SourceEnv) (input),
    let outcome : Outcome _ _ _ := ⟨(), input, (), f input⟩
    Passes layout () input "shape_m" M ∧ Passes layout () input "SHAPE_N" N ∧
    Passes layout () input "SHAPE_K" K ∧ Passes layout () input "kNumSplits" S ∧
    (∀ (m : Fin M) (k : Fin K),
      Reads layout env () input [m, k] (input.a m k) (env.value "tensor_map_a")
        (m * env.array "tensor_map_a.stride" 1 + k) (prenormMap 64 (env.value "BLOCK_M") [K, M])) ∧
    (∀ (n : Fin N) (k : Fin K),
      Reads layout env () input [n, k] (input.b n k) (env.value "tensor_map_b")
        (n * env.array "tensor_map_b.stride" 1 + k) (prenormMap 32 (env.value "BLOCK_N") [K, N])) ∧
    (∀ edge : Fin (S + 1),
      Derives layout env () input [edge] (input.kSplit.cu edge) (splitStart env edge)) ∧
    (∀ (m : Fin M) (n : Fin N) (s : Fin S),
      Writes layout env outcome [s, m, n] (outcome.output.d s m n) (env.value "tensor_map_d")
        (n + m * env.array "tensor_map_d.stride" 1 +
          if env.value "kNumSplits" = 1 then 0 else s * env.array "tensor_map_d.stride" 2)
        (prenormResult env M N layers)
        (some (∑ k, if InSplit input.kSplit s k then |input.a m k| * |input.b n k| else 0))) ∧
    (∀ (m : Fin M) (s : Fin S),
      Writes layout env outcome [s, m] (outcome.output.sqr_sum s m) (env.value "sqr_sum")
        (s * env.value "shape_m" + m) { tolerance := some (.scaled (345 / 1000000) (1 / 2 ^ 109)) }
        (some (∑ k, if InSplit input.kSplit s k then input.a m k * input.a m k else 0)))

/-- The map of sm90's `d` has no dimension for the splits, that of sm100's has. -/
def PrenormLayoutExpected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] (M N K S : ℕ),
    (∃ layout, (sm90_tf32_hc_prenorm_gemm_impl_spec (𝕜 := 𝕜) M N K S).Layout = some layout ∧
      PrenormLayout [] layout ((sm90_tf32_hc_prenorm_gemm_impl_spec M N K S).f_math ())) ∧
    ∃ layout, (sm100_tf32_hc_prenorm_gemm_impl_spec (𝕜 := 𝕜) M N K S).Layout = some layout ∧
      PrenormLayout [(S : ℤ)] layout ((sm100_tf32_hc_prenorm_gemm_impl_spec M N K S).f_math ())

/-- The launch has a block for each split and tile of rows, and the splits begin where the input's do. -/
def PrenormLaunch {𝕜 : Type} {M N K S : ℕ}
    (layout : Spec.Layout Unit (HcPrenormIn 𝕜 M N K S) (HcPrenormOut 𝕜 M N S))
    (threads : List String) : Prop :=
  ∀ (env : SourceEnv) (input), Launches layout env () input ↔
    (∀ edge : Fin (S + 1), splitStart env edge = input.kSplit.cu edge) ∧
    env.value "shape_m" = M ∧ env.value "SHAPE_N" = N ∧ env.value "SHAPE_K" = K ∧
    env.value "kNumSplits" = S ∧
    GridIs env (env.value "kNumSplits" * tileCount (env.value "shape_m") (env.value "BLOCK_M")) 1 1 ∧
    BlockIs env (threads.map env.value).sum

def PrenormLaunchExpected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] (M N K S : ℕ),
    (∃ layout, (sm90_tf32_hc_prenorm_gemm_impl_spec (𝕜 := 𝕜) M N K S).Layout = some layout ∧
      PrenormLaunch layout ["kNumMathThreads", "kNumTMAThreads"]) ∧
    ∃ layout, (sm100_tf32_hc_prenorm_gemm_impl_spec (𝕜 := 𝕜) M N K S).Layout = some layout ∧
      PrenormLaunch layout ["kNumMMAThreads", "kNumCastAndReduceThreads"]

/-- The splits cover `K`, `N` is at most what the kernel's block holds, and the operands are within six
standard deviations. -/
def PrenormInputExpected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] (M N K S : ℕ) (input : HcPrenormIn 𝕜 M N K S),
    let accepts (columns : ℕ) := 0 < S ∧ input.kSplit.cu 0 = 0 ∧ input.kSplit.cu (Fin.last S) = K ∧
      N ≤ columns ∧ N % 8 = 0 ∧
      (∀ m k, |input.a m k| ≤ 6) ∧ ∀ n k, |input.b n k| ≤ 6
    ((sm90_tf32_hc_prenorm_gemm_impl_spec M N K S).Pre () input ↔ accepts 32) ∧
    ((sm100_tf32_hc_prenorm_gemm_impl_spec M N K S).Pre () input ↔ accepts 128)

end AMDGPU.Shared.Gemm
