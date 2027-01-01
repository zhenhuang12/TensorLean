import AMDGPU.Shared.KernelBuffer
import AMDGPU.Shared.KernelLayout
import CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm100_bmk_bnk_mn
import CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm90_bmk_bnk_mn

/-!
Expected behaviour of the GEMMs of sm90 and sm100 that sum over the batch: the products of all batches
are added to an FP32 matrix in place.
-/

noncomputable section

namespace AMDGPU.Shared.Gemm

open Spec CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls
open sm90_bmk_bnk_mn sm100_bmk_bnk_mn

/-- Entry `m, n` of `d + Σ_s a[s] @ b[s].T`. -/
def batchedEntry {𝕜 : Type} [Field 𝕜] {S M N K : ℕ} (d : Tensor 𝕜 [M, N]) (a : Tensor 𝕜 [S, M, K])
    (b : Tensor 𝕜 [S, N, K]) (m : Fin M) (n : Fin N) : 𝕜 :=
  d m n + ∑ s, ∑ k, a s m k * b s n k

def BatchedExpected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] (S M N K : ℕ) (d : Tensor 𝕜 [M, N]) (a : Tensor 𝕜 [S, M, K])
    (b : Tensor 𝕜 [S, N, K]) (m : Fin M) (n : Fin N),
    (sm90_bmn_bnk_mn_gemm_impl_spec S M N K).f_machine d ⟨a, b⟩ m n = batchedEntry d a b m n ∧
    (sm100_bmn_bnk_mn_gemm_impl_spec S M N K).f_machine d ⟨a, b⟩ m n = batchedEntry d a b m n

/-- `M` and `N` are multiples of 64 and every entry is within six standard deviations. Only sm90 needs a
batch. -/
def BatchedPreExpected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] (S M N K : ℕ) (d : Tensor 𝕜 [M, N]) (a : Tensor 𝕜 [S, M, K])
    (b : Tensor 𝕜 [S, N, K]),
    let accepts := M % 64 = 0 ∧ N % 64 = 0 ∧ (∀ s m k, |a s m k| ≤ 6) ∧ (∀ s n k, |b s n k| ≤ 6) ∧
      ∀ m n, |d m n| ≤ 6
    ((sm90_bmn_bnk_mn_gemm_impl_spec S M N K).Pre d ⟨a, b⟩ ↔ 0 < S ∧ accepts) ∧
    ((sm100_bmn_bnk_mn_gemm_impl_spec S M N K).Pre d ⟨a, b⟩ ↔ accepts)

/-- The launch has a block for each tile of the result and part of the `K` blocks of all batches. -/
def BatchedLaunch {State In Out : Type} (layout : Spec.Layout State In Out) (S M N K : ℕ)
    (threads : List String) : Prop :=
  ∀ (env : SourceEnv) (state) (input), Launches layout env state input ↔
    env.value "shape_s" = S ∧ env.value "SHAPE_M" = M ∧ env.value "SHAPE_N" = N ∧
    env.value "SHAPE_K" = K ∧
    GridIs env (tileCount (env.value "SHAPE_M") (env.value "BLOCK_M") *
      tileCount (env.value "SHAPE_N") (env.value "BLOCK_N") *
      tileCount (env.value "shape_s" * (env.value "SHAPE_K").tdiv (env.value "BLOCK_K"))
        (env.value "kSplitFactor")) 1 1 ∧
    BlockIs env (threads.map env.value).sum ∧
    (env.value "SHAPE_K").tmod (env.value "BLOCK_K") = 0

def BatchedLaunchExpected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] (S M N K : ℕ),
    (∃ layout, (sm90_bmn_bnk_mn_gemm_impl_spec (𝕜 := 𝕜) S M N K).Layout = some layout ∧
      BatchedLaunch layout S M N K ["kNumTMAThreads", "kNumMathThreads"]) ∧
    ∃ layout, (sm100_bmn_bnk_mn_gemm_impl_spec (𝕜 := 𝕜) S M N K).Layout = some layout ∧
      BatchedLaunch layout S M N K ["kNumThreads"]

/-- A tensor map over `sizes` with boxes one 128-byte swizzle atom of `atom` elements wide and `rows`
high. -/
def batchedMap (atom rows : ℤ) (sizes : List ℤ) : Storage where
  box := some [atom, rows]
  swizzle := some 128
  extent := some sizes

/-- Where the operands are: the rows of the batches one after the other, by the stride of their tensor
map. Each operand has its own indices, so that it is read also where the other one is empty. -/
def BatchedLayout {In 𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] {S M N K : ℕ}
    (make : Tensor 𝕜 [S, M, K] → Tensor 𝕜 [S, N, K] → In)
    (layout : Spec.Layout (Tensor 𝕜 [M, N]) In Unit) : Prop :=
  Shaped layout ([dims [S, M, K], dims [S, N, K], dims [M, N]] ++ scalars 4 ++ [dims [3], dims [3]] ++ scalars 1)
      [dims [M, N]] ∧
  ∀ (env : SourceEnv) (d : Tensor 𝕜 [M, N]) (a : Tensor 𝕜 [S, M, K]) (b : Tensor 𝕜 [S, N, K]),
    let input := make a b
    (Passes layout d input "shape_s" S ∧ Passes layout d input "SHAPE_M" M ∧
      Passes layout d input "SHAPE_N" N ∧ Passes layout d input "SHAPE_K" K) ∧
    (∀ (s : Fin S) (m : Fin M) (k : Fin K),
      Reads layout env d input [s, m, k] (a s m k) (env.value "tensor_map_a")
        ((s * env.value "SHAPE_M" + m) * env.array "tensor_map_a.stride" 1 + k)
        (batchedMap 64 (env.value "BLOCK_M") [K, S * M])) ∧
    ∀ (s : Fin S) (n : Fin N) (k : Fin K),
      Reads layout env d input [s, n, k] (b s n k) (env.value "tensor_map_b")
        ((s * env.value "SHAPE_N" + n) * env.array "tensor_map_b.stride" 1 + k)
        (batchedMap 64 (env.value "BLOCK_N") [K, S * N])

/-- `d` is read and written at the same place, to an error relative to the sum of the magnitudes. -/
def BatchedInPlace {In 𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] {S M N K : ℕ}
    (make : Tensor 𝕜 [S, M, K] → Tensor 𝕜 [S, N, K] → In)
    (layout : Spec.Layout (Tensor 𝕜 [M, N]) In Unit)
    (result : String) (place : SourceEnv → ℤ → ℤ → ℤ) (map : SourceEnv → Storage) : Prop :=
  ∀ (env : SourceEnv) (d after : Tensor 𝕜 [M, N]) (a : Tensor 𝕜 [S, M, K]) (b : Tensor 𝕜 [S, N, K])
    (m : Fin M) (n : Fin N),
    Reads layout env d (make a b) [m, n] (d m n) (env.value result) (place env m n) (map env) ∧
    Writes layout env ⟨d, make a b, after, ()⟩ [m, n] (after m n) (env.value result) (place env m n)
      { map env with tolerance := some (.scaled (345 / 1000000) (1 / 2 ^ 126)) }
      (some (|d m n| + ∑ s, ∑ k, |a s m k| * |b s n k|))

/-- sm90 writes `d` through a pointer to its dense rows, sm100 through a tensor map. -/
def BatchedLayoutExpected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] (S M N K : ℕ),
    (∃ layout, (sm90_bmn_bnk_mn_gemm_impl_spec (𝕜 := 𝕜) S M N K).Layout = some layout ∧
      BatchedLayout (fun a b => ⟨a, b⟩) layout ∧
      BatchedInPlace (fun a b => ⟨a, b⟩) layout "d" (fun env m n => m * env.value "SHAPE_N" + n)
        fun _ => {}) ∧
    ∃ layout, (sm100_bmn_bnk_mn_gemm_impl_spec (𝕜 := 𝕜) S M N K).Layout = some layout ∧
      BatchedLayout (fun a b => ⟨a, b⟩) layout ∧
      BatchedInPlace (fun a b => ⟨a, b⟩) layout "tensor_map_d"
        (fun env m n => m * env.array "tensor_map_d.stride" 1 + n)
        fun env => batchedMap 32 (env.value "BLOCK_M") [N, M]

def BatchedBuffersExpected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] (S M N K : ℕ),
    BuffersNamed (sm90_bmn_bnk_mn_gemm_impl_spec (𝕜 := 𝕜) S M N K) ∧
    BuffersNamed (sm100_bmn_bnk_mn_gemm_impl_spec (𝕜 := 𝕜) S M N K)

end AMDGPU.Shared.Gemm
