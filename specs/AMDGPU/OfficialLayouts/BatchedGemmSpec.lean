import AMDGPU.OfficialLayouts.DotDoOSpec
import CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm90_bmk_bnk_mn

/-!
The arithmetic `amd_lowered_simp` must reach on the official DeepGEMM specification of
`sm90_bmn_bnk_mn_gemm_impl`, whose output has a tolerance relative to a scale. No AMD kernel is
claimed here. The binding is an example that names the strides `tensor_map_a.stride[1]` and
`tensor_map_b.stride[1]` as arguments of their own.
-/

namespace AMDGPU.OfficialLayouts.BatchedGemm

open AMDGPU.Lowering Spec Spec.Numerics
open CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm90_bmk_bnk_mn

/-- A kernel compiled for 128 by 64 by 256 matrices, in blocks of 64. -/
def binding : Binding := Binding.ofVars
  [("tensor_map_a", .kernarg 0 (.pointer (.float .bf16))),
   ("tensor_map_a.stride[1]", .kernarg 8 (.int .w64 true)),
   ("tensor_map_b", .kernarg 16 (.pointer (.float .bf16))),
   ("tensor_map_b.stride[1]", .kernarg 24 (.int .w64 true)),
   ("d", .kernarg 32 (.pointer (.float .fp32))), ("shape_s", .kernarg 40 (.int .w32 true)),
   ("SHAPE_M", .compileTime 128), ("SHAPE_N", .compileTime 64), ("SHAPE_K", .compileTime 256),
   ("BLOCK_M", .compileTime 64), ("BLOCK_N", .compileTime 64), ("BLOCK_K", .compileTime 64),
   ("kSplitFactor", .compileTime 1), ("kNumTMAThreads", .compileTime 128),
   ("kNumMathThreads", .compileTime 128)]

/-- At exit every element is within `345e-6` of the exact sum, relative to the sum of the products'
magnitudes, or within the smallest normal number. -/
def ExitExpected : Prop :=
  ∀ (S M N K : ℕ) (L : Dispatch) (memory : Memory) (state : Tensor ℝ [M, N])
    (input : sm90_bmn_bnk_mn_gemm_impl_In ℝ S M N K),
    ExitHolds ℝ (sm90_bmn_bnk_mn_gemm_impl_spec S M N K) binding L state input memory ↔
      ∀ (m : Fin M) (n : Fin N), ∃ stored : ℝ,
        StoredReal .fp32 4 memory (loadNat L.kernarg 32 8 + 4 * (m * 64 + n)) stored ∧
        |stored - (state m n + ∑ s, ∑ k, input.a s m k * input.b s n k)| ≤
          345 / 1000000 * (|state m n| + ∑ s, ∑ k, |input.a s m k| * |input.b s n k|) +
            1 / 2 ^ 126

/-- At launch the factors are BF16 at the strides given, the state binary32, and the sizes and the
dispatch are those the kernel was compiled for. -/
def LaunchExpected : Prop :=
  ∀ (S M N K : ℕ) (L : Dispatch) (memory : Memory) (state : Tensor ℝ [M, N])
    (input : sm90_bmn_bnk_mn_gemm_impl_In ℝ S M N K),
    let strideA := loadInt L.kernarg 8 .w64 true
    let strideB := loadInt L.kernarg 24 .w64 true
    LaunchHolds ℝ (sm90_bmn_bnk_mn_gemm_impl_spec S M N K) binding L state input memory ↔
      0 < S ∧ (M = 128 ∧ N = 64 ∧ K = 256) ∧
      (∀ s m k, |input.a s m k| ≤ sigmaRange) ∧ (∀ s n k, |input.b s n k| ≤ sigmaRange) ∧
      (∀ m n, |state m n| ≤ sigmaRange) ∧
      (∀ (s : Fin S) (m : Fin M) (k : Fin K), StoredReal .bf16 2 memory
        (loadNat L.kernarg 0 8 + 2 * ((s * 128 + m) * strideA + k)) (input.a s m k)) ∧
      (∀ (s : Fin S) (n : Fin N) (k : Fin K), StoredReal .bf16 2 memory
        (loadNat L.kernarg 16 8 + 2 * ((s * 64 + n) * strideB + k)) (input.b s n k)) ∧
      (∀ (m : Fin M) (n : Fin N), StoredReal .fp32 4 memory
        (loadNat L.kernarg 32 8 + 4 * (m * 64 + n)) (state m n)) ∧
      loadInt L.kernarg 40 .w32 true = S ∧
      L.groups.x = 8 * S ∧ L.groups.y = 1 ∧ L.groups.z = 1 ∧
      L.groupSize.x = 256 ∧ L.groupSize.y = 1 ∧ L.groupSize.z = 1

end AMDGPU.OfficialLayouts.BatchedGemm
