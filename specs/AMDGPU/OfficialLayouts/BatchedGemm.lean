import AMDGPU.OfficialLayouts.BatchedGemmSpec
import AMDGPU.OfficialLayouts.DotDoO

namespace AMDGPU.OfficialLayouts.BatchedGemm

open AMDGPU.Lowering AMDGPU.Lowering.Contract Spec Spec.Numerics
open CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm90_bmk_bnk_mn

theorem exact_value {S M N K : ℕ} (state : Tensor ℝ [M, N]) (a : Tensor ℝ [S, M, K])
    (b : Tensor ℝ [S, N, K]) (m : Fin M) (n : Fin N) :
    (state + ∑ s, (a s) @ (b s)ᵀ) m n = state m n + ∑ s, ∑ k, a s m k * b s n k := by
  rw [Pi.add_apply, Pi.add_apply, Finset.sum_apply, Finset.sum_apply]
  rfl

theorem scale_value {S M N K : ℕ} (state : Tensor ℝ [M, N]) (a : Tensor ℝ [S, M, K])
    (b : Tensor ℝ [S, N, K]) (m : Fin M) (n : Fin N) :
    (|state| + ∑ s, |a s| @ |b s|ᵀ) m n = |state m n| + ∑ s, ∑ k, |a s m k| * |b s n k| := by
  rw [Pi.add_apply, Pi.add_apply, Finset.sum_apply, Finset.sum_apply]
  rfl

theorem exit_expected : ExitExpected := by
  intro S M N K L memory state input
  amd_lowered_simp [sm90_bmn_bnk_mn_gemm_impl_spec, binding]
  refine forall_congr' fun m => forall_congr' fun n => exists_congr fun stored => ?_
  refine and_congr (storedReal_iff _ _ _ (by push_cast; ring) _) ?_
  have positive : 0 ≤ |state m n| + ∑ s, ∑ k, |input.a s m k| * |input.b s n k| := by positivity
  rw [exact_value, scale_value, abs_of_nonneg positive]
  norm_num

theorem launch_expected : LaunchExpected := by
  intro S M N K L memory state input strideA strideB
  amd_lowered_simp [sm90_bmn_bnk_mn_gemm_impl_spec, binding]
  have a (s : Fin S) (m : Fin M) (k : Fin K) := storedReal_iff .bf16 2 memory
    (address := (loadNat L.kernarg 0 8 : ℤ) + (((s : ℕ) * 128 + (m : ℕ)) * strideA + (k : ℕ)) * ((2 : ℕ) : ℤ))
    (place := loadNat L.kernarg 0 8 + 2 * ((s * 128 + m) * strideA + k)) (by push_cast; ring) (input.a s m k)
  have b (s : Fin S) (n : Fin N) (k : Fin K) := storedReal_iff .bf16 2 memory
    (address := (loadNat L.kernarg 16 8 : ℤ) + (((s : ℕ) * 64 + (n : ℕ)) * strideB + (k : ℕ)) * ((2 : ℕ) : ℤ))
    (place := loadNat L.kernarg 16 8 + 2 * ((s * 64 + n) * strideB + k)) (by push_cast; ring) (input.b s n k)
  have d (m : Fin M) (n : Fin N) := storedReal_iff .fp32 4 memory
    (address := (loadNat L.kernarg 32 8 : ℤ) + ((m : ℕ) * 64 + (n : ℕ)) * ((4 : ℕ) : ℤ))
    (place := loadNat L.kernarg 32 8 + 4 * (m * 64 + n)) (by push_cast; ring) (state m n)
  simp only [strideA, strideB] at a b
  simp only [a, b, d]
  norm_num
  constructor
  · rintro ⟨⟨positive, -, -, smallA, smallB, smallD⟩, storedA, storedB, storedD, size, rfl, rfl, rfl,
      ⟨x, y, z⟩, sizeX, sizeY, sizeZ⟩
    refine ⟨positive, ⟨rfl, rfl, rfl⟩, smallA, smallB, smallD, storedA, storedB, storedD, size, ?_⟩
    omega
  · rintro ⟨positive, ⟨rfl, rfl, rfl⟩, smallA, smallB, smallD, storedA, storedB, storedD, size, rest⟩
    refine ⟨⟨positive, by norm_num, by norm_num, smallA, smallB, smallD⟩, storedA, storedB, storedD,
      size, rfl, rfl, rfl, ?_⟩
    omega

end AMDGPU.OfficialLayouts.BatchedGemm
