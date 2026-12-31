import AMDGPU.Lowering.Shared.KernelGemmImplSpec
import CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm90_bf16_gemm
import CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm90_fp8_gemm_1d1d
import CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm90_fp8_gemm_1d2d

/-!
Expected behaviour of the sm90 GEMMs: bf16 operands, fp8 operands with a scale per row and 128
columns, and fp8 operands with the scales of `b` per 128 × 128 block.
-/

noncomputable section

namespace AMDGPU.Shared.Gemm

open Spec CUDA.deepgemm.src.deep_gemm.include.deep_gemm.common.types
open CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls

/-! ### `sm90_bf16_gemm_impl` -/

/-- The launch adds the product to `D` or stores it. When it stores, it fills the padding blocks of a
contiguous m-grouped GEMM with the product of group 0. -/
def Sm90Bf16Expected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] (t : GemmType) (M N K G : ℕ) (Ks : Fin G → ℕ)
    (accumulate : Bool) (d) (input),
    GemmResult accumulate true 1 t input d
      ((sm90_bf16_gemm.sm90_bf16_gemm_impl_spec (𝕜 := 𝕜) t M N K G Ks accumulate).f_machine d input)

/-- The kinds of GEMM with a layout, and their places. -/
def Sm90Bf16LayoutExpected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] (t : GemmType) (M N K G : ℕ) (Ks : Fin G → ℕ)
    (accumulate : Bool),
    let spec := sm90_bf16_gemm.sm90_bf16_gemm_impl_spec (𝕜 := 𝕜) t M N K G Ks accumulate
    (spec.Layout.isSome ↔ t = .normal ∨ t = .kGroupedContiguous ∨
      accumulate = false ∧ (t = .mGroupedContiguous ∨ t = .mGroupedMasked)) ∧
    ∀ layout, spec.Layout = some layout → ∀ (env : SourceEnv) (d) (input),
      let after := spec.f_machine d input
      GemmArguments layout env d input t.code M N K G ∧
      Passes layout d input "kWithAccumulation" accumulate ∧
      OperandsRead layout env d input (some "kMajorA") (if t = .mGroupedMasked then none else some "kMajorB")
        "tensor_map_a" "tensor_map_b" t input ∧
      ResultInPlace layout env d input ⟨d, input, after, ()⟩ "tensor_map_cd"
        (fun g m n => resultPlace env false "tensor_map_cd" t M g m n) d after

/-! ### `sm90_fp8_gemm_1d1d_impl` -/

/-- The kernel always adds to `D`. Column `k` of a k-grouped GEMM's group has the scale of its place
among all groups. -/
def Sm90Fp81d1dExpected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] (t : GemmType) (M N K G : ℕ) (Ks : Fin G → ℕ) (d) (input),
    t = .normal ∨ t = .kGroupedContiguous →
    let place (g k : ℕ) := (if inside : t = .kGroupedContiguous ∧ g < G then kStart Ks ⟨g, inside.2⟩ else 0) + k
    GemmResult true false 1 t
      (withScales (fun g m k => entry₂ input.sfa m (place g k / 128))
        (fun g n k => entry₂ input.sfb n (place g k / 128)) t input.codes) d
      ((sm90_fp8_gemm_1d1d.sm90_fp8_gemm_1d1d_impl_spec (𝕜 := 𝕜) t M N K G Ks).f_machine d input)

/-- The codes of a normal GEMM are read through maps, those of a k-grouped one from memory, each group
a row-major block after the groups before it. The scales have their rows contiguous. -/
def Sm90Fp81d1dLayoutExpected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] (t : GemmType) (M N K G : ℕ) (Ks : Fin G → ℕ),
    let spec := sm90_fp8_gemm_1d1d.sm90_fp8_gemm_1d1d_impl_spec (𝕜 := 𝕜) t M N K G Ks
    (spec.Layout.isSome ↔ t = .normal ∨ t = .kGroupedContiguous) ∧
    ∀ layout, spec.Layout = some layout → ∀ (env : SourceEnv) (d) (input),
      let after := spec.f_machine d input
      GemmArguments layout env d input t.code M N K G ∧
      (match t, input.codes with
        | .normal, codes => OperandsRead (Ks := Ks) layout env d input none none "tensor_map_a_base"
            "tensor_map_b_base" .normal codes
        | .kGroupedContiguous, codes => ∀ (g : Fin G) (m : Fin M) (n : Fin N) (k : Fin (Ks g)),
            Reads layout env d input [g, k, m] (codes.a g k m) (env.value "gmem_a_ptr")
              (kStart Ks g * gemmSize env "SHAPE_M" "shape_m" + m * Ks g + k) ∧
            Reads layout env d input [g, k, n] (codes.b g k n) (env.value "gmem_b_ptr")
              (kStart Ks g * gemmSize env "SHAPE_N" "shape_n" + n * Ks g + k) ∧
            Derives layout env d input [g] (Ks g) (env.array "grouped_layout" g)
        | _, _ => False) ∧
      (∀ m block, Reads layout env d input [m.val, block.val] (input.sfa m block)
        (env.value "tensor_map_sfa") (m + block * mapStride env "tensor_map_sfa" 1)) ∧
      (∀ n block, Reads layout env d input [n.val, block.val] (input.sfb n block)
        (env.value "tensor_map_sfb") (n + block * mapStride env "tensor_map_sfb" 1)) ∧
      ResultInPlace layout env d input ⟨d, input, after, ()⟩ "tensor_map_cd"
        (fun g m n => resultPlace env false "tensor_map_cd" t M g m n) d after

/-! ### `sm90_fp8_gemm_1d2d_impl` -/

/-- The kernel stores the product and keeps `D` in every row it does not write, padding included. -/
def Sm90Fp81d2dExpected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] (t : GemmType) (M N K G : ℕ) (d) (input),
    t ≠ .kGroupedContiguous →
    GemmResult false false 1 t
      (withScales (fun g m k => entry₃ input.sfa g m (k / 128))
        (fun g n k => entry₃ input.sfb g (n / 128) (k / 128)) t input.codes) d
      ((sm90_fp8_gemm_1d2d.sm90_fp8_gemm_1d2d_impl_spec (𝕜 := 𝕜) t M N K G).f_machine d input)

/-- The scales of `a` have their rows contiguous, the groups one after another along `K`. Those of `b`
are a matrix of blocks for each group, row-major unless `kMajorSFB`. -/
def Sm90Fp81d2dLayoutExpected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] (t : GemmType) (M N K G : ℕ),
    let spec := sm90_fp8_gemm_1d2d.sm90_fp8_gemm_1d2d_impl_spec (𝕜 := 𝕜) t M N K G
    (spec.Layout.isSome ↔ t ≠ .kGroupedContiguous) ∧
    ∀ layout, spec.Layout = some layout → ∀ (env : SourceEnv) (d) (input),
      let after := spec.f_machine d input
      let blocks (size : ℕ) : ℤ := (size + env.value "BLOCK_K" - 1).tdiv (env.value "BLOCK_K")
      GemmArguments layout env d input t.code M N K G ∧
      OperandsRead layout env d input none none "tensor_map_a" "tensor_map_b" t input.codes ∧
      (∀ g m block, Reads layout env d input [g.val, m.val, block.val] (input.sfa g m block)
        (env.value "tensor_map_sfa") (m + (if t = .mGroupedMasked ∨ t = .batched then
          (g : ℤ) * blocks K + block else (block : ℤ)) * mapStride env "tensor_map_sfa" 1)) ∧
      (∀ g row block, Reads layout env d input [g.val, row.val, block.val] (input.sfb g row block)
        (env.value "sfb") ((if t = .normal then 0 else (g : ℤ) * blocks N * blocks K) +
          if env.value "kMajorSFB" ≠ 0 then (row : ℤ) + (block : ℤ) * blocks N
            else (row : ℤ) * blocks K + block)) ∧
      ResultInPlace layout env d input ⟨d, input, after, ()⟩ "tensor_map_d"
        (fun g m n => resultPlace env false "tensor_map_d" t M g m n) d after

end AMDGPU.Shared.Gemm
