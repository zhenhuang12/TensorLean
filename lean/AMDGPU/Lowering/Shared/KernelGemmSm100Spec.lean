import AMDGPU.Lowering.Shared.KernelGemmImplSpec
import CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm100_bf16_gemm
import CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm100_fp8_fp4_gemm_1d1d

/-!
Expected behaviour of the sm100 GEMMs: bf16 operands, bf16 operands with the groups given by their
end offsets, and fp8 or fp4 operands with packed `ue8m0` scales.
-/

noncomputable section

namespace AMDGPU.Shared.Gemm

open Spec CUDA.deepgemm.src.deep_gemm.include.deep_gemm
open common.types epilogue.operators impls

/-! ### `sm100_bf16_gemm_impl` -/

/-- `alpha` times the product is added to `D` or stored. When it is stored, the padding blocks of a
contiguous m-grouped GEMM are filled with `alpha` times the product of group 0. -/
def Sm100Bf16Expected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] (t : GemmType)
    (M N K G : ℕ) (Ks : Fin G → ℕ) (accumulate : Bool) (d) (input),
    GemmResult accumulate true input.epilogue.alpha t input.problem d
      ((sm100_bf16_gemm.sm100_bf16_gemm_impl_spec (𝕜 := 𝕜) t M N K G Ks accumulate).f_machine d input)

/-- The kinds of GEMM with a layout, their places and the epilogue's argument. -/
def Sm100Bf16LayoutExpected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] (t : GemmType)
    (M N K G : ℕ) (Ks : Fin G → ℕ) (accumulate : Bool),
    let spec := sm100_bf16_gemm.sm100_bf16_gemm_impl_spec (𝕜 := 𝕜) t M N K G Ks accumulate
    (spec.Layout.isSome ↔ accumulate = true → t = .normal ∨ t = .kGroupedContiguous ∨ t = .batched) ∧
    ∀ layout, spec.Layout = some layout → ∀ (env : SourceEnv) (d) (input),
      let after := spec.f_machine d input
      GemmArguments layout env d input t.code M N K G ∧
      Passes layout d input "kWithAccumulation" accumulate ∧
      Passes layout d input "epilogue_operator_t" input.epilogue.className ∧
      Passes layout d input "epilogue_operator.alpha" input.epilogue.alpha ∧
      OperandsRead layout env d input (some "kMajorA") (if t = .mGroupedMasked then none else some "kMajorB")
        "tensor_map_a" "tensor_map_b" t input.problem ∧
      ResultInPlace layout env d input ⟨d, input, after, ()⟩ "tensor_map_cd"
        (fun g m n => resultPlace env true "tensor_map_cd" t M g m n) d after

/-! ### Groups given by their end offsets -/

/-- `count` rounded up to a multiple of `size`. -/
def roundUp (count size : ℕ) : ℕ := blocksFor count size * size

/-- Group `g` starts at the end of the group before it, rounded up to `size`. The first starts at 0. -/
def psumStart {G : ℕ} (ends : Fin G → ℕ) (size : ℕ) (g : Fin G) : ℕ :=
  if first : (g : ℕ) = 0 then 0 else roundUp (ends ⟨g - 1, by omega⟩) size

/-- Group `g` stores row `m`: from its start to its end rounded up to whole blocks, or to 16 rows when
zero padding is not ensured. -/
def PsumRow {𝕜 : Type} {M N K G : ℕ} (input : sm100_bf16_gemm.MGroupedPsumIn 𝕜 M N K G) (g : Fin G)
    (m : Fin M) : Prop :=
  psumStart input.grouped_layout input.block_m g ≤ m ∧
    (m : ℕ) < roundUp (input.grouped_layout g) (if input.ensure_zero_padding then input.block_m else 16)

open Classical in
/-- Each stored row is `alpha` times the product with its group's `b`. The gaps keep `D`. -/
def MGroupedPsumExpected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] (M N K G : ℕ) (d)
    (input) (m : Fin M) (n : Fin N),
    let after := (sm100_bf16_gemm.sm100_bf16_gemm_mgrouped_psum_spec (𝕜 := 𝕜) M N K G).f_machine d input
    after 0 m n = if ∃ g, PsumRow input g m then
        ∑ g, if PsumRow input g m then input.epilogue.alpha * ∑ k, input.a m k * input.b g n k else 0
      else d 0 m n

open Classical in
/-- Group `g`'s product runs over the columns from its start to its end rounded up to 64. -/
def KGroupedPsumExpected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] (M N K G : ℕ)
    (accumulate : Bool) (d) (input) (g : Fin G) (m : Fin M) (n : Fin N),
    let after := (sm100_bf16_gemm.sm100_bf16_gemm_kgrouped_psum_spec (𝕜 := 𝕜) M N K G accumulate).f_machine
      d input
    after g m n = (if accumulate then d g m n else 0) + input.epilogue.alpha *
      ∑ k : Fin K, if psumStart input.grouped_layout input.k_alignment g ≤ k ∧
        (k : ℕ) < roundUp (input.grouped_layout g) 64 then input.a k m * input.b k n else 0

def PsumLayoutExpected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] (M N K G : ℕ)
    (accumulate : Bool),
    let byRows := sm100_bf16_gemm.sm100_bf16_gemm_mgrouped_psum_spec (𝕜 := 𝕜) M N K G
    let byColumns := sm100_bf16_gemm.sm100_bf16_gemm_kgrouped_psum_spec (𝕜 := 𝕜) M N K G accumulate
    (∃ layout, byRows.Layout = some layout ∧ ∀ (env : SourceEnv) (d) (input) (g : Fin G) (m : Fin M)
        (n : Fin N) (k : Fin K),
      let after := byRows.f_machine d input
      GemmArguments layout env d input 5 M N K G ∧ Passes layout d input "kWithAccumulation" false ∧
      Passes layout d input "epilogue_operator_t" input.epilogue.className ∧
      Passes layout d input "epilogue_operator.alpha" input.epilogue.alpha ∧
      Passes layout d input "BLOCK_M" input.block_m ∧
      Passes layout d input "kEnsureZeroPadding" input.ensure_zero_padding ∧
      Reads layout env d input [m, k] (input.a m k) (env.value "tensor_map_a")
        (matrixPlace env none "tensor_map_a" m k) ∧
      Reads layout env d input [g, n, k] (input.b g n k) (env.value "tensor_map_b")
        (groupedPlace env (some "kMajorB") "tensor_map_b" N K g n k) ∧
      Reads layout env d input [g] (input.grouped_layout g) (env.value "grouped_layout") g ∧
      ResultInPlace layout env d input ⟨d, input, after, ()⟩ "tensor_map_cd"
        (fun g m n => resultPlace env true "tensor_map_cd" .mGroupedContiguous M g m n) d after) ∧
    ∃ layout, byColumns.Layout = some layout ∧ ∀ (env : SourceEnv) (d) (input) (g : Fin G) (m : Fin M)
        (n : Fin N) (k : Fin K),
      let after := byColumns.f_machine d input
      GemmArguments layout env d input 6 M N K G ∧
      Passes layout d input "kWithAccumulation" accumulate ∧
      Passes layout d input "epilogue_operator_t" input.epilogue.className ∧
      Passes layout d input "epilogue_operator.alpha" input.epilogue.alpha ∧
      Passes layout d input "kKAlignment" input.k_alignment ∧
      Reads layout env d input [k, m] (input.a k m) (env.value "tensor_map_a")
        (m + k * mapStride env "tensor_map_a" 1) ∧
      Reads layout env d input [k, n] (input.b k n) (env.value "tensor_map_b")
        (n + k * mapStride env "tensor_map_b" 1) ∧
      Reads layout env d input [g] (input.grouped_layout g) (env.value "grouped_layout") g ∧
      ResultInPlace layout env d input ⟨d, input, after, ()⟩ "tensor_map_cd"
        (fun g m n => resultPlace env true "tensor_map_cd" .kGroupedContiguous M g m n) d after

/-! ### `sm100_fp8_fp4_gemm_1d1d_impl` -/

/-- The words of four scales, each for `size` columns, of the groups before `g`. Each group's columns
are rounded up to `alignment`. -/
def scaleWordsBefore {G : ℕ} (Ks : Fin G → ℕ) (alignment size g : ℕ) : ℕ :=
  ∑ j : Fin G, if (j : ℕ) < g then blocksFor (roundUp (Ks j) alignment) (4 * size) else 0

/-- The scale of column `k` in a row of words: the byte `k / size` counted from the low end of word
`first`, as the power of two with exponent bias 127. -/
def packedScale (𝕜 : Type) [Field 𝕜] (words : ℕ → ℕ) (size first k : ℕ) : 𝕜 :=
  2 ^ (((words (first + k / (4 * size)) >>> (8 * (k / size % 4))) % 256 : ℕ) - 127 : ℤ)

/-- Codes times their scales, through the epilogue, are added to `D` or stored, with padding filled as
for bf16. The scale words of a k-grouped GEMM's groups follow each other. -/
def Sm100Fp8Expected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] (t : GemmType)
    (M N K G : ℕ) (Ks : Fin G → ℕ) (GA GB KA : ℕ) (accumulate : Bool) (d) (input),
    let first (size g : ℕ) := if t = .kGroupedContiguous then scaleWordsBefore Ks KA size g else 0
    let layer (g : ℕ) := if t = .kGroupedContiguous then 0 else g
    GemmResult accumulate true input.codes.epilogue.alpha t
      (withScales (fun g m k => packedScale 𝕜 (entry₃ input.sfa (layer g) m) GA (first GA g) k)
        (fun g n k => packedScale 𝕜 (entry₃ input.sfb (layer g) n) GB (first GB g) k) t
        input.codes.problem) d
      ((sm100_fp8_fp4_gemm_1d1d.sm100_fp8_fp4_gemm_1d1d_impl_spec (𝕜 := 𝕜) t M N K G Ks GA GB KA
        accumulate).f_machine d input)

/-- The rows of scale words are contiguous. The groups of a masked or batched GEMM, and those of `b` in
a contiguous m-grouped one, follow each other along `K`. -/
def Sm100Fp8LayoutExpected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] (t : GemmType)
    (M N K G : ℕ) (Ks : Fin G → ℕ) (GA GB KA : ℕ) (accumulate : Bool),
    let spec := sm100_fp8_fp4_gemm_1d1d.sm100_fp8_fp4_gemm_1d1d_impl_spec (𝕜 := 𝕜) t M N K G Ks GA GB KA
      accumulate
    (spec.Layout.isSome ↔ accumulate = true → t = .normal ∨ t = .kGroupedContiguous ∨ t = .batched) ∧
    ∀ layout, spec.Layout = some layout → ∀ (env : SourceEnv) (d) (input),
      let after := spec.f_machine d input
      let words (size : String) : ℤ := (K + 4 * env.value size - 1).tdiv (4 * env.value size)
      GemmArguments layout env d input t.code M N K G ∧
      Passes layout d input "kWithAccumulation" accumulate ∧
      Passes layout d input "epilogue_operator_t" input.codes.epilogue.className ∧
      Passes layout d input "kGranKA" GA ∧ Passes layout d input "kGranKB" GB ∧
      Passes layout d input "kKAlignment" KA ∧
      OperandsRead layout env d input (some "kMajorA") (some "kMajorB") "tensor_map_a" "tensor_map_b" t
        input.codes.problem ∧
      (∀ g m word, Reads layout env d input [g.val, m.val, word.val] (input.sfa g m word)
        (env.value "tensor_map_sfa") (m + (if t = .mGroupedMasked ∨ t = .batched then
          (g : ℤ) * words "kGranKA" + word else (word : ℤ)) * mapStride env "tensor_map_sfa" 1)) ∧
      (∀ g n word, Reads layout env d input [g.val, n.val, word.val] (input.sfb g n word)
        (env.value "tensor_map_sfb") (n + (if t = .normal ∨ t = .kGroupedContiguous then (word : ℤ)
          else (g : ℤ) * words "kGranKB" + word) * mapStride env "tensor_map_sfb" 1)) ∧
      ResultInPlace layout env d input ⟨d, input, after, ()⟩ "tensor_map_cd"
        (fun g m n => resultPlace env true "tensor_map_cd" t M g m n) d after

end AMDGPU.Shared.Gemm
