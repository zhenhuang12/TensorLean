import AMDGPU.Shared.KernelGemmImplSpec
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

/-- The operands are within six standard deviations, and the old `D` within 32 times that where it is
added to. `D` is not FP8, nor rounded where it is added to. -/
def Sm100Bf16PreExpected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] (t : GemmType)
    (M N K G : ℕ) (Ks : Fin G → ℕ) (accumulate : Bool) (d) (input),
    (sm100_bf16_gemm.sm100_bf16_gemm_impl_spec (𝕜 := 𝕜) t M N K G Ks accumulate).Pre d input ↔
      (accumulate = true → t = .normal ∨ t = .kGroupedContiguous ∨ t = .batched) ∧
      GemmIn.Valid t input.problem ∧ input.epilogue ≠ .quantizeToFP8 ∧
      (accumulate = true → input.epilogue ≠ .stochasticRoundToBF16) ∧
      EachEntry (fun x => |x| ≤ 6) t input.problem ∧ (accumulate = true → ∀ g m n, |d g m n| ≤ 192)

/-- One block for each processor, of the threads that multiply and those that finish. -/
def Sm100Blocks (env : SourceEnv) : Prop :=
  GridIs env (env.value "kNumSMs") 1 1 ∧
    BlockIs env (env.value "kNumNonEpilogueThreads" + env.value "kNumEpilogueThreads")

/-- The blocks that share an operand are a cluster. -/
def Sm100Bf16LaunchExpected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] (t : GemmType)
    (M N K G : ℕ) (Ks : Fin G → ℕ) (accumulate : Bool) (layout),
    (sm100_bf16_gemm.sm100_bf16_gemm_impl_spec (𝕜 := 𝕜) t M N K G Ks accumulate).Layout = some layout →
    ∀ (env : SourceEnv) (d) (input), Launches layout env d input ↔
      KindArguments env t input.problem ∧ env.value "kGemmType" = t.code ∧
      Flag (env.value "kWithAccumulation") accumulate ∧ SizesAre env M N K G ∧ Sm100Blocks env ∧
      ClusterIs env (env.value "kNumMulticast") ∧ SizesPositive env

/-- The map of an operand: boxes of one tile, whose rows the blocks of a cluster share when the operand is
`multicast`. -/
@[simp] def sm100Map (env : SourceEnv) (name swizzle rows depth : String) (multicast : Prop)
    [Decidable multicast] : OperandMap :=
  ⟨name, env.value swizzle, (env.value swizzle).tdiv (env.value (name ++ ".elementBytes")),
    (env.value rows).tdiv (if multicast then env.value "kNumMulticast" else 1), env.value depth⟩

/-- The map of `D`: boxes of a tile's columns by at most 128 rows, or 16 where the operands are swapped. -/
abbrev sm100Result (env : SourceEnv) (sizes : List ℤ) (tolerance : Option Tolerance := none) : Storage :=
  mapStorage (env.value "kSwizzleCDMode")
    ((env.value "kSwizzleCDMode").tdiv (env.value "tensor_map_cd.elementBytes")) (env.value "BLOCK_N")
    (if env.value "kSwapAB" ≠ 0 then 16 else min (env.value "BLOCK_M") 128) sizes tolerance

/-- The componentwise error of a GEMM into FP32 or BF16, the root of the format's precision. -/
def sm100Tolerance (accumulate : Bool) : Tolerance :=
  .scaled (if accumulate then 345 / 1000000 else 88 / 1000) (1 / 2 ^ 126)

/-- The shapes of the inputs of the layout of each kind of GEMM in order, its scalars, its conditions
and the grid and block sizes included. -/
def sm100Bf16Inputs (t : GemmType) (M N K G : ℕ) (Ks : Fin G → ℕ) : List Spec.Shape :=
  [aShape t M K G Ks, bShape t N K G Ks] ++ groupShapes t M G ++ [dims [t.dGroups G, M, N]] ++
  scalars 8 ++ [dims [3], dims [3], dims [3]] ++ scalars 1

/-- The kinds of GEMM with a layout, their places and the epilogue's argument. -/
abbrev Sm100Bf16Layout (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] (t : GemmType)
    (M N K G : ℕ) (Ks : Fin G → ℕ) (accumulate : Bool)
    (layout : Shared.LayoutOf (sm100_bf16_gemm.sm100_bf16_gemm_impl_spec (𝕜 := 𝕜) t M N K G Ks accumulate)) : Prop :=
  let spec := sm100_bf16_gemm.sm100_bf16_gemm_impl_spec (𝕜 := 𝕜) t M N K G Ks accumulate
  Shaped layout (sm100Bf16Inputs t M N K G Ks) [dims [t.dGroups G, M, N]] ∧
    ∀ (env : SourceEnv) (d) (input),
    let after := spec.f_machine d input
    GemmArguments layout env d input t.code M N K G ∧
    Passes layout d input "kWithAccumulation" accumulate ∧
    Passes layout d input "epilogue_operator_t" input.epilogue.className ∧
    Passes layout d input "epilogue_operator.alpha" input.epilogue.alpha ∧
    OperandsRead layout env d input (some "kMajorA") (if t = .mGroupedMasked then none else some "kMajorB")
      (sm100Map env "tensor_map_a" "kSwizzleAMode" "BLOCK_M" "BLOCK_K_" (env.value "kIsMulticastOnA" ≠ 0))
      (sm100Map env "tensor_map_b" "kSwizzleBMode" "BLOCK_N" "BLOCK_K_" (env.value "kIsMulticastOnA" = 0))
      t input.problem ∧
    ResultInPlace layout env d input ⟨d, input, after, ()⟩ "tensor_map_cd"
      (fun g m n => resultPlace env true "tensor_map_cd" t M g m n)
      (sm100Result env (resultSizes true t M N G))
      (sm100Result env (resultSizes true t M N G) (some (sm100Tolerance accumulate))) d after
      (some (resultMagnitude accumulate true |input.epilogue.alpha| t input.problem d))

def Sm100Bf16LayoutExpected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] (t : GemmType)
    (M N K G : ℕ) (Ks : Fin G → ℕ) (accumulate : Bool),
    let spec := sm100_bf16_gemm.sm100_bf16_gemm_impl_spec (𝕜 := 𝕜) t M N K G Ks accumulate
    (spec.Layout.isSome ↔ accumulate = true → t = .normal ∨ t = .kGroupedContiguous ∨ t = .batched) ∧
    ∀ layout, spec.Layout = some layout → Sm100Bf16Layout 𝕜 t M N K G Ks accumulate layout

/-! ### Groups given by their end offsets -/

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

/-- Every group starts before its end, inside the tensor, and `D` is not FP8. The columns' groups start at
multiples of 128 and more, and `D` is not rounded where it is added to. -/
def PsumPreExpected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] (M N K G : ℕ),
    (∀ (d) (input), (sm100_bf16_gemm.sm100_bf16_gemm_mgrouped_psum_spec (𝕜 := 𝕜) M N K G).Pre d input ↔
      0 < input.block_m ∧ input.epilogue ≠ .quantizeToFP8 ∧
      (∀ g : Fin G, psumStart input.grouped_layout input.block_m g ≤ input.grouped_layout g ∧
        input.grouped_layout g ≤ M) ∧
      (∀ m k, |input.a m k| ≤ 6) ∧ ∀ g n k, |input.b g n k| ≤ 6) ∧
    ∀ (accumulate : Bool) (d) (input),
      (sm100_bf16_gemm.sm100_bf16_gemm_kgrouped_psum_spec (𝕜 := 𝕜) M N K G accumulate).Pre d input ↔
      0 < input.k_alignment ∧ input.k_alignment % 128 = 0 ∧ input.epilogue ≠ .quantizeToFP8 ∧
      (accumulate = true → input.epilogue ≠ .stochasticRoundToBF16) ∧
      (∀ g : Fin G, psumStart input.grouped_layout input.k_alignment g ≤ input.grouped_layout g ∧
        input.grouped_layout g ≤ K) ∧
      (∀ k m, |input.a k m| ≤ 6) ∧ (∀ k n, |input.b k n| ≤ 6) ∧
      (accumulate = true → ∀ g m n, |d g m n| ≤ 192)

def PsumLaunchExpected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] (M N K G : ℕ)
    (accumulate : Bool),
    let launch (env : SourceEnv) (code : ℕ) (accumulates : Bool) := env.value "kGemmType" = code ∧
      Flag (env.value "kWithAccumulation") accumulates ∧ SizesAre env M N K G ∧ Sm100Blocks env ∧
      ClusterIs env (env.value "kNumMulticast") ∧ SizesPositive env
    (∃ layout, (sm100_bf16_gemm.sm100_bf16_gemm_mgrouped_psum_spec (𝕜 := 𝕜) M N K G).Layout =
        some layout ∧ ∀ (env : SourceEnv) (d) (input), Launches layout env d input ↔
      env.value "BLOCK_M" = input.block_m ∧
      Flag (env.value "kEnsureZeroPadding") input.ensure_zero_padding ∧ launch env 5 false) ∧
    ∃ layout, (sm100_bf16_gemm.sm100_bf16_gemm_kgrouped_psum_spec (𝕜 := 𝕜) M N K G accumulate).Layout =
        some layout ∧ ∀ (env : SourceEnv) (d) (input), Launches layout env d input ↔
      env.value "kKAlignment" = input.k_alignment ∧ launch env 6 accumulate

/-- The maps are those of `sm100_bf16_gemm_impl`. The tolerance is that of DeepGEMM's own test, on the whole
of `D`. -/
abbrev PsumByRowsLayout (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
    (M N K G : ℕ)
    (layout : LayoutOf (sm100_bf16_gemm.sm100_bf16_gemm_mgrouped_psum_spec (𝕜 := 𝕜) M N K G)) : Prop :=
  let spec := sm100_bf16_gemm.sm100_bf16_gemm_mgrouped_psum_spec (𝕜 := 𝕜) M N K G
  let mapA (env : SourceEnv) :=
    sm100Map env "tensor_map_a" "kSwizzleAMode" "BLOCK_M" "BLOCK_K_" (env.value "kIsMulticastOnA" ≠ 0)
  let mapB (env : SourceEnv) :=
    sm100Map env "tensor_map_b" "kSwizzleBMode" "BLOCK_N" "BLOCK_K_" (env.value "kIsMulticastOnA" = 0)
  let result (env : SourceEnv) (t : GemmType) (tolerance : Option Tolerance) :=
    sm100Result env (resultSizes true t M N G) tolerance
  Shaped layout ([dims [M, K], dims [G, N, K], dims [G]] ++ scalars 2 ++ [dims [1, M, N]] ++ scalars 8 ++
      [dims [3], dims [3], dims [3]] ++ scalars 1) [dims [1, M, N]] ∧
    ∀ (env : SourceEnv) (d) (input),
      let after := spec.f_machine d input
      GemmArguments layout env d input 5 M N K G ∧ Passes layout d input "kWithAccumulation" false ∧
      Passes layout d input "epilogue_operator_t" input.epilogue.className ∧
      Passes layout d input "epilogue_operator.alpha" input.epilogue.alpha ∧
      Passes layout d input "BLOCK_M" input.block_m ∧
      Passes layout d input "kEnsureZeroPadding" input.ensure_zero_padding ∧
      (∀ (m : Fin M) (k : Fin K),
        Reads layout env d input [m, k] (input.a m k) (env.value "tensor_map_a")
          (matrixPlace env none "tensor_map_a" m k) ((mapA env).storage env none M K 1)) ∧
      (∀ (g : Fin G) (n : Fin N) (k : Fin K),
        Reads layout env d input [g, n, k] (input.b g n k) (env.value "tensor_map_b")
          (groupedPlace env (some "kMajorB") "tensor_map_b" N K g n k)
          ((mapB env).storage env (some "kMajorB") N K G)) ∧
      (∀ g : Fin G,
        Reads layout env d input [g] (input.grouped_layout g) (env.value "grouped_layout") g) ∧
      ResultInPlace layout env d input ⟨d, input, after, ()⟩ "tensor_map_cd"
        (fun g m n => resultPlace env true "tensor_map_cd" .mGroupedContiguous M g m n)
        (result env .mGroupedContiguous none) (result env .mGroupedContiguous (some (.calcDiff 1e-5))) d
        after none

abbrev PsumByColumnsLayout (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
    (M N K G : ℕ) (accumulate : Bool)
    (layout : LayoutOf (sm100_bf16_gemm.sm100_bf16_gemm_kgrouped_psum_spec (𝕜 := 𝕜) M N K G accumulate)) : Prop :=
  let spec := sm100_bf16_gemm.sm100_bf16_gemm_kgrouped_psum_spec (𝕜 := 𝕜) M N K G accumulate
  let mapA (env : SourceEnv) :=
    sm100Map env "tensor_map_a" "kSwizzleAMode" "BLOCK_M" "BLOCK_K_" (env.value "kIsMulticastOnA" ≠ 0)
  let mapB (env : SourceEnv) :=
    sm100Map env "tensor_map_b" "kSwizzleBMode" "BLOCK_N" "BLOCK_K_" (env.value "kIsMulticastOnA" = 0)
  let result (env : SourceEnv) (t : GemmType) (tolerance : Option Tolerance) :=
    sm100Result env (resultSizes true t M N G) tolerance
  Shaped layout ([dims [K, M], dims [K, N], dims [G]] ++ scalars 1 ++ [dims [G, M, N]] ++ scalars 8 ++
      [dims [3], dims [3], dims [3]] ++ scalars 1) [dims [G, M, N]] ∧
    ∀ (env : SourceEnv) (d) (input),
      let after := spec.f_machine d input
      GemmArguments layout env d input 6 M N K G ∧
      Passes layout d input "kWithAccumulation" accumulate ∧
      Passes layout d input "epilogue_operator_t" input.epilogue.className ∧
      Passes layout d input "epilogue_operator.alpha" input.epilogue.alpha ∧
      Passes layout d input "kKAlignment" input.k_alignment ∧
      (∀ (m : Fin M) (k : Fin K),
        Reads layout env d input [k, m] (input.a k m) (env.value "tensor_map_a")
          (m + k * mapStride env "tensor_map_a" 1)
          (mapStorage (mapA env).swizzle (mapA env).atom (mapA env).rows (mapA env).depth [M, K])) ∧
      (∀ (n : Fin N) (k : Fin K),
        Reads layout env d input [k, n] (input.b k n) (env.value "tensor_map_b")
          (n + k * mapStride env "tensor_map_b" 1)
          (mapStorage (mapB env).swizzle (mapB env).atom (mapB env).rows (mapB env).depth [N, K])) ∧
      (∀ g : Fin G,
        Reads layout env d input [g] (input.grouped_layout g) (env.value "grouped_layout") g) ∧
      ResultInPlace layout env d input ⟨d, input, after, ()⟩ "tensor_map_cd"
        (fun g m n => resultPlace env true "tensor_map_cd" .kGroupedContiguous M g m n)
        (result env .kGroupedContiguous none) (result env .kGroupedContiguous (some (.calcDiff 1e-5))) d
        after none

def PsumLayoutExpected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] (M N K G : ℕ)
    (accumulate : Bool),
    (∃ layout, (sm100_bf16_gemm.sm100_bf16_gemm_mgrouped_psum_spec (𝕜 := 𝕜) M N K G).Layout =
        some layout ∧ PsumByRowsLayout 𝕜 M N K G layout) ∧
    ∃ layout, (sm100_bf16_gemm.sm100_bf16_gemm_kgrouped_psum_spec (𝕜 := 𝕜) M N K G accumulate).Layout =
        some layout ∧ PsumByColumnsLayout 𝕜 M N K G accumulate layout

/-! ### `sm100_fp8_fp4_gemm_1d1d_impl` -/

/-- The words of four scales, each for `size` columns, of the groups before `g`. Each group's columns
are rounded up to `alignment`. -/
def scaleWordsBefore {G : ℕ} (Ks : Fin G → ℕ) (alignment size g : ℕ) : ℕ :=
  ∑ j : Fin G, if (j : ℕ) < g then blocksFor (roundUp (Ks j) alignment) (4 * size) else 0

/-- The scale of column `k` in a row of words: the byte `k / size` counted from the low end of word
`first`, as the power of two with exponent bias 127. -/
def packedScale (𝕜 : Type) [Field 𝕜] (words : ℕ → ℕ) (size first k : ℕ) : 𝕜 :=
  2 ^ (((words (first + k / (4 * size)) >>> (8 * (k / size % 4))) % 256 : ℕ) - 127 : ℤ)

/-- Each code times its scale. The scale words of a k-grouped GEMM's groups follow each other in one layer. -/
def sm100Fp8Operands {𝕜 : Type} [Field 𝕜] {M N K G : ℕ} {Ks : Fin G → ℕ} {GA GB KA : ℕ} (t : GemmType)
    (input : sm100_fp8_fp4_gemm_1d1d.Fp8Fp4In 𝕜 M N K G Ks t GA GB KA) : GemmIn 𝕜 M N K G Ks t :=
  let first (size g : ℕ) := if t = .kGroupedContiguous then scaleWordsBefore Ks KA size g else 0
  let layer (g : ℕ) := if t = .kGroupedContiguous then 0 else g
  withScales (fun g m k => packedScale 𝕜 (entry₃ input.sfa (layer g) m) GA (first GA g) k)
    (fun g n k => packedScale 𝕜 (entry₃ input.sfb (layer g) n) GB (first GB g) k) t input.codes.problem

/-- Codes times their scales, through the epilogue, are added to `D` or stored, with padding filled as
for bf16. -/
def Sm100Fp8Expected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] (t : GemmType)
    (M N K G : ℕ) (Ks : Fin G → ℕ) (GA GB KA : ℕ) (accumulate : Bool) (d) (input),
    GemmResult accumulate true input.codes.epilogue.alpha t (sm100Fp8Operands t input) d
      ((sm100_fp8_fp4_gemm_1d1d.sm100_fp8_fp4_gemm_1d1d_impl_spec (𝕜 := 𝕜) t M N K G Ks GA GB KA
        accumulate).f_machine d input)

/-- Every row, rounded up to 4, has a word for each four scales. A k-grouped GEMM's groups are in one
layer, and so is every tensor that the groups share. -/
def Sm100Fp8ScalesExpected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] (t : GemmType) (M N K G : ℕ) (Ks : Fin G → ℕ) (GA GB KA : ℕ)
    (input : sm100_fp8_fp4_gemm_1d1d.Fp8Fp4In 𝕜 M N K G Ks t GA GB KA),
    let words (size : ℕ) :=
      if t = .kGroupedContiguous then scaleWordsBefore Ks KA size G else blocksFor K (4 * size)
    HasSizes₃ input.sfa (if t = .mGroupedMasked ∨ t = .batched then G else 1) (roundUp M 4) (words GA) ∧
      HasSizes₃ input.sfb (if t = .normal ∨ t = .kGroupedContiguous then 1 else G) (roundUp N 4) (words GB)

/-- Each of the four scales of a word is at most `2 ^ (121 - 127)`. -/
def ScaleBytesFit {a b c : ℕ} (words : Fin a → Fin b → Fin c → ℕ) : Prop :=
  ∀ g row word (byte : Fin 4), words g row word / 256 ^ (byte : ℕ) % 256 ≤ 121

/-- The products of codes and scales are within six standard deviations and the codes within the largest
fp8 number. Only a batched GEMM with whole blocks of 128 columns is quantized, and `D` is only scaled where
it is added to. -/
def Sm100Fp8PreExpected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] (t : GemmType)
    (M N K G : ℕ) (Ks : Fin G → ℕ) (GA GB KA : ℕ) (accumulate : Bool) (d) (input),
    (sm100_fp8_fp4_gemm_1d1d.sm100_fp8_fp4_gemm_1d1d_impl_spec (𝕜 := 𝕜) t M N K G Ks GA GB KA
        accumulate).Pre d input ↔
      (accumulate = true → t = .normal ∨ t = .kGroupedContiguous ∨ t = .batched) ∧
      GemmIn.Valid t input.codes.problem ∧
      (if accumulate then input.codes.epilogue = .identity ∨ ∃ alpha, input.codes.epilogue = .scaleByAlpha alpha
        else input.codes.epilogue = .quantizeToFP8 → t = .batched ∧ N % 128 = 0) ∧
      EachEntry (fun x => |x| ≤ 6) t (sm100Fp8Operands t input) ∧
      (accumulate = true → ∀ g m n, |d g m n| ≤ 192) ∧
      EachEntry (fun x => |x| ≤ 448) t input.codes.problem ∧ ScaleBytesFit input.sfa ∧
      ScaleBytesFit input.sfb

/-- As for bf16, with the columns of a scale and the alignment of a k-grouped GEMM's groups. The layout
has no condition on the cluster. -/
def Sm100Fp8LaunchExpected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] (t : GemmType)
    (M N K G : ℕ) (Ks : Fin G → ℕ) (GA GB KA : ℕ) (accumulate : Bool) (layout),
    (sm100_fp8_fp4_gemm_1d1d.sm100_fp8_fp4_gemm_1d1d_impl_spec (𝕜 := 𝕜) t M N K G Ks GA GB KA
        accumulate).Layout = some layout →
    ∀ (env : SourceEnv) (d) (input), Launches layout env d input ↔
      KindArguments env t input.codes.problem ∧ env.value "kGemmType" = t.code ∧
      Flag (env.value "kWithAccumulation") accumulate ∧ SizesAre env M N K G ∧
      env.value "kGranKA" = GA ∧ env.value "kGranKB" = GB ∧ env.value "kKAlignment" = KA ∧
      Sm100Blocks env ∧ SizesPositive env

/-- The map of the scale words of an operand: boxes of a tile's rows, rounded up to 128, by a word for each
128 columns. The rows of the map are rounded up to 4 words, which are 16 bytes. -/
def wordStorage (env : SourceEnv) (box : String) (rows words : ℤ) : Storage where
  box := some [Shared.roundUp (env.value box) 128, (env.value "BLOCK_K").tdiv 128]
  swizzle := some 0
  extent := some [Shared.roundUp rows 4, words]

/-- No argument of the kernel is the epilogue's multiplier. -/
def AlphaUnbound {State In Out : Type} (layout : Spec.Layout State In Out) : Prop :=
  ∀ view ∈ layout.inputs,
    entryAt? view.shape view.var [] ≠ some (.var "epilogue_operator.alpha")

/-- The shapes of the inputs of the layout of each kind of GEMM in order, its scalars, its conditions
and the grid and block sizes included. -/
def sm100Fp8Inputs (t : GemmType) (M N K G : ℕ) (Ks : Fin G → ℕ) (GA GB KA : ℕ) : List Spec.Shape :=
  let words (size : ℕ) :=
    if t = .kGroupedContiguous then scaleWordsBefore Ks KA size G else blocksFor K (4 * size)
  [aShape t M K G Ks, dims [if t = .mGroupedMasked ∨ t = .batched then G else 1, roundUp M 4, words GA],
    bShape t N K G Ks,
    dims [if t = .normal ∨ t = .kGroupedContiguous then 1 else G, roundUp N 4, words GB]] ++
  groupShapes t M G ++ [dims [t.dGroups G, M, N]] ++ scalars 10 ++ [dims [3], dims [3]] ++ scalars 1

/-- The rows of scale words are contiguous. The groups of a masked or batched GEMM, and those of `b` in
a contiguous m-grouped one, follow each other along `K`. The layout names the epilogue but leaves its
multiplier without an argument. -/
abbrev Sm100Fp8Layout (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] (t : GemmType)
    (M N K G : ℕ) (Ks : Fin G → ℕ) (GA GB KA : ℕ) (accumulate : Bool)
    (layout : Shared.LayoutOf (sm100_fp8_fp4_gemm_1d1d.sm100_fp8_fp4_gemm_1d1d_impl_spec (𝕜 := 𝕜) t M N K G Ks GA GB KA
      accumulate)) : Prop :=
  let spec := sm100_fp8_fp4_gemm_1d1d.sm100_fp8_fp4_gemm_1d1d_impl_spec (𝕜 := 𝕜) t M N K G Ks GA GB KA
      accumulate
  Shaped layout (sm100Fp8Inputs t M N K G Ks GA GB KA) [dims [t.dGroups G, M, N]] ∧
    ∀ (env : SourceEnv) (d) (input),
    let after := spec.f_machine d input
    let words (size : String) : ℤ := (K + 4 * env.value size - 1).tdiv (4 * env.value size)
    GemmArguments layout env d input t.code M N K G ∧
    Passes layout d input "kWithAccumulation" accumulate ∧
    Passes layout d input "epilogue_operator_t" input.codes.epilogue.className ∧
    Passes layout d input "kGranKA" GA ∧ Passes layout d input "kGranKB" GB ∧
    Passes layout d input "kKAlignment" KA ∧
    OperandsRead layout env d input (some "kMajorA") (some "kMajorB")
      (sm100Map env "tensor_map_a" "kSwizzleAMode" "BLOCK_M" "BLOCK_K" (env.value "kIsMulticastOnA" ≠ 0))
      (sm100Map env "tensor_map_b" "kSwizzleBMode" "BLOCK_N" "BLOCK_K" (env.value "kIsMulticastOnA" = 0))
      t input.codes.problem ∧
    (∀ g m word, Reads layout env d input [g.val, m.val, word.val] (input.sfa g m word)
      (env.value "tensor_map_sfa") (m + (if t = .mGroupedMasked ∨ t = .batched then
        (g : ℤ) * words "kGranKA" + word else (word : ℤ)) * mapStride env "tensor_map_sfa" 1)
      (wordStorage env "BLOCK_M" M (if t = .kGroupedContiguous then (scaleWordsBefore Ks KA GA G : ℤ)
        else if t = .mGroupedMasked ∨ t = .batched then words "kGranKA" * G else words "kGranKA"))) ∧
    (∀ g n word, Reads layout env d input [g.val, n.val, word.val] (input.sfb g n word)
      (env.value "tensor_map_sfb") (n + (if t = .normal ∨ t = .kGroupedContiguous then (word : ℤ)
        else (g : ℤ) * words "kGranKB" + word) * mapStride env "tensor_map_sfb" 1)
      (wordStorage env "BLOCK_N" N (if t = .kGroupedContiguous then (scaleWordsBefore Ks KA GB G : ℤ)
        else if t = .normal then words "kGranKB" else words "kGranKB" * G))) ∧
    AlphaUnbound layout ∧
    ResultInPlace layout env d input ⟨d, input, after, ()⟩ "tensor_map_cd"
      (fun g m n => resultPlace env true "tensor_map_cd" t M g m n)
      (sm100Result env (resultSizes true t M N G))
      (sm100Result env (resultSizes true t M N G) (some (sm100Tolerance accumulate))) d after
      (some (resultMagnitude accumulate true |input.codes.epilogue.alpha| t (sm100Fp8Operands t input)
        d))

def Sm100Fp8LayoutExpected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] (t : GemmType)
    (M N K G : ℕ) (Ks : Fin G → ℕ) (GA GB KA : ℕ) (accumulate : Bool),
    let spec := sm100_fp8_fp4_gemm_1d1d.sm100_fp8_fp4_gemm_1d1d_impl_spec (𝕜 := 𝕜) t M N K G Ks GA GB KA
      accumulate
    (spec.Layout.isSome ↔ accumulate = true → t = .normal ∨ t = .kGroupedContiguous ∨ t = .batched) ∧
    ∀ layout, spec.Layout = some layout → Sm100Fp8Layout 𝕜 t M N K G Ks GA GB KA accumulate layout

end AMDGPU.Shared.Gemm
