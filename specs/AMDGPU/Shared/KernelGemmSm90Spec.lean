import AMDGPU.Shared.KernelGemmImplSpec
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

/-- The operands are within six standard deviations, and the old `D` within 32 times that where it is
added to. An m-grouped GEMM does not accumulate. -/
def Sm90Bf16PreExpected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] (t : GemmType) (M N K G : ℕ) (Ks : Fin G → ℕ)
    (accumulate : Bool) (d) (input),
    (sm90_bf16_gemm.sm90_bf16_gemm_impl_spec (𝕜 := 𝕜) t M N K G Ks accumulate).Pre d input ↔
      (accumulate = true → t = .normal ∨ t = .kGroupedContiguous ∨ t = .batched) ∧
      GemmIn.Valid t input ∧ EachEntry (fun x => |x| ≤ 6) t input ∧
      (accumulate = true → ∀ g m n, |d g m n| ≤ 192)

/-- One block for each processor, of the threads that move data and those that multiply. -/
def Sm90Blocks (env : SourceEnv) : Prop :=
  GridIs env (env.value "kNumSMs") 1 1 ∧
    BlockIs env (env.value "kNumTMAThreads" + env.value "kNumMathThreads")

def Sm90Bf16LaunchExpected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] (t : GemmType) (M N K G : ℕ) (Ks : Fin G → ℕ)
    (accumulate : Bool) (layout),
    (sm90_bf16_gemm.sm90_bf16_gemm_impl_spec (𝕜 := 𝕜) t M N K G Ks accumulate).Layout = some layout →
    ∀ (env : SourceEnv) (d) (input), Launches layout env d input ↔
      KindArguments env t input ∧ env.value "kGemmType" = t.code ∧
      Flag (env.value "kWithAccumulation") accumulate ∧ SizesAre env M N K G ∧ Sm90Blocks env ∧
      SizesPositive env

/-- The map of a bf16 operand: boxes of one tile. -/
@[simp] def sm90Map (env : SourceEnv) (name swizzle rows : String) : OperandMap :=
  ⟨name, env.value swizzle, (env.value swizzle).tdiv 2, env.value rows, env.value "BLOCK_K_"⟩

/-- The componentwise error of a GEMM into FP32 or BF16, the root of the format's precision. -/
def gemmTolerance (accumulate : Bool) : Tolerance :=
  .scaled (if accumulate then 345 / 1000000 else 88 / 1000) (1 / 2 ^ 126)

/-- The shapes of the inputs of the layout of each kind of GEMM in order, its scalars, its conditions
and the grid and block sizes included. -/
def sm90Bf16Inputs (t : GemmType) (M N K G : ℕ) (Ks : Fin G → ℕ) : List Spec.Shape :=
  [aShape t M K G Ks, bShape t N K G Ks] ++ groupShapes t M G ++ [dims [t.dGroups G, M, N]] ++
  scalars 6 ++ [dims [3], dims [3]] ++ scalars (if t = .kGroupedContiguous then 3 else 1)

/-- The kinds of GEMM with a layout, and their places. -/
abbrev Sm90Bf16Layout (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] (t : GemmType) (M N K G : ℕ) (Ks : Fin G → ℕ)
    (accumulate : Bool)
    (layout : Shared.LayoutOf (sm90_bf16_gemm.sm90_bf16_gemm_impl_spec (𝕜 := 𝕜) t M N K G Ks accumulate)) : Prop :=
  let spec := sm90_bf16_gemm.sm90_bf16_gemm_impl_spec (𝕜 := 𝕜) t M N K G Ks accumulate
  Shaped layout (sm90Bf16Inputs t M N K G Ks) [dims [t.dGroups G, M, N]] ∧
    ∀ (env : SourceEnv) (d) (input),
    let after := spec.f_machine d input
    GemmArguments layout env d input t.code M N K G ∧
    Passes layout d input "kWithAccumulation" accumulate ∧
    OperandsRead layout env d input (some "kMajorA") (if t = .mGroupedMasked then none else some "kMajorB")
      (sm90Map env "tensor_map_a" "kSwizzleAMode" "BLOCK_M")
      (sm90Map env "tensor_map_b" "kSwizzleBMode" "BLOCK_N") t input ∧
    (t = .kGroupedContiguous →
      Maps layout env (env.value "tensor_map_a") (mapStorage (env.value "kSwizzleAMode")
        ((env.value "kSwizzleAMode").tdiv 2) (env.value "BLOCK_M") (env.value "BLOCK_K_") [M, K]) ∧
      Maps layout env (env.value "tensor_map_b") (mapStorage (env.value "kSwizzleBMode")
        ((env.value "kSwizzleBMode").tdiv 2) (env.value "BLOCK_N") (env.value "BLOCK_K_") [N, K])) ∧
    ResultInPlace layout env d input ⟨d, input, after, ()⟩ "tensor_map_cd"
      (fun g m n => resultPlace env false "tensor_map_cd" t M g m n)
      (mapStorage (env.value "kSwizzleDMode") ((env.value "kSwizzleDMode").tdiv 2)
        (env.value "BLOCK_N") (env.value "BLOCK_M") (resultSizes false t M N G))
      { tolerance := some (gemmTolerance accumulate) } d after
      (some (resultMagnitude accumulate true 1 t input d))

def Sm90Bf16LayoutExpected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] (t : GemmType) (M N K G : ℕ) (Ks : Fin G → ℕ)
    (accumulate : Bool),
    let spec := sm90_bf16_gemm.sm90_bf16_gemm_impl_spec (𝕜 := 𝕜) t M N K G Ks accumulate
    (spec.Layout.isSome ↔ t = .normal ∨ t = .kGroupedContiguous ∨
      accumulate = false ∧ (t = .mGroupedContiguous ∨ t = .mGroupedMasked)) ∧
    ∀ layout, spec.Layout = some layout → Sm90Bf16Layout 𝕜 t M N K G Ks accumulate layout

/-! ### `sm90_fp8_gemm_1d1d_impl` -/

/-- Each code times the scale of its row and its 128 columns. Column `k` of a k-grouped GEMM's group has the
scale of its place among all groups. -/
def sm90Fp81d1dOperands {𝕜 : Type} [Field 𝕜] {M N K G : ℕ} {Ks : Fin G → ℕ} (t : GemmType)
    (input : sm90_fp8_gemm_1d1d.Fp8In 𝕜 M N K G Ks t) : GemmIn 𝕜 M N K G Ks t :=
  let place (g k : ℕ) :=
    (if inside : t = .kGroupedContiguous ∧ g < G then kStart Ks ⟨g, inside.2⟩ else 0) + k
  withScales (fun g m k => entry₂ input.sfa m (place g k / 128))
    (fun g n k => entry₂ input.sfb n (place g k / 128)) t input.codes

/-- The kernel always adds to `D`. -/
def Sm90Fp81d1dExpected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] (t : GemmType) (M N K G : ℕ) (Ks : Fin G → ℕ) (d) (input),
    t = .normal ∨ t = .kGroupedContiguous →
    GemmResult true false 1 t (sm90Fp81d1dOperands t input) d
      ((sm90_fp8_gemm_1d1d.sm90_fp8_gemm_1d1d_impl_spec (𝕜 := 𝕜) t M N K G Ks).f_machine d input)

/-- Every row has a scale for each 128 columns, and the rows are rounded up to 4. -/
def Sm90Fp81d1dScalesExpected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] (t : GemmType) (M N K G : ℕ) (Ks : Fin G → ℕ)
    (input : sm90_fp8_gemm_1d1d.Fp8In 𝕜 M N K G Ks t),
    HasSizes₂ input.sfa (roundUp M 4) (blocksFor K 128) ∧
      HasSizes₂ input.sfb (roundUp N 4) (blocksFor K 128)

/-- The products of codes and scales are within six standard deviations, the codes within the largest
fp8 number, and the scales within the quotient. -/
def Sm90Fp81d1dPreExpected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] (t : GemmType) (M N K G : ℕ) (Ks : Fin G → ℕ) (d) (input),
    (sm90_fp8_gemm_1d1d.sm90_fp8_gemm_1d1d_impl_spec (𝕜 := 𝕜) t M N K G Ks).Pre d input ↔
      (t = .normal ∨ t = .kGroupedContiguous) ∧ GemmIn.Valid t input.codes ∧
      EachEntry (fun x => |x| ≤ 6) t (sm90Fp81d1dOperands t input) ∧ (∀ g m n, |d g m n| ≤ 192) ∧
      EachEntry (fun x => |x| ≤ 448) t input.codes ∧
      (∀ m block, |input.sfa m block| ≤ 6 / 448) ∧ ∀ n block, |input.sfb n block| ≤ 6 / 448

/-- The groups of a k-grouped GEMM are whole blocks of 128 columns. -/
def Sm90Fp81d1dLaunchExpected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] (t : GemmType) (M N K G : ℕ) (Ks : Fin G → ℕ) (layout),
    (sm90_fp8_gemm_1d1d.sm90_fp8_gemm_1d1d_impl_spec (𝕜 := 𝕜) t M N K G Ks).Layout = some layout →
    ∀ (env : SourceEnv) (d) (input), Launches layout env d input ↔
      KindArguments env t input.codes ∧
      (t = .kGroupedContiguous →
        ∀ g : Fin G, (env.array "grouped_layout" g).tmod (env.value "BLOCK_K") = 0) ∧
      env.value "kGemmType" = t.code ∧ SizesAre env M N K G ∧ Sm90Blocks env ∧
      (t = .normal → SizesPositive env)

/-- The map of an fp8 operand: a swizzle of as many bytes as elements. -/
@[simp] def sm90Fp8Map (env : SourceEnv) (name swizzle rows : String) : OperandMap :=
  ⟨name, env.value swizzle, env.value swizzle, env.value rows, env.value "BLOCK_K"⟩

/-- The map of the scales of `rows` rows: boxes of a tile's rows and one block of columns. The rows
are rounded up to 4 scales, which are 16 bytes. -/
def scaleStorage (env : SourceEnv) (box : String) (rows blocks : ℤ) : Storage where
  box := some [env.value box, 1]
  swizzle := some 0
  extent := some [Shared.roundUp rows 4, blocks]

/-- The shapes of the inputs of the layout of each kind of GEMM in order, its scalars, its conditions
and the grid and block sizes included. -/
def sm90Fp81d1dInputs (t : GemmType) (M N K G : ℕ) (Ks : Fin G → ℕ) : List Spec.Shape :=
  [aShape t M K G Ks, dims [roundUp M 4, blocksFor K 128], bShape t N K G Ks,
    dims [roundUp N 4, blocksFor K 128]] ++
  (if t = .kGroupedContiguous then [dims [G], dims [G]] else []) ++ [dims [t.dGroups G, M, N]] ++
  scalars 5 ++ [dims [3], dims [3]] ++ scalars (if t = .kGroupedContiguous then 0 else 1)

/-- The codes of a normal GEMM are read through maps, those of a k-grouped one from memory, each group
a row-major block after the groups before it. The scales have their rows contiguous. -/
abbrev Sm90Fp81d1dLayout (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] (t : GemmType) (M N K G : ℕ) (Ks : Fin G → ℕ)
    (layout : Shared.LayoutOf (sm90_fp8_gemm_1d1d.sm90_fp8_gemm_1d1d_impl_spec (𝕜 := 𝕜) t M N K G Ks)) : Prop :=
  let spec := sm90_fp8_gemm_1d1d.sm90_fp8_gemm_1d1d_impl_spec (𝕜 := 𝕜) t M N K G Ks
  Shaped layout (sm90Fp81d1dInputs t M N K G Ks) [dims [t.dGroups G, M, N]] ∧
    ∀ (env : SourceEnv) (d) (input),
    let after := spec.f_machine d input
    GemmArguments layout env d input t.code M N K G ∧
    (match t, input.codes with
      | .normal, codes => OperandsRead (Ks := Ks) layout env d input none none
          (sm90Fp8Map env "tensor_map_a_base" "kSwizzleAMode" "BLOCK_M")
          (sm90Fp8Map env "tensor_map_b_base" "kSwizzleBMode" "BLOCK_N") .normal codes
      | .kGroupedContiguous, codes =>
          (∀ (g : Fin G) (m : Fin M) (k : Fin (Ks g)),
            Reads layout env d input [g, k, m] (codes.a g k m) (env.value "gmem_a_ptr")
              (kStart Ks g * gemmSize env "SHAPE_M" "shape_m" + m * Ks g + k)) ∧
          (∀ (g : Fin G) (n : Fin N) (k : Fin (Ks g)),
            Reads layout env d input [g, k, n] (codes.b g k n) (env.value "gmem_b_ptr")
              (kStart Ks g * gemmSize env "SHAPE_N" "shape_n" + n * Ks g + k)) ∧
          ∀ g : Fin G, Derives layout env d input [g] (Ks g) (env.array "grouped_layout" g)
      | _, _ => False) ∧
    (∀ m block, Reads layout env d input [m.val, block.val] (input.sfa m block)
      (env.value "tensor_map_sfa") (m + block * mapStride env "tensor_map_sfa" 1)
      (scaleStorage env "BLOCK_M" M (tileCount K (env.value "BLOCK_K")))) ∧
    (∀ n block, Reads layout env d input [n.val, block.val] (input.sfb n block)
      (env.value "tensor_map_sfb") (n + block * mapStride env "tensor_map_sfb" 1)
      (scaleStorage env "BLOCK_N" N (tileCount K (env.value "BLOCK_K")))) ∧
    ResultInPlace layout env d input ⟨d, input, after, ()⟩ "tensor_map_cd"
      (fun g m n => resultPlace env false "tensor_map_cd" t M g m n)
      { box := some [env.value "BLOCK_N", 64], swizzle := some 0,
        extent := some (resultSizes false t M N G) }
      { tolerance := some (.scaled (2 / 100) (2 / 1000)) } d after
      (some (resultMagnitude true false 1 t (sm90Fp81d1dOperands t input) d))

def Sm90Fp81d1dLayoutExpected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] (t : GemmType) (M N K G : ℕ) (Ks : Fin G → ℕ),
    let spec := sm90_fp8_gemm_1d1d.sm90_fp8_gemm_1d1d_impl_spec (𝕜 := 𝕜) t M N K G Ks
    (spec.Layout.isSome ↔ t = .normal ∨ t = .kGroupedContiguous) ∧
    ∀ layout, spec.Layout = some layout → Sm90Fp81d1dLayout 𝕜 t M N K G Ks layout

/-! ### `sm90_fp8_gemm_1d2d_impl` -/

/-- Each code times its scale: `a`'s of its row and 128 columns, `b`'s of its 128 rows and 128 columns. -/
def sm90Fp81d2dOperands {𝕜 : Type} [Field 𝕜] {M N K G : ℕ} (t : GemmType)
    (input : sm90_fp8_gemm_1d2d.Fp8In 𝕜 M N K G t) : GemmIn 𝕜 M N K G (fun _ => 0) t :=
  withScales (fun g m k => entry₃ input.sfa g m (k / 128))
    (fun g n k => entry₃ input.sfb g (n / 128) (k / 128)) t input.codes

/-- The kernel stores the product and keeps `D` in every row it does not write, padding included. -/
def Sm90Fp81d2dExpected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] (t : GemmType) (M N K G : ℕ) (d) (input),
    t ≠ .kGroupedContiguous →
    GemmResult false false 1 t (sm90Fp81d2dOperands t input) d
      ((sm90_fp8_gemm_1d2d.sm90_fp8_gemm_1d2d_impl_spec (𝕜 := 𝕜) t M N K G).f_machine d input)

/-- Every row of `A`, rounded up to 4, has a scale for each 128 columns, for each group unless the
groups share `A`. `B` has one for each block of 128 rows and 128 columns of a group. -/
def Sm90Fp81d2dScalesExpected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] (t : GemmType) (M N K G : ℕ)
    (input : sm90_fp8_gemm_1d2d.Fp8In 𝕜 M N K G t),
    HasSizes₃ input.sfa (if t = .normal ∨ t = .mGroupedContiguous then 1 else G) (roundUp M 4)
        (blocksFor K 128) ∧
      HasSizes₃ input.sfb (if t = .normal then 1 else G) (blocksFor N 128) (blocksFor K 128)

def Sm90Fp81d2dPreExpected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] (t : GemmType) (M N K G : ℕ) (d) (input),
    (sm90_fp8_gemm_1d2d.sm90_fp8_gemm_1d2d_impl_spec (𝕜 := 𝕜) t M N K G).Pre d input ↔
      t ≠ .kGroupedContiguous ∧ GemmIn.Valid t input.codes ∧
      EachEntry (fun x => |x| ≤ 6) t (sm90Fp81d2dOperands t input) ∧
      EachEntry (fun x => |x| ≤ 448) t input.codes ∧
      (∀ g m block, |input.sfa g m block| ≤ 6 / 448) ∧ ∀ g row block, |input.sfb g row block| ≤ 6 / 448

def Sm90Fp81d2dLaunchExpected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] (t : GemmType) (M N K G : ℕ) (layout),
    (sm90_fp8_gemm_1d2d.sm90_fp8_gemm_1d2d_impl_spec (𝕜 := 𝕜) t M N K G).Layout = some layout →
    ∀ (env : SourceEnv) (d) (input), Launches layout env d input ↔
      KindArguments env t input.codes ∧ env.value "kGemmType" = t.code ∧ SizesAre env M N K G ∧
      Sm90Blocks env ∧ (t = .normal ∨ t = .batched → SizesPositive env)

/-- The shapes of the inputs of the layout of each kind of GEMM in order, its scalars, its conditions
and the grid and block sizes included. -/
def sm90Fp81d2dInputs (t : GemmType) (M N K G : ℕ) : List Spec.Shape :=
  [aShape t M K G fun _ => 0,
    dims [if t = .normal ∨ t = .mGroupedContiguous then 1 else G, roundUp M 4, blocksFor K 128],
    bShape t N K G fun _ => 0, dims [if t = .normal then 1 else G, blocksFor N 128, blocksFor K 128]] ++
  groupShapes t M G ++ [dims [t.dGroups G, M, N]] ++
  scalars 5 ++ [dims [3], dims [3]] ++ scalars (if t = .normal ∨ t = .batched then 1 else 0)

/-- The scales of `a` have their rows contiguous, the groups one after another along `K`. Those of `b`
are a matrix of blocks for each group, row-major unless `kMajorSFB`. -/
abbrev Sm90Fp81d2dLayout (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] (t : GemmType) (M N K G : ℕ)
    (layout : Shared.LayoutOf (sm90_fp8_gemm_1d2d.sm90_fp8_gemm_1d2d_impl_spec (𝕜 := 𝕜) t M N K G)) : Prop :=
  let spec := sm90_fp8_gemm_1d2d.sm90_fp8_gemm_1d2d_impl_spec (𝕜 := 𝕜) t M N K G
  Shaped layout (sm90Fp81d2dInputs t M N K G) [dims [t.dGroups G, M, N]] ∧
    ∀ (env : SourceEnv) (d) (input),
    let after := spec.f_machine d input
    let blocks (size : ℕ) : ℤ := (size + env.value "BLOCK_K" - 1).tdiv (env.value "BLOCK_K")
    let map (tolerance : Option Tolerance) := mapStorage (env.value "kSwizzleDMode")
      ((env.value "kSwizzleDMode").tdiv 2) (env.value "BLOCK_N") (env.value "BLOCK_M")
      (resultSizes false t M N G) tolerance
    GemmArguments layout env d input t.code M N K G ∧
    OperandsRead layout env d input none none
      (sm90Fp8Map env "tensor_map_a" "kSwizzleAMode" "BLOCK_M")
      (sm90Fp8Map env "tensor_map_b" "kSwizzleBMode" "BLOCK_N") t input.codes ∧
    (∀ g m block, Reads layout env d input [g.val, m.val, block.val] (input.sfa g m block)
      (env.value "tensor_map_sfa") (m + (if t = .mGroupedMasked ∨ t = .batched then
        (g : ℤ) * blocks K + block else (block : ℤ)) * mapStride env "tensor_map_sfa" 1)
      (scaleStorage env "BLOCK_M" M
        (if t = .mGroupedMasked ∨ t = .batched then blocks K * G else blocks K))) ∧
    (∀ g row block, Reads layout env d input [g.val, row.val, block.val] (input.sfb g row block)
      (env.value "sfb") ((if t = .normal then 0 else (g : ℤ) * blocks N * blocks K) +
        if env.value "kMajorSFB" ≠ 0 then (row : ℤ) + (block : ℤ) * blocks N
          else (row : ℤ) * blocks K + block)) ∧
    ResultInPlace layout env d input ⟨d, input, after, ()⟩ "tensor_map_d"
      (fun g m n => resultPlace env false "tensor_map_d" t M g m n) (map none)
      (map (some (.scaled (3 / 100) (2 / 1000)))) d after
      (some (resultMagnitude false false 1 t (sm90Fp81d2dOperands t input) d))

def Sm90Fp81d2dLayoutExpected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] (t : GemmType) (M N K G : ℕ),
    let spec := sm90_fp8_gemm_1d2d.sm90_fp8_gemm_1d2d_impl_spec (𝕜 := 𝕜) t M N K G
    (spec.Layout.isSome ↔ t ≠ .kGroupedContiguous) ∧
    ∀ layout, spec.Layout = some layout → Sm90Fp81d2dLayout 𝕜 t M N K G layout

end AMDGPU.Shared.Gemm
