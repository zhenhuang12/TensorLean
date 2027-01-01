import AMDGPU.Shared.KernelGemmSpec
import AMDGPU.Shared.KernelShape

/-!
Vocabulary of the contracts of the GEMM kernels: `D` after a launch, operands stored as codes and
scales, and the places of the operands and of `D`.
-/

noncomputable section

namespace AMDGPU.Shared.Gemm

open Spec CUDA.deepgemm.src.deep_gemm.include.deep_gemm.common.types

section Values

variable {𝕜 : Type} [Field 𝕜] {M N K G : ℕ} {Ks : Fin G → ℕ}

/-- What the rows hold that no group's product goes to: the old `D`, or in the padding blocks of a
contiguous m-grouped GEMM the product with group 0, for a kernel that fills them. -/
def unwrittenRow (fillsPadding : Bool) (alpha : 𝕜) : (t : GemmType) → GemmIn 𝕜 M N K G Ks t →
    (old : Fin (t.dGroups G) → Fin M → Fin N → 𝕜) → Fin (t.dGroups G) → Fin M → Fin N → 𝕜
  | .mGroupedContiguous, p, old => fun g m n =>
    if fillsPadding then alpha * groupProduct p 0 m n else old g m n
  | .normal, _, old => old
  | .mGroupedMasked, _, old => old
  | .kGroupedContiguous, _, old => old
  | .batched, _, old => old

/-- `D` after the launch: `alpha` times the product, added to the old `D` or stored in the rows the
kernel writes. -/
def GemmResult (accumulate fillsPadding : Bool) (alpha : 𝕜) (t : GemmType) (p : GemmIn 𝕜 M N K G Ks t)
    (old after : Fin (t.dGroups G) → Fin M → Fin N → 𝕜) : Prop :=
  ∀ g m n, if accumulate then after g m n = old g m n + alpha * product t p g m n
    else (WritesRow t p g m → after g m n = alpha * product t p g m n) ∧
      (¬WritesRow t p g m → after g m n = unwrittenRow fillsPadding alpha t p old g m n)

/-- What the rounding errors of `D` are relative to: the product of the operands' magnitudes times
`factor`, and the old `D` by magnitude when it is added to. A kernel that fills the padding blocks of a
contiguous m-grouped GEMM has the magnitude of group 0 there, any other kernel `0`. -/
def resultMagnitude [LinearOrder 𝕜] (accumulate fillsPadding : Bool) (factor : 𝕜) (t : GemmType)
    (p : GemmIn 𝕜 M N K G Ks t) (old : Fin (t.dGroups G) → Fin M → Fin N → 𝕜) (g : Fin (t.dGroups G))
    (m : Fin M) (n : Fin N) : 𝕜 :=
  (if accumulate then |old g m n| else 0) + factor * match t, p, g with
    | .mGroupedContiguous, p, _ => groupProduct (magnitudes (Ks := Ks) .mGroupedContiguous p)
        (if fillsPadding ∧ rowGroup p m < 0 then 0 else rowGroup p m) m n
    | .normal, p, g => product (Ks := Ks) .normal (magnitudes (Ks := Ks) .normal p) g m n
    | .mGroupedMasked, p, g => product (Ks := Ks) .mGroupedMasked (magnitudes (Ks := Ks) .mGroupedMasked p) g m n
    | .kGroupedContiguous, p, g => product (K := K) .kGroupedContiguous (magnitudes (K := K) .kGroupedContiguous p) g m n
    | .batched, p, g => product (Ks := Ks) .batched (magnitudes (Ks := Ks) .batched p) g m n

/-- Each code times the scale of its group, row and place along `K`. -/
def withScales (scaleA scaleB : ℕ → ℕ → ℕ → 𝕜) :
    (t : GemmType) → GemmIn 𝕜 M N K G Ks t → GemmIn 𝕜 M N K G Ks t
  | .normal, p => ⟨fun m k => p.a m k * scaleA 0 m k, fun n k => p.b n k * scaleB 0 n k⟩
  | .mGroupedContiguous, p => ⟨fun m k => p.a m k * scaleA 0 m k, fun g n k => p.b g n k * scaleB g n k,
      p.grouped_layout, p.mk_alignment⟩
  | .mGroupedMasked, p => ⟨fun g m k => p.a g m k * scaleA g m k, fun g n k => p.b g n k * scaleB g n k,
      p.masked_m, p.block_m⟩
  | .kGroupedContiguous, p =>
    ⟨fun g k m => p.a g k m * scaleA g m k, fun g k n => p.b g k n * scaleB g n k⟩
  | .batched, p => ⟨fun g m k => p.a g m k * scaleA g m k, fun g n k => p.b g n k * scaleB g n k⟩

end Values

/-- Entry `(i, j)`, `0` outside the tensor. -/
def entry₂ {α : Type} [Zero α] {a b : ℕ} (x : Tensor α [a, b]) (i j : ℕ) : α :=
  if inside : i < a ∧ j < b then x ⟨i, inside.1⟩ ⟨j, inside.2⟩ else 0

/-- Entry `(i, j, k)`, `0` outside the tensor. -/
def entry₃ {α : Type} [Zero α] {a b c : ℕ} (x : Tensor α [a, b, c]) (i j k : ℕ) : α :=
  if inside : i < a then entry₂ (x ⟨i, inside⟩) j k else 0

/-- `count` rounded up to a multiple of `size`. -/
def roundUp (count size : ℕ) : ℕ := blocksFor count size * size

/-- `x` has `rows` rows of `columns` entries. -/
def HasSizes₂ {α : Type} {a b : ℕ} (_ : Tensor α [a, b]) (rows columns : ℕ) : Prop :=
  a = rows ∧ b = columns

/-- `x` has `layers` layers of `rows` rows of `columns` entries. -/
def HasSizes₃ {α : Type} {a b c : ℕ} (_ : Tensor α [a, b, c]) (layers rows columns : ℕ) : Prop :=
  a = layers ∧ b = rows ∧ c = columns

/-! ### Places -/

section Places

variable (env : SourceEnv)

/-- A size fixed at compile time when nonzero, else the kernel's argument. -/
def gemmSize (fixed argument : String) : ℤ :=
  if env.value fixed ≠ 0 then env.value fixed else env.value argument

/-- Stride `dimension` of a tensor map, in elements. -/
def mapStride (map : String) (dimension : ℤ) : ℤ := env.array (map ++ ".stride") dimension

/-- Place `(row, column)` of a matrix whose rows are contiguous, or its columns where the constant
`major` is set. -/
def matrixPlace (major : Option String) (map : String) (row column : ℤ) : ℤ :=
  match major with
  | none => row * mapStride env map 1 + column
  | some name =>
    if env.value name ≠ 0 then row + column * mapStride env map 1 else row * mapStride env map 1 + column

/-- Place `(g, row, column)` of matrices of `rows` by `columns` that follow each other in the outer
dimension of one map. -/
def groupedPlace (major : Option String) (map : String) (rows columns g row column : ℤ) : ℤ :=
  match major with
  | none => (g * rows + row) * mapStride env map 1 + column
  | some name =>
    if env.value name ≠ 0 then row + (g * columns + column) * mapStride env map 1
    else (g * rows + row) * mapStride env map 1 + column

/-- Place `(g, m, n)` of `D`. The groups of a batched GEMM are a third dimension of its map, those of
a k-grouped one too where `stacked`, else they follow each other in the rows. -/
def resultPlace (stacked : Bool) (map : String) (t : GemmType) (M g m n : ℤ) : ℤ :=
  let inRows := (g * M + m) * mapStride env map 1 + n
  let inLayers := n + m * mapStride env map 1 + g * mapStride env map 2
  match t with
  | .normal => m * mapStride env map 1 + n
  | .mGroupedContiguous => m * mapStride env map 1 + n
  | .mGroupedMasked => inRows
  | .kGroupedContiguous => if stacked then inLayers else inRows
  | .batched => inLayers

end Places

/-! ### Tensor maps -/

section Maps

variable (env : SourceEnv)

/-- A tensor map whose boxes are `inner` contiguous elements, or `atom` when it swizzles, by `outer`
and one layer, over `sizes`. -/
def mapStorage (swizzle atom inner outer : ℤ) (sizes : List ℤ) (tolerance : Option Tolerance := none) :
    Storage where
  tolerance := tolerance
  box := some ((if swizzle ≠ 0 then atom else inner) :: outer :: (sizes.drop 2).map fun _ => 1)
  swizzle := some swizzle
  extent := some sizes

/-- How the host builds the map of an operand: its swizzle in bytes and in elements, the rows of a box
and its place along `K`. -/
structure OperandMap where
  name : String
  swizzle : ℤ
  atom : ℤ
  rows : ℤ
  depth : ℤ

/-- The rows of the operand are contiguous, by the constant `major`. -/
def RowsContiguous (major : Option String) : Prop :=
  match major with
  | none => False
  | some name => env.value name ≠ 0

instance (major : Option String) : Decidable (RowsContiguous env major) := by
  cases major <;> unfold RowsContiguous <;> infer_instance

/-- The map of matrices of `rows` by `columns` along `K`, `groups` of them after each other in the
outer dimension, and in `layers`. -/
def OperandMap.storage (map : OperandMap) (major : Option String) (rows columns groups : ℤ)
    (layers : List ℤ := []) : Storage :=
  if RowsContiguous env major then
    mapStorage map.swizzle map.atom map.rows map.depth (rows :: columns * groups :: layers)
  else mapStorage map.swizzle map.atom map.depth map.rows (columns :: rows * groups :: layers)

/-- The sizes of `D`'s map. -/
def resultSizes (stacked : Bool) (t : GemmType) (M N G : ℤ) : List ℤ :=
  match t with
  | .normal => [N, M]
  | .mGroupedContiguous => [N, M]
  | .mGroupedMasked => [N, M * G]
  | .kGroupedContiguous => if stacked then [N, M, G] else [N, M * G]
  | .batched => [N, M, G]

end Maps

/-! ### Launches -/

section Launches

variable (env : SourceEnv)

/-- There is something to multiply, and the host's sizes are positive `int`s. -/
def SizesPositive : Prop :=
  (0 < env.value "shape_m" ∧ 0 < env.value "shape_n" ∧ 0 < env.value "shape_k") ∧
    env.value "shape_m" < 2 ^ 31 ∧ env.value "shape_n" < 2 ^ 31 ∧ env.value "shape_k" < 2 ^ 31

/-- The kernel's constants and arguments are the problem's sizes. -/
def SizesAre (M N K G : ℕ) : Prop :=
  gemmSize env "SHAPE_M" "shape_m" = M ∧ gemmSize env "SHAPE_N" "shape_n" = N ∧
    gemmSize env "SHAPE_K" "shape_k" = K ∧ env.value "kNumGroups" = G

/-- The rows of a block and the groups of a k-grouped GEMM are the kernel's. -/
def KindArguments {𝕜 : Type} {M N K G : ℕ} {Ks : Fin G → ℕ} :
    (t : GemmType) → GemmIn 𝕜 M N K G Ks t → Prop
  | .normal, _ => True
  | .mGroupedContiguous, p => env.value "BLOCK_M" = p.mk_alignment
  | .mGroupedMasked, p => env.value "BLOCK_M" = p.block_m
  | .kGroupedContiguous, _ => ∀ g : Fin G, env.array "grouped_layout" g = Ks g
  | .batched, _ => True

end Launches

section Layouts

variable {𝕜 State In Out : Type} {M N K G : ℕ} {Ks : Fin G → ℕ}

/-- The kind of GEMM and its sizes, as the kernel's constants and arguments give them. -/
def GemmArguments (layout : Spec.Layout State In Out) (env : SourceEnv) (state : State) (input : In)
    (code M N K G : ℕ) : Prop :=
  Passes layout state input "kGemmType" code ∧
  Derives layout env state input [] M (gemmSize env "SHAPE_M" "shape_m") ∧
  Derives layout env state input [] N (gemmSize env "SHAPE_N" "shape_n") ∧
  Derives layout env state input [] K (gemmSize env "SHAPE_K" "shape_k") ∧
  Passes layout state input "kNumGroups" G

/-- The shape of `a`, or of its codes: one matrix that the groups share or one for each group, which is
stored by columns in a k-grouped GEMM. `b` is alike, with its own groups. -/
def aShape (t : GemmType) (M K G : ℕ) (Ks : Fin G → ℕ) : Spec.Shape :=
  match t with
  | .normal | .mGroupedContiguous => dims [M, K]
  | .mGroupedMasked | .batched => dims [G, M, K]
  | .kGroupedContiguous => .dim G fun g => dims [Ks g, M]

def bShape (t : GemmType) (N K G : ℕ) (Ks : Fin G → ℕ) : Spec.Shape :=
  match t with
  | .normal => dims [N, K]
  | .mGroupedContiguous | .mGroupedMasked | .batched => dims [G, N, K]
  | .kGroupedContiguous => .dim G fun g => dims [Ks g, N]

/-- The groups of the rows with their alignment, the rows of each group with their block, or the columns
of each group. -/
def groupShapes (t : GemmType) (M G : ℕ) : List Spec.Shape :=
  match t with
  | .normal | .batched => []
  | .mGroupedContiguous => [dims [M], .scalar]
  | .mGroupedMasked => [dims [G], .scalar]
  | .kGroupedContiguous => [dims [G]]

/-- Where the kernel reads `a` and `b`, or their codes, and the groups' rows. Each tensor has its own indices,
so that it is read also where another one is empty. -/
def OperandsRead (layout : Spec.Layout State In Out) (env : SourceEnv) (state : State) (input : In)
    (majorA majorB : Option String) (a b : OperandMap) :
    (t : GemmType) → GemmIn 𝕜 M N K G Ks t → Prop
  | .normal, p =>
    (∀ (m : Fin M) (k : Fin K),
      Reads layout env state input [m, k] (p.a m k) (env.value a.name)
        (matrixPlace env majorA a.name m k) (a.storage env majorA M K 1)) ∧
    ∀ (n : Fin N) (k : Fin K), Reads layout env state input [n, k] (p.b n k) (env.value b.name) (matrixPlace env majorB b.name n k)
      (b.storage env majorB N K 1)
  | .mGroupedContiguous, p =>
    (∀ (m : Fin M) (k : Fin K),
      Reads layout env state input [m, k] (p.a m k) (env.value a.name) (matrixPlace env none a.name m k)
        (a.storage env none M K 1)) ∧
    (∀ (g : Fin G) (n : Fin N) (k : Fin K),
      Reads layout env state input [g, n, k] (p.b g n k) (env.value b.name)
        (groupedPlace env majorB b.name N K g n k) (b.storage env majorB N K G)) ∧
    (∀ m : Fin M,
      Reads layout env state input [m] (p.grouped_layout m) (env.value "grouped_layout") m) ∧
    Passes layout state input "BLOCK_M" p.mk_alignment
  | .mGroupedMasked, p =>
    (∀ (g : Fin G) (m : Fin M) (k : Fin K),
      Reads layout env state input [g, m, k] (p.a g m k) (env.value a.name)
        (groupedPlace env none a.name M K g m k) (a.storage env none M K G)) ∧
    (∀ (g : Fin G) (n : Fin N) (k : Fin K),
      Reads layout env state input [g, n, k] (p.b g n k) (env.value b.name)
        (groupedPlace env majorB b.name N K g n k) (b.storage env majorB N K G)) ∧
    (∀ g : Fin G, Reads layout env state input [g] (p.masked_m g) (env.value "grouped_layout") g) ∧
    Passes layout state input "BLOCK_M" p.block_m
  | .kGroupedContiguous, p =>
    (∀ (g : Fin G) (m : Fin M) (k : Fin (Ks g)),
      Reads layout env state input [g, k, m] (p.a g k m) (env.value a.name)
        (m + (kStart Ks g + k) * mapStride env a.name 1)
        (mapStorage a.swizzle a.atom a.rows a.depth [M, K])) ∧
    (∀ (g : Fin G) (n : Fin N) (k : Fin (Ks g)),
      Reads layout env state input [g, k, n] (p.b g k n) (env.value b.name)
        (n + (kStart Ks g + k) * mapStride env b.name 1)
        (mapStorage b.swizzle b.atom b.rows b.depth [N, K])) ∧
    ∀ g : Fin G, Derives layout env state input [g] (Ks g) (env.array "grouped_layout" g)
  | .batched, p =>
    (∀ (g : Fin G) (m : Fin M) (k : Fin K),
      Reads layout env state input [g, m, k] (p.a g m k) (env.value a.name)
        (g * mapStride env a.name 2 + matrixPlace env majorA a.name m k)
        (a.storage env majorA M K 1 [G])) ∧
    ∀ (g : Fin G) (n : Fin N) (k : Fin K), Reads layout env state input [g, n, k] (p.b g n k) (env.value b.name)
      (g * mapStride env b.name 2 + matrixPlace env majorB b.name n k)
      (b.storage env majorB N K 1 [G])

/-- `D` is read and written at the same places, stored as `read` and `written` say. -/
def ResultInPlace {D : Type} {groups : ℕ} (layout : Spec.Layout State In Out) (env : SourceEnv)
    (state : State) (input : In) (outcome : Outcome State In Out) (map : String)
    (place : Fin groups → Fin M → Fin N → ℤ) (read written : Storage)
    (old after : Fin groups → Fin M → Fin N → D)
    (magnitude : Option (Fin groups → Fin M → Fin N → D)) : Prop :=
  layout.outputs.length = 1 ∧ ∀ (g : Fin groups) (m : Fin M) (n : Fin N),
    Reads layout env state input [g, m, n] (old g m n) (env.value map) (place g m n) read ∧
    Writes layout env outcome [g, m, n] (after g m n) (env.value map) (place g m n) written
      (magnitude.map fun size => size g m n)

end Layouts

end AMDGPU.Shared.Gemm
