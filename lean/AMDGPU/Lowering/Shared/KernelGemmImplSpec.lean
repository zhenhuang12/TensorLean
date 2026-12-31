import AMDGPU.Lowering.Shared.KernelGemmSpec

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

/-- Where the kernel reads `a` and `b`, or their codes, and the groups' rows. -/
def OperandsRead (layout : Spec.Layout State In Out) (env : SourceEnv) (state : State) (input : In)
    (majorA majorB : Option String) (mapA mapB : String) :
    (t : GemmType) → GemmIn 𝕜 M N K G Ks t → Prop
  | .normal, p => ∀ (m : Fin M) (n : Fin N) (k : Fin K),
    Reads layout env state input [m, k] (p.a m k) (env.value mapA) (matrixPlace env majorA mapA m k) ∧
    Reads layout env state input [n, k] (p.b n k) (env.value mapB) (matrixPlace env majorB mapB n k)
  | .mGroupedContiguous, p => ∀ (g : Fin G) (m : Fin M) (n : Fin N) (k : Fin K),
    Reads layout env state input [m, k] (p.a m k) (env.value mapA) (matrixPlace env none mapA m k) ∧
    Reads layout env state input [g, n, k] (p.b g n k) (env.value mapB)
      (groupedPlace env majorB mapB N K g n k) ∧
    Reads layout env state input [m] (p.grouped_layout m) (env.value "grouped_layout") m ∧
    Passes layout state input "BLOCK_M" p.mk_alignment
  | .mGroupedMasked, p => ∀ (g : Fin G) (m : Fin M) (n : Fin N) (k : Fin K),
    Reads layout env state input [g, m, k] (p.a g m k) (env.value mapA)
      (groupedPlace env none mapA M K g m k) ∧
    Reads layout env state input [g, n, k] (p.b g n k) (env.value mapB)
      (groupedPlace env majorB mapB N K g n k) ∧
    Reads layout env state input [g] (p.masked_m g) (env.value "grouped_layout") g ∧
    Passes layout state input "BLOCK_M" p.block_m
  | .kGroupedContiguous, p => ∀ (g : Fin G) (m : Fin M) (n : Fin N) (k : Fin (Ks g)),
    Reads layout env state input [g, k, m] (p.a g k m) (env.value mapA)
      (m + (kStart Ks g + k) * mapStride env mapA 1) ∧
    Reads layout env state input [g, k, n] (p.b g k n) (env.value mapB)
      (n + (kStart Ks g + k) * mapStride env mapB 1) ∧
    Derives layout env state input [g] (Ks g) (env.array "grouped_layout" g)
  | .batched, p => ∀ (g : Fin G) (m : Fin M) (n : Fin N) (k : Fin K),
    Reads layout env state input [g, m, k] (p.a g m k) (env.value mapA)
      (g * mapStride env mapA 2 + matrixPlace env majorA mapA m k) ∧
    Reads layout env state input [g, n, k] (p.b g n k) (env.value mapB)
      (g * mapStride env mapB 2 + matrixPlace env majorB mapB n k)

/-- `D` is read and written at the same places. -/
def ResultInPlace {D : Type} {groups : ℕ} (layout : Spec.Layout State In Out) (env : SourceEnv)
    (state : State) (input : In) (outcome : Outcome State In Out) (map : String)
    (place : Fin groups → Fin M → Fin N → ℤ) (old after : Fin groups → Fin M → Fin N → D) : Prop :=
  layout.outputs.length = 1 ∧ ∀ (g : Fin groups) (m : Fin M) (n : Fin N),
    Reads layout env state input [g, m, n] (old g m n) (env.value map) (place g m n) ∧
    Writes layout env outcome [g, m, n] (after g m n) (env.value map) (place g m n)

end Layouts

end AMDGPU.Shared.Gemm
