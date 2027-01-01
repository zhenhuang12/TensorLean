import Spec.SpecDefinition
import Spec.Lowering.Layout

/-!
Reads a specification's layout as numbers: which entry of which tensor is at which element of which
source variable. The kernel contracts state layouts through these functions, so they do
not repeat the layout's own expressions.
-/

namespace AMDGPU.Shared

open Spec Spec.Layout

/-- Values of the source variables of a layout: integers, and arrays such as `stride` or
`cu_seqlens`. -/
structure SourceEnv where
  value : String → ℤ
  array : String → ℤ → ℤ

/-- The layouts that a specification could have. -/
abbrev LayoutOf {In Out State : Type} (_ : KernelSpec In Out State) : Type 1 := Spec.Layout State In Out

/-- The shape of a tensor with these sizes, the same in every row. -/
def dims : List ℕ → Shape
  | [] => .scalar
  | size :: rest => .dim size fun _ => dims rest

/-- The shapes of `count` scalars or conditions. -/
def scalars (count : ℕ) : List Shape := List.replicate count .scalar

/-- The tensors of a layout have exactly these shapes, in this order. `Reads` and `Writes` ask for the
entries a kernel must have. This excludes a tensor and a row beyond those. -/
def Shaped {State In Out : Type} (layout : Spec.Layout State In Out) (inputs outputs : List Shape) : Prop :=
  (layout.inputs.map (·.shape), layout.outputs.map (·.shape)) = (inputs, outputs)

/-- The integer value of a layout expression, as `Spec.Lowering` reads it: division rounds towards
zero, and a condition is true when it is nonzero. -/
def exprValue (env : SourceEnv) : Expr → ℤ
  | .var name => env.value name
  | .get (.var name) i => env.array name (exprValue env i)
  | .get _ _ => 0
  | .lit k => k
  | .add a b => exprValue env a + exprValue env b
  | .sub a b => exprValue env a - exprValue env b
  | .mul a b => exprValue env a * exprValue env b
  | .div a b => (exprValue env a).tdiv (exprValue env b)
  | .mod a b => (exprValue env a).tmod (exprValue env b)
  | .ite c a b => if exprValue env c ≠ 0 then exprValue env a else exprValue env b
  | .lt a b => if exprValue env a < exprValue env b then 1 else 0
  | .le a b => if exprValue env a ≤ exprValue env b then 1 else 0
  | .eq a b => if exprValue env a = exprValue env b then 1 else 0
  | .ne a b => if exprValue env a ≠ exprValue env b then 1 else 0
  | .and a b => if exprValue env a ≠ 0 ∧ exprValue env b ≠ 0 then 1 else 0
  | .or a b => if exprValue env a ≠ 0 ∨ exprValue env b ≠ 0 then 1 else 0
  | .not a => if exprValue env a = 0 then 1 else 0
  | .pow a b => exprValue env a ^ (exprValue env b).toNat
  | .as _ p => exprValue env p

/-- Entry `index` of a tensor of any shape, `none` outside the shape. -/
def entryAt? {α : Type} : (shape : Shape) → shape.Tensor α → List ℕ → Option α
  | .scalar, x, [] => some x
  | .dim size rest, x, i :: index =>
    if h : i < size then entryAt? (rest ⟨i, h⟩) (x ⟨i, h⟩) index else none
  | _, _, _ => none

/-- The base variable of entry `index` of a view, evaluated. -/
def baseAt {T : Type} (env : SourceEnv) (view : TensorLayout T) (index : List ℕ) : Option ℤ :=
  (entryAt? view.shape view.var index).map (exprValue env)

/-- The element offset of entry `index` of a view from its base. -/
def offsetAt {T : Type} (env : SourceEnv) (view : TensorLayout T) (index : List ℕ) : Option ℤ :=
  view.f_layout.bind fun offsets => (entryAt? view.shape offsets index).map (exprValue env)

/-- What a layout says of a tensor in memory besides the place of its elements, with every expression
evaluated. A field that a contract does not name must be absent from the layout. -/
structure Storage where
  /-- how close a stored element must be to the specified one -/
  tolerance : Option Tolerance := none
  /-- the box of the tensor map, in elements, contiguous dimension first -/
  box : Option (List ℤ) := none
  /-- the swizzle of the tensor map, in bytes -/
  swizzle : Option ℤ := none
  /-- the extents of the tensor map, in elements, contiguous dimension first -/
  extent : Option (List ℤ) := none
  /-- the pointer the host allocated and its number of elements -/
  allocated : Option (ℤ × ℤ) := none
  /-- a cell of the kernel's own, without a value at exit -/
  workspace : Bool := false

/-- The storage of a view, evaluated. -/
def storageOf {T : Type} (env : SourceEnv) (view : TensorLayout T) : Storage where
  tolerance := view.tolerance
  box := view.box.map fun sizes => sizes.map (exprValue env)
  swizzle := view.swizzle.map (exprValue env)
  extent := view.extent.map fun sizes => sizes.map (exprValue env)
  allocated := view.allocated.map fun memory => (exprValue env memory.1, exprValue env memory.2)
  workspace := view.workspace

/-- `view` holds `value` for entry `index`, at element `offset` of the pointer or tensor map `base`,
stored as `storage` says. A `scaled` tolerance is relative to `magnitude`. -/
def Places {T β : Type} (env : SourceEnv) (view : TensorLayout T) (values : T) (index : List ℕ)
    (value : β) (base offset : ℤ) (storage : Storage) (magnitude : Option β) : Prop :=
  baseAt env view index = some base ∧ offsetAt env view index = some offset ∧
    storageOf env view = storage ∧
    ∃ same : view.α = β,
      (entryAt? view.shape (view.tensor values) index).map (cast same) = some value ∧
      ((view.scale.bind fun scale => entryAt? view.shape (scale values) index).map (cast same)) =
        magnitude

/-- A kernel launched from `state` on `input` reads `value` as entry `index` of one of its tensors. -/
def Reads {State In Out β : Type} (layout : Spec.Layout State In Out) (env : SourceEnv)
    (state : State) (input : In) (index : List ℕ) (value : β) (base offset : ℤ)
    (storage : Storage := {}) : Prop :=
  ∃ view ∈ layout.inputs, Places env view (state, input) index value base offset storage none

/-- A kernel whose launch has `outcome` leaves `value` as entry `index` of one of its outputs, to the
tolerance in `storage`. -/
def Writes {State In Out β : Type} (layout : Spec.Layout State In Out) (env : SourceEnv)
    (outcome : Outcome State In Out) (index : List ℕ) (value : β) (base offset : ℤ)
    (storage : Storage := {}) (magnitude : Option β := none) : Prop :=
  ∃ view ∈ layout.outputs, Places env view outcome index value base offset storage magnitude

/-- The host builds a tensor map at `base` as `storage` says, for a tensor stated elsewhere. -/
def Maps {State In Out : Type} (layout : Spec.Layout State In Out) (env : SourceEnv) (base : ℤ)
    (storage : Storage) : Prop :=
  ∃ view ∈ layout.inputs, view.f_layout.isNone ∧ baseAt env view [] = some base ∧
    storageOf env view = storage

/-- Every entry of a tensor and its expression satisfy `related`. -/
def EveryEntry {α : Type} (related : α → Expr → Prop) :
    (shape : Shape) → shape.Tensor α → shape.Tensor Expr → Prop
  | .scalar, x, e => related x e
  | .dim _ rest, x, e => ∀ i, EveryEntry related (rest i) (x i) (e i)

/-- The source computes the value of a scalar entry from its arguments: a count, a length, an index,
or a flag stored as `1` or `0`. Real scalars are stated with `Passes`. -/
def ScalarAgrees {T : Type} (env : SourceEnv) (values : T) (view : TensorLayout T) : Prop :=
  match view.f_layout, view.hasSpecEntryType.specEntryType with
  | none, .boolean => ∀ same : view.α = Bool, EveryEntry
      (fun x e => exprValue env e = if cast same x = true then 1 else 0) _ (view.tensor values) view.var
  | none, .natural => ∀ same : view.α = ℕ, EveryEntry
      (fun x e => exprValue env e = (cast same x : ℕ)) _ (view.tensor values) view.var
  | none, .integer => ∀ same : view.α = ℤ, EveryEntry
      (fun x e => exprValue env e = cast same x) _ (view.tensor values) view.var
  | none, .index n => ∀ same : view.α = Fin n, EveryEntry
      (fun x e => exprValue env e = (cast same x : Fin n)) _ (view.tensor values) view.var
  | _, _ => True

/-- `holds` for every member of a list. -/
def Every {α : Type*} (holds : α → Prop) : List α → Prop
  | [] => True
  | first :: rest => holds first ∧ Every holds rest

/-- The host launches the kernel on `state` and `input` with the source variables of `env`: all its
conditions, its grid and blocks, and its integer arguments agree with the layout. -/
def Launches {State In Out : Type} (layout : Spec.Layout State In Out) (env : SourceEnv)
    (state : State) (input : In) : Prop :=
  Every (ScalarAgrees env (state, input)) layout.inputs

/-- `size` rounded up to a multiple of `multiple`. -/
def roundUp (size multiple : ℤ) : ℤ := (size + multiple - 1).tdiv multiple * multiple

/-- The number of tiles of `tile` elements that cover `size`. -/
def tileCount (size tile : ℤ) : ℤ := (size + tile - 1).tdiv tile

/-- `flag`, a `bool` of the source, is `value`. -/
def Flag (flag : ℤ) (value : Bool) : Prop := flag = if value = true then 1 else 0

/-- The grid of the launch. -/
def GridIs (env : SourceEnv) (x y z : ℤ) : Prop :=
  env.value "gridDim.x" = x ∧ env.value "gridDim.y" = y ∧ env.value "gridDim.z" = z

/-- The threads of a block along `x`, the only dimension the kernels use. -/
def BlockIs (env : SourceEnv) (threads : ℤ) : Prop :=
  env.value "blockDim.x" = threads ∧ env.value "blockDim.y" = 1 ∧ env.value "blockDim.z" = 1

/-- The blocks of a cluster along `x`, the only dimension the kernels use. -/
def ClusterIs (env : SourceEnv) (blocks : ℤ) : Prop :=
  env.value "clusterDim.x" = blocks ∧ env.value "clusterDim.y" = 1 ∧ env.value "clusterDim.z" = 1

/-- One past the last address. -/
def addressEnd : ℤ := 2 ^ 64

/-- An array of `length` elements at `pointer` ends inside the address space, when it is given. -/
def EndsInMemory (env : SourceEnv) (pointer : String) (length : ℤ) : Prop :=
  env.value pointer ≠ 0 → env.value pointer + length ≤ addressEnd

/-- The strides of a tensor of the source are not negative. -/
def StridesNonnegative (env : SourceEnv) (tensors : List String) : Prop :=
  ∀ tensor ∈ tensors, 0 ≤ env.value (tensor ++ "_batch_stride") ∧
    0 ≤ env.value (tensor ++ "_row_stride") ∧ 0 ≤ env.value (tensor ++ "_head_stride")

/-- The strides of a tensor of the source are multiples of 8 elements. -/
def StridesAligned (env : SourceEnv) (tensors : List String) : Prop :=
  ∀ tensor ∈ tensors, (env.value (tensor ++ "_batch_stride")).tmod 8 = 0 ∧
    (env.value (tensor ++ "_row_stride")).tmod 8 = 0 ∧
    (env.value (tensor ++ "_head_stride")).tmod 8 = 0

/-- Pointers aligned to 16 bytes. -/
def PointersAligned (env : SourceEnv) (pointers : List String) : Prop :=
  ∀ pointer ∈ pointers, (env.value pointer).tmod 16 = 0

/-- Pointers and options the host leaves at `0`. -/
def Unused (env : SourceEnv) (names : List String) : Prop := ∀ name ∈ names, env.value name = 0

/-- Options of the source that are `0` or `1`. -/
def AtMostOne (env : SourceEnv) (names : List String) : Prop := ∀ name ∈ names, env.value name ≤ 1

/-- The entries of `array` from index `k` on. -/
def EntriesFrom (env : SourceEnv) (array : String) (k : ℤ) : List ℤ → Prop
  | [] => True
  | entry :: rest => env.array array k = entry ∧ EntriesFrom env array (k + 1) rest

/-- The sizes of a tensor of the source, dimension 0 first. -/
def ShapeIs (env : SourceEnv) (shape : String) (sizes : List ℤ) : Prop := EntriesFrom env shape 0 sizes

/-- The strides of a tensor map after its contiguous dimension. -/
def MapStrides (env : SourceEnv) (map : String) (strides : List ℤ) : Prop :=
  EntriesFrom env (map ++ ".stride") 1 strides

/-- The extents of a tensor map, contiguous dimension first. -/
def MapSizes (env : SourceEnv) (map : String) (sizes : List ℤ) : Prop :=
  EntriesFrom env (map ++ ".dim") 0 sizes

/-- The fields CUTLASS sets for a `FastDivmod`: none for a divisor of at most 1, otherwise the shift
`⌈log2 divisor⌉ - 1` and the multiplier `⌈2 ^ (32 + shift) / divisor⌉`. `FastDivmodQuotientExpected`
says that the kernel then computes the quotient. -/
def FastDivisor (env : SourceEnv) (name : String) : Prop :=
  let divisor := env.value (name ++ ".divisor")
  let multiplier := env.value (name ++ ".multiplier")
  let shift := env.value (name ++ ".shift_right")
  if divisor ≤ 1 then multiplier = 0 ∧ shift = 0
  else 2 ^ shift.toNat < divisor ∧ divisor ≤ 2 ^ (shift + 1).toNat ∧
    multiplier = (2 ^ (32 + shift).toNat + divisor - 1).tdiv divisor

/-- `FastDivisor` for every name. -/
def FastDivisors (env : SourceEnv) : List String → Prop
  | [] => True
  | name :: rest => FastDivisor env name ∧ FastDivisors env rest

/-- One device with processors to launch on, and no cluster size asked for. -/
def HardwareIs (env : SourceEnv) : Prop :=
  0 ≤ env.value "hw_info.device_id" ∧ 0 < env.value "hw_info.sm_count" ∧
    Unused env ["hw_info.max_active_clusters", "hw_info.cluster_shape.x", "hw_info.cluster_shape.y",
      "hw_info.cluster_shape.z", "hw_info.cluster_shape_fallback.x", "hw_info.cluster_shape_fallback.y",
      "hw_info.cluster_shape_fallback.z"]

/-- An array of `length` 4-byte integers at `pointer`, when given, is aligned and ends inside the
address space. -/
def IntArray (env : SourceEnv) (pointer : String) (length : ℤ) : Prop :=
  env.value pointer ≠ 0 →
    (env.value pointer).tmod 4 = 0 ∧ env.value pointer + length ≤ addressEnd

/-- The 2-byte elements in one row of the widest swizzle atom that divides `width` elements, else 8. -/
def atomElements (width : ℤ) : ℤ :=
  if width.tmod 64 = 0 then 64 else if width.tmod 32 = 0 then 32
  else if width.tmod 16 = 0 then 16 else 8

/-- The bytes of that atom's row, `0` without a swizzle. -/
def atomBytes (width : ℤ) : ℤ :=
  if width.tmod 64 = 0 then 128 else if width.tmod 32 = 0 then 64
  else if width.tmod 16 = 0 then 32 else 0

/-- A tensor map read or written in boxes of `rows` rows, one swizzle atom of `width` elements wide. -/
def atomStorage (width rows : ℤ) (tolerance : Option Tolerance := none) : Storage where
  tolerance := tolerance
  box := some [atomElements width, rows, 1, 1]
  swizzle := some (atomBytes width)

/-- Entry `index` of one of the inputs is `value`, and the source computes it as the number `number`
from its arguments: a length, a count, or the split a key belongs to. -/
def Derives {State In Out β : Type} (layout : Spec.Layout State In Out) (env : SourceEnv)
    (state : State) (input : In) (index : List ℕ) (value : β) (number : ℤ) : Prop :=
  ∃ view ∈ layout.inputs, view.f_layout.isNone ∧ baseAt env view index = some number ∧
    ∃ same : view.α = β,
      (entryAt? view.shape (view.tensor (state, input)) index).map (cast same) = some value

/-- `Derives` for an output: after the launch the source computes `value` as `number`, a stored code
times its scale. -/
def Stores {State In Out β : Type} (layout : Spec.Layout State In Out) (env : SourceEnv)
    (outcome : Outcome State In Out) (index : List ℕ) (value : β) (number : ℤ) : Prop :=
  ∃ view ∈ layout.outputs, view.f_layout.isNone ∧ baseAt env view index = some number ∧
    ∃ same : view.α = β,
      (entryAt? view.shape (view.tensor outcome) index).map (cast same) = some value

/-- The length of problem `b`: the difference of its offsets when `seqlens` is given, else `length`. -/
def problemLength (env : SourceEnv) (seqlens length : String) (b : ℕ) : ℤ :=
  if env.value seqlens ≠ 0 then env.array seqlens (b + 1) - env.array seqlens b else env.value length

/-- One of the scalar arguments of the kernel, the source variable `name`, is `value`. -/
def Passes {State In Out β : Type} (layout : Spec.Layout State In Out) (state : State) (input : In)
    (name : String) (value : β) : Prop :=
  ∃ view ∈ layout.inputs, view.f_layout.isNone ∧
    entryAt? view.shape view.var [] = some (.var name) ∧
    ∃ same : view.α = β,
      (entryAt? view.shape (view.tensor (state, input)) []).map (cast same) = some value

end AMDGPU.Shared
