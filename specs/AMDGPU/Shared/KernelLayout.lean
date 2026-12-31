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

/-- `view` holds `value` for entry `index`, at element `offset` of the pointer or tensor map `base`. -/
def Places {T β : Type} (env : SourceEnv) (view : TensorLayout T) (values : T) (index : List ℕ)
    (value : β) (base offset : ℤ) : Prop :=
  baseAt env view index = some base ∧ offsetAt env view index = some offset ∧
    ∃ same : view.α = β,
      (entryAt? view.shape (view.tensor values) index).map (cast same) = some value

/-- A kernel launched from `state` on `input` reads `value` as entry `index` of one of its tensors. -/
def Reads {State In Out β : Type} (layout : Spec.Layout State In Out) (env : SourceEnv)
    (state : State) (input : In) (index : List ℕ) (value : β) (base offset : ℤ) : Prop :=
  ∃ view ∈ layout.inputs, Places env view (state, input) index value base offset

/-- A kernel whose launch has `outcome` leaves `value` as entry `index` of one of its outputs. -/
def Writes {State In Out β : Type} (layout : Spec.Layout State In Out) (env : SourceEnv)
    (outcome : Outcome State In Out) (index : List ℕ) (value : β) (base offset : ℤ) : Prop :=
  ∃ view ∈ layout.outputs, Places env view outcome index value base offset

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
