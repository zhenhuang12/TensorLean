import Spec.SpecDefinition
import AMDGPU.Shared.KernelLayout

/-!
The exact shapes of the inputs and outputs of a layout. They are apart from `KernelLayout`, so that the scopes of the
differences that the user approves do not change with the specifications.
-/

open Spec Spec.Layout

namespace AMDGPU.Shared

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

end AMDGPU.Shared
