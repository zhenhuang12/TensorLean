import AMDGPU.Shared.KernelLayout
import Spec.SpecDefinition

/-!
# The buffer around each tensor

A launch may also touch the padding of a tensor: the memory its shape and strides span. The layout
names that memory by a variable of the source (`TensorLayout.buffer`), or gives the pointer and size
the host allocated (`TensorLayout.allocated`, compared by `Storage`). Here the name is the variable of
the tensor's base address, which `Reads` and `Writes` compare, so no other tensor's padding is allowed.
-/

noncomputable section

namespace AMDGPU.Shared

open Spec Spec.Layout

/-- The variable an expression is, if it is one alone. -/
def variableName : Expr → Option String
  | .var name => some name
  | _ => none

/-- Every entry of a tensor of expressions satisfies `holds`. -/
def EachExpr (holds : Expr → Prop) : (shape : Shape) → shape.Tensor Expr → Prop
  | .scalar, e => holds e
  | .dim _ rest, e => ∀ i, EachExpr holds (rest i) (e i)

/-- The buffer of a stored tensor is that of its base variable. A tensor whose base is computed, one
the host allocates at a pointer, a workspace, an input read through a tensor map without a tolerance of
its own, and a number passed by value name no buffer. -/
def BufferNamed {T : Type} (view : TensorLayout T) : Prop :=
  if view.f_layout.isSome ∧ view.allocated.isNone ∧ view.workspace = false ∧
      (view.box.isNone ∨ view.tolerance.isSome) then
    EachExpr (fun base => view.buffer = variableName base) view.shape view.var
  else view.buffer = none

/-- `BufferNamed` for every tensor a kernel reads or writes. -/
def BuffersNamed {State In Out : Type} (spec : KernelSpec In Out State) : Prop :=
  ∀ layout, spec.Layout = some layout →
    Every BufferNamed layout.inputs ∧ Every BufferNamed layout.outputs

/-! ### Proof support -/

theorem bufferNamed_stored {T : Type} {view : TensorLayout T}
    (stored : view.f_layout.isSome ∧ view.allocated.isNone ∧ view.workspace = false ∧
      (view.box.isNone ∨ view.tolerance.isSome))
    (named : EachExpr (fun base => view.buffer = variableName base) view.shape view.var) :
    BufferNamed view := by
  rw [BufferNamed, ite_eq_left stored]
  exact named

theorem bufferNamed_none {T : Type} {view : TensorLayout T}
    (other : ¬(view.f_layout.isSome ∧ view.allocated.isNone ∧ view.workspace = false ∧
      (view.box.isNone ∨ view.tolerance.isSome)))
    (none : view.buffer = none) : BufferNamed view := by
  rw [BufferNamed, ite_eq_right other]
  exact none

theorem every_append {α : Type*} {holds : α → Prop} {first second : List α}
    (one : Every holds first) (two : Every holds second) : Every holds (first ++ second) := by
  induction first with
  | nil => exact two
  | cons _ _ step => exact ⟨one.1, step one.2⟩

/-- Proves `BufferNamed view` for one tensor of a layout. -/
macro "buffer_named" : tactic => `(tactic| first
  | exact bufferNamed_none (fun stored => Bool.false_ne_true stored.1) rfl
  | (refine bufferNamed_stored ⟨rfl, rfl, rfl, Or.inl rfl⟩ ?_
     repeat' first | rfl | intro _)
  | (refine bufferNamed_stored ⟨rfl, rfl, rfl, Or.inr rfl⟩ ?_
     repeat' first | rfl | intro _)
  | exact bufferNamed_none (fun stored => Bool.false_ne_true stored.2.1) rfl
  | exact bufferNamed_none (fun stored => Bool.false_ne_true stored.2.2.1.symm) rfl
  | exact bufferNamed_none (fun stored =>
      stored.2.2.2.elim Bool.false_ne_true Bool.false_ne_true) rfl)

/-- Proves `Every BufferNamed views` for the tensors of a layout, one at a time. -/
macro "buffers_named" : tactic => `(tactic|
  repeat' first
    | exact trivial
    | buffer_named
    | refine every_append ?_ ?_
    | refine And.intro ?_ ?_)

/-- Proves `BuffersNamed` for a kernel, whose layout is written out or absent. -/
macro "kernel_buffers" : tactic => `(tactic|
  (intro layout found
   first
     | (have same := Option.some.inj found
        subst same
        constructor <;> buffers_named)
     | exact nomatch found))

end AMDGPU.Shared
