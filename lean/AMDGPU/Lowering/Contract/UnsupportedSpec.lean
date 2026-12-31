import AMDGPU.Lowering.MemSpec
import Spec.TensorOps.Tensor
import Mathlib.Algebra.Order.Ring.Rat

/-!
Expected rejection of entries without an AMDGPU counterpart, written from the meaning of the layout
notation without importing proofs: a tensor map's box, extents and swizzle, a map stated alone and
a cluster's extent. No position is lost and no other entry is rejected.
-/

namespace AMDGPU.Lowering.Contract

open Spec Layout

def binaryOperators : List (Expr → Expr → Expr) :=
  [.add, .sub, .mul, .div, .mod, .lt, .le, .eq, .ne, .and, .or, .pow]

/-- An expression has `name` as one of its variables. -/
inductive Mentions (name : String) : Expr → Prop
  | var : Mentions name (.var name)
  | getArray {a i} (h : Mentions name a) : Mentions name (.get a i)
  | getIndex {a i} (h : Mentions name i) : Mentions name (.get a i)
  | left {a b} (op : Expr → Expr → Expr) (known : op ∈ binaryOperators) (h : Mentions name a) :
      Mentions name (op a b)
  | right {a b} (op : Expr → Expr → Expr) (known : op ∈ binaryOperators) (h : Mentions name b) :
      Mentions name (op a b)
  | condition {a b c} (h : Mentions name a) : Mentions name (.ite a b c)
  | whenTrue {a b c} (h : Mentions name b) : Mentions name (.ite a b c)
  | whenFalse {a b c} (h : Mentions name c) : Mentions name (.ite a b c)
  | not {a} (h : Mentions name a) : Mentions name (.not a)
  | as {target a} (h : Mentions name a) : Mentions name (.as target a)

/-- An entry reads the extent of a cluster in one of its expressions. -/
def OfCluster {T : Type} (view : TensorLayout T) : Prop :=
  ∃ name ∈ ["clusterDim.x", "clusterDim.y", "clusterDim.z"],
    (∃ i, Mentions name (entry _ view.var i)) ∨
    (∃ place, view.f_layout = some place ∧ ∃ i, Mentions name (entry _ place i)) ∨
    ∃ base count, view.allocated = some (base, count) ∧ (Mentions name base ∨ Mentions name count)

/-- What each kind of rejection says of an entry. -/
def Describes {T : Type} (view : TensorLayout T) : Feature → Prop
  | .box => view.box ≠ none ∧ view.f_layout ≠ none
  | .tmap => view.box ≠ none ∧ view.f_layout = none
  | .extent => view.extent ≠ none
  | .swizzle => view.swizzle ≠ none
  | .cluster => OfCluster view

/-- A rejection is listed exactly when the entry at its position has the unsupported part. -/
def RejectionsExpected : Prop :=
  ∀ (State In Out : Type) (layout : Layout State In Out) (index : ℕ) (feature : Feature),
    (⟨.input, index, feature⟩ ∈ layout.rejections ↔
      ∃ view, layout.inputs[index]? = some view ∧ Describes view feature) ∧
    (⟨.output, index, feature⟩ ∈ layout.rejections ↔
      ∃ view, layout.outputs[index]? = some view ∧ Describes view feature)

/-- A layout is accepted when nothing is rejected, and the error lists all rejections. -/
def CheckExpected : Prop :=
  ∀ (State In Out : Type) (layout : Layout State In Out),
    (layout.check = .ok () ↔ layout.rejections = []) ∧
    ∀ errors, layout.check = .error errors → errors = layout.rejections ∧ errors ≠ []

/-- The notation of the specifications, one entry of each kind after a supported one. -/
def NotationRejected : Prop :=
  let layout : Option (Layout Unit ℚ ℚ) := with (map, X, p, n)
    {
      inputs := [ { tensor := input var := X layout := n },
        { tensor := input var := map box := (64, 128) extent := (n, 7) swizzle := 128 layout := n },
        { tmap := map box := (64, 1) swizzle := 0 },
        { cluster := (1, 2, 1) } ]
      outputs := [ { tensor := output var := p layout := n },
        { tensor := output var := map box := (64, 128) swizzle := 128 layout := n } ] }
  layout.map (·.check.toOption) = some none ∧
  layout.map (·.rejections) = some
    [⟨.input, 1, .box⟩, ⟨.input, 1, .extent⟩, ⟨.input, 1, .swizzle⟩, ⟨.input, 2, .tmap⟩,
     ⟨.input, 2, .swizzle⟩, ⟨.input, 3, .cluster⟩, ⟨.output, 1, .box⟩, ⟨.output, 1, .swizzle⟩]

/-- No program is verified against a specification with an unsupported entry at any size. -/
def UnsupportedNeverVerified : Prop :=
  ∀ (S : MemSpec) (sizes : S.Sizes) (layout : Layout (S.State sizes) (S.In sizes) (S.Out sizes)),
    (S.spec sizes).Layout = some layout →
    ((∃ view ∈ layout.inputs, ∃ feature, Describes view feature) ∨
      ∃ view ∈ layout.outputs, ∃ feature, Describes view feature) →
    (∃ first rest, S.check sizes = .error (first :: rest)) ∧
      ∀ target program entry, ¬S.Verified ℚ target program entry

end AMDGPU.Lowering.Contract
