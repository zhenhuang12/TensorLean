import AMDGPU.Lowering.Lower

/-!
Entries of a specification that describe hardware AMDGPU does not have: tensor maps, with their box,
extents and swizzle, and clusters of workgroups. They are rejected with their position in the
layout. The other fields of an entry are lowered by `AMDGPU.Lowering.Lower` and `MemSpec`.
-/

namespace AMDGPU.Lowering

open Spec

inductive Feature
  | box | extent | swizzle
  /-- a tensor map stated alone (`{ tmap := … }`), which places no element -/
  | tmap
  /-- the extent of a cluster of workgroups -/
  | cluster
  deriving DecidableEq, Repr

inductive Side | input | output
  deriving DecidableEq, Repr

/-- An unsupported part of entry `index`, from 0, of a layout's inputs or outputs. -/
structure Rejection where
  side : Side
  index : ℕ
  feature : Feature
  deriving DecidableEq, Repr

/-- The source variables that hold a cluster's extent. -/
def clusterNames : List String := ["clusterDim.x", "clusterDim.y", "clusterDim.z"]

/-- Whether an expression reads the extent of a cluster. -/
def readsCluster : Layout.Expr → Bool
  | .var name => clusterNames.contains name
  | .lit _ => false
  | .get a b | .add a b | .sub a b | .mul a b | .div a b | .mod a b | .lt a b | .le a b | .eq a b
  | .ne a b | .and a b | .or a b | .pow a b => readsCluster a || readsCluster b
  | .ite a b c => readsCluster a || readsCluster b || readsCluster c
  | .not a | .as _ a => readsCluster a

/-- Whether an entry of the tensor satisfies `test`. -/
def anyEntry {α : Type} (test : α → Bool) : (shape : Shape) → shape.Tensor α → Bool
  | .scalar, x => test x
  | .dim size rest, x => (List.finRange size).any fun i => anyEntry test (rest i) (x i)

/-- The parts of an entry that have no AMDGPU counterpart. -/
def unsupported {T : Type} (view : TensorLayout T) : List Feature :=
  (if view.box.isSome then [if view.f_layout.isSome then .box else .tmap] else []) ++
  (if view.extent.isSome then [.extent] else []) ++
  (if view.swizzle.isSome then [.swizzle] else []) ++
  (if anyEntry readsCluster _ view.var || view.f_layout.any (anyEntry readsCluster _) ||
    view.allocated.any fun given => readsCluster given.1 || readsCluster given.2 then [.cluster] else [])

def rejectionsIn {T : Type} (side : Side) (views : List (TensorLayout T)) : List Rejection :=
  views.zipIdx.flatMap fun place => (unsupported place.1).map (⟨side, place.2, ·⟩)

/-- Every unsupported part of a layout, with its position. -/
def _root_.Spec.Layout.rejections {State In Out : Type} (layout : Layout State In Out) :
    List Rejection :=
  rejectionsIn .input layout.inputs ++ rejectionsIn .output layout.outputs

def _root_.Spec.Layout.check {State In Out : Type} (layout : Layout State In Out) :
    Except (List Rejection) Unit :=
  if layout.rejections = [] then .ok () else .error layout.rejections

end AMDGPU.Lowering
