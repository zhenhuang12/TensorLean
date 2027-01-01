import AMDGPU.Lowering.Lower

/-!
How the source variables that a PTX binding binds are bound in an AMDGPU launch of the same source.

`Ptx.Var` is a variable of a PTX binding without its PTX types. Two of its kinds have no AMDGPU counterpart as they are. A field
of a tensor map descriptor is an explicit argument of an AMDGPU kernel: the base address, a stride in elements or an extent. A
cluster is a box of workgroups that the program itself treats as one, so its extent is fixed when the kernel is compiled.

`Placement` says where the host puts what a PTX launch passes. `Ptx.Var.place` is the AMDGPU variable of each PTX one.
`tests/amdgpu/PtxBinding.lean` proves that `Ptx.Var` and its values are those of `Spec.Lowering.Binding`.
-/

namespace AMDGPU.Lowering

open Spec.Numerics (FloatFormat)

namespace Ptx

/-- A field of a tensor map descriptor. A stride is that of dimension `k + 1`, in elements of `elementBytes` bytes. -/
inductive Field where
  | base
  | stride (k elementBytes : ℕ)
  | dim (k : ℕ)
  deriving DecidableEq

/-- The special registers that every PTX binding names. -/
inductive LaunchVar where
  | grid (axis : Axis)
  | block (axis : Axis)
  | cluster (axis : Axis)
  | gridId
  deriving DecidableEq

/-- A variable of a PTX binding. A parameter's bytes start at `byteOffset` of the `.param` called `name`. -/
inductive Var where
  | param (name : String) (byteOffset : ℕ) (type : SrcType)
  | descriptor (name : String) (byteOffset : ℕ) (field : Field) (type : SrcType)
  | compileTime (value : ℤ)
  | compileTimeReal (value : ℚ)
  | compileTimeString (name : String)
  | launch (var : LaunchVar)
  deriving DecidableEq

end Ptx

/-- An explicit argument that holds an integer. -/
structure IntegerArgument where
  offset : ℕ
  width : Width
  signed : Bool

/-- Where the host puts what a PTX launch passes, by the name and the byte offset in PTX. -/
structure Placement where
  /-- the kernarg offset of a parameter's bytes -/
  param : String → ℕ → Option ℕ
  /-- the kernarg offset of a descriptor's base address -/
  base : String → ℕ → Option ℕ
  /-- the argument with a descriptor's stride or extent -/
  count : String → ℕ → Ptx.Field → Option IntegerArgument
  /-- the workgroups of a cluster, which the kernel is compiled for -/
  cluster : Extent

/-- The AMDGPU variable for a PTX one. A base that is no pointer and a stride in elements of no bytes have no value in PTX. -/
def Ptx.Var.place (placement : Placement) : Ptx.Var → Option SrcVar
  | .param name offset type => (placement.param name offset).map (.kernarg · type)
  | .descriptor name offset .base (.pointer target) => (placement.base name offset).map (.kernarg · (.pointer target))
  | .descriptor _ _ .base _ | .descriptor _ _ (.stride _ 0) _ => none
  | .descriptor name offset field _ =>
    (placement.count name offset field).map fun argument => .kernarg argument.offset (.int argument.width argument.signed)
  | .compileTime value => some (.compileTime value)
  | .compileTimeReal value => some (.compileTimeReal value)
  | .compileTimeString name => some (.compileTimeString name)
  | .launch (.grid axis) => some (.dispatch (.groups axis))
  | .launch (.block axis) => some (.dispatch (.groupSize axis))
  | .launch (.cluster axis) => some (.compileTime (placement.cluster.along axis))
  | .launch .gridId => some (.dispatch .dispatchId)

/-- The AMDGPU binding of the names that a PTX binding binds. -/
def Binding.ofPtx (placement : Placement) (binding : String → Option Ptx.Var) : Binding :=
  fun srcName => (binding srcName).bind (Ptx.Var.place placement)

/-- What a binding file for AMDGPU has for the variables of a PTX binding file. The extents of a cluster are entries of their own.
Nothing where a variable has no argument. -/
def placeVars (placement : Placement) (vars : List (String × Ptx.Var)) : Option (List (String × SrcVar)) :=
  (vars.mapM fun (var : String × Ptx.Var) => (var.2.place placement).map (var.1, ·)).map (· ++
    [("clusterDim.x", .compileTime placement.cluster.x), ("clusterDim.y", .compileTime placement.cluster.y),
      ("clusterDim.z", .compileTime placement.cluster.z)])

end AMDGPU.Lowering
