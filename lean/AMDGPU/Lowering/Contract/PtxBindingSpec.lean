import AMDGPU.Lowering.Contract.BindingSpec
import AMDGPU.Lowering.PtxBinding

/-!
Expected behaviour of the AMDGPU binding of a PTX kernel's source variables: every name has the value that the PTX launch gives it.

`Ptx.Launch` is what a PTX launch gives the names of a binding. `Passes` says that an AMDGPU dispatch gets the same arguments.
-/

namespace AMDGPU.Lowering.Contract

open Lean (Json)
open Spec Spec.Numerics

variable {𝕜 : Type}

/-! ### The PTX side -/

/-- The part of a tensor map descriptor that a binding names. Strides are those of dimensions 1, 2, …, in bytes. -/
structure Descriptor where
  base : ℕ
  strides : List ℕ
  dims : List ℕ

/-- What a PTX launch gives the names of a binding. -/
structure Ptx.Launch (𝕜 : Type) where
  /-- the value of a type at a byte offset of a parameter -/
  param : String → ℕ → SrcType → Option (SrcValue 𝕜)
  descriptor : String → ℕ → Option Descriptor
  grid : Extent
  /-- absent where the launch does not say it -/
  block : Option Extent
  cluster : Extent
  gridId : ℕ

/-- A stride in elements, or an extent. -/
def Ptx.Launch.count (launch : Ptx.Launch 𝕜) (name : String) (offset : ℕ) : Ptx.Field → Option ℕ
  | .base => none
  | .stride k elementBytes => do
    let bytes ← (← launch.descriptor name offset).strides[k]?
    if elementBytes = 0 then none else some (bytes / elementBytes)
  | .dim k => do (← launch.descriptor name offset).dims[k]?

/-- The value that a PTX launch gives a variable. -/
def Ptx.Launch.value [RatCast 𝕜] (launch : Ptx.Launch 𝕜) : Ptx.Var → Option (SrcValue 𝕜)
  | .param name offset type => launch.param name offset type
  | .descriptor name offset .base (.pointer target) =>
    (launch.descriptor name offset).map fun map => .pointer map.base target
  | .descriptor _ _ .base _ => none
  | .descriptor name offset field _ => (launch.count name offset field).map fun count => .int count
  | .compileTime value => some (.int value)
  | .compileTimeReal value => some (.real (.ofReal (value : 𝕜)))
  | .compileTimeString name => some (.str name)
  | .launch (.grid axis) => some (.int (launch.grid.along axis))
  | .launch (.block axis) => launch.block.map fun extent => .int (extent.along axis)
  | .launch (.cluster axis) => some (.int (launch.cluster.along axis))
  | .launch .gridId => some (.int launch.gridId)

/-- The names of the launch in every PTX binding. -/
def ptxLaunchNames : List (String × Ptx.Var) :=
  [("gridDim.x", .launch (.grid .x)), ("gridDim.y", .launch (.grid .y)), ("gridDim.z", .launch (.grid .z)),
   ("blockDim.x", .launch (.block .x)), ("blockDim.y", .launch (.block .y)), ("blockDim.z", .launch (.block .z)),
   ("clusterDim.x", .launch (.cluster .x)), ("clusterDim.y", .launch (.cluster .y)), ("clusterDim.z", .launch (.cluster .z)),
   ("gridid", .launch .gridId)]

/-- The whole bytes of a number, if it has whole bytes. -/
def wholeBytes : SrcType → Option ℕ
  | .float format =>
    if (1 + format.ebits + format.mbits) % 8 = 0 then some ((1 + format.ebits + format.mbits) / 8) else none
  | .int width _ => some width.bytes
  | _ => none

/-- The names that a pointer adds, whether it is a parameter or a descriptor's base. -/
def ptxElementNames : String × Ptx.Var → List (String × Ptx.Var)
  | (name, .param _ _ (.pointer target)) | (name, .descriptor _ _ .base (.pointer target)) =>
    (match target with
      | .float format => [(name ++ ".dtype", .compileTimeString format.name)]
      | _ => []) ++
    ((wholeBytes target).map fun bytes => (name ++ ".elementBytes", .compileTime bytes)).toList
  | _ => []

/-- The binding of the variables of a PTX binding file. -/
def ptxBinding (vars : List (String × Ptx.Var)) : String → Option Ptx.Var :=
  fun name => (vars ++ vars.flatMap ptxElementNames ++ ptxLaunchNames).lookup name

/-! ### The same launch -/

/-- The value at `offset` of the kernarg segment. -/
def argumentValue [RatCast 𝕜] (L : Dispatch) (offset : ℕ) (type : SrcType) : Option (SrcValue 𝕜) :=
  MemRead.load L.kernarg offset type

/-- The dispatch gets a variable as the PTX launch does. What the PTX launch lacks has no argument. -/
def PassesVar [RatCast 𝕜] (placement : Placement) (launch : Ptx.Launch 𝕜) (L : Dispatch) : Ptx.Var → Prop
  | .param name offset type => launch.param name offset type =
      (placement.param name offset).bind fun place => argumentValue L place type
  | .descriptor name offset .base (.pointer target) =>
      (launch.descriptor name offset).map (fun map => SrcValue.pointer map.base target) =
        (placement.base name offset).bind fun place => argumentValue (𝕜 := 𝕜) L place (.pointer target)
  | .descriptor _ _ .base _ => True
  | .descriptor name offset field _ =>
      (launch.count name offset field).map (fun count => SrcValue.int count) =
        (placement.count name offset field).bind fun argument =>
          argumentValue (𝕜 := 𝕜) L argument.offset (.int argument.width argument.signed)
  | .launch (.grid _) => launch.grid = L.groups
  | .launch (.block _) => launch.block = some L.groupSize
  | .launch (.cluster _) => launch.cluster = placement.cluster
  | .launch .gridId => launch.gridId = L.dispatchId.toNat
  | _ => True

def Passes [RatCast 𝕜] (binding : String → Option Ptx.Var) (placement : Placement) (launch : Ptx.Launch 𝕜) (L : Dispatch) :
    Prop :=
  ∀ name var, binding name = some var → PassesVar placement launch L var

/-- Every name has the value that the PTX launch gives it, and a name without a PTX value has none. -/
def PtxValuesExpected : Prop :=
  ∀ {𝕜 : Type} [Field 𝕜] (binding : String → Option Ptx.Var) (placement : Placement) (launch : Ptx.Launch 𝕜) (L : Dispatch),
    Passes binding placement launch L →
    ∀ name, srcVar (𝕜 := 𝕜) (Binding.ofPtx placement binding) L name = (binding name).bind launch.value

/-- A parameter block of `size` bytes, where each parameter starts, and the variables that lie in it. A PTX launch that passes it
gives each variable the value of its bytes. -/
structure BlockPassed [RatCast 𝕜] (vars : List Ptx.Var) (launch : Ptx.Launch 𝕜) (block : Memory) (start : String → Option ℕ)
    (size : ℕ) : Prop where
  inside : ∀ name offset type, .param name offset type ∈ vars → ∀ first, start name = some first →
    ∀ width, type.width? = some width → first + offset + width.bytes ≤ size
  value : ∀ name offset type, .param name offset type ∈ vars →
    launch.param name offset type = (start name).bind fun first => MemRead.load block (first + offset) type

/-- Every launch has a dispatch that gets the same arguments: the parameter block as it is, and behind it the base addresses,
strides and extents of the descriptors. They and the number of the launch have at most 64 bits. -/
def PtxPassedExpected : Prop :=
  ∀ {𝕜 : Type} [Field 𝕜] (vars : List (String × Ptx.Var)) (launch : Ptx.Launch 𝕜) (block : Memory) (start : String → Option ℕ)
    (size : ℕ) (extent : Extent), BlockPassed (vars.map Prod.snd) launch block start size → launch.block = some extent →
    (∀ name offset map, launch.descriptor name offset = some map →
      map.base < 2 ^ 64 ∧ (∀ bytes ∈ map.strides, bytes < 2 ^ 64) ∧ ∀ count ∈ map.dims, count < 2 ^ 64) →
    launch.gridId < 2 ^ 64 →
    ∃ placement L, Passes (ptxBinding vars) placement launch L

/-! ### Binding files -/

/-- The formats that a PTX binding file writes. -/
def ptxFormats : List FloatFormat := [.fp16, .bf16, .fp32, ⟨11, 52, 1023, .ieee⟩, .e4m3fn, .e5m2]

/-- A type that a PTX binding file writes. -/
inductive PtxWritten : SrcType → Prop
  | float {format} (known : format ∈ ptxFormats) : PtxWritten (.float format)
  | int (width : Width) (signed : Bool) : PtxWritten (.int width signed)
  | bool : PtxWritten .bool
  | pointer {type} (target : PtxWritten type) : PtxWritten (.pointer type)

/-- The type of a variable, if it has one. -/
def _root_.AMDGPU.Lowering.Ptx.Var.type? : Ptx.Var → Option SrcType
  | .param _ _ type | .descriptor _ _ _ type => some type
  | _ => none

/-- The variables placed one by one have the binding that places every name of the PTX one: the names that pointers add, also the
base addresses of descriptors, and those of the launch and its clusters. -/
def PtxFileExpected : Prop :=
  ∀ (placement : Placement) (vars : List (String × Ptx.Var)) (placed : List (String × SrcVar)),
    (∀ var ∈ vars, ∀ type, var.2.type? = some type → PtxWritten type) → placeVars placement vars = some placed →
    Binding.ofVars placed = Binding.ofPtx placement (ptxBinding vars)

/-- Each type of a PTX binding file can be written in one for each target, so each placed variable can. `e4m3fn` and `e5m2ocp` are
the formats of PTX on both targets. -/
def PtxTypesWrittenExpected : Prop :=
  ∀ (target : Target) (type : SrcType), PtxWritten type → ∃ json, WrittenAs target json type ∧
    ∀ offset : ℕ, readVar target (.mkObj [("kernarg", .num offset), ("srcType", json)]) = .ok (.kernarg offset type)

/-! ### Examples -/

/-- CUTLASS's `tma_load_a` and the arguments of an AMDGPU kernel in its place: the address at 0, the stride at 8 and the extent at
12. The PTX stride is 4096 bytes of `bf16`. -/
def PtxExampleExpected : Prop :=
  let vars : List (String × Ptx.Var) :=
    [("ptr_A", .descriptor "params" 32 .base (.pointer (.float .bf16))),
     ("dA[0]", .descriptor "params" 32 (.stride 0 2) (.int .w64 true)),
     ("shape_A", .descriptor "params" 32 (.dim 1) (.int .w64 true))]
  let placement : Placement :=
    { param := fun _ _ => none
      base := fun _ _ => some 0
      count := fun _ _ field => match field with
        | .stride .. => some ⟨8, .w32, true⟩
        | _ => some ⟨12, .w32, true⟩
      cluster := ⟨2, 1, 1⟩ }
  let bound := Binding.ofPtx placement (ptxBinding vars)
  bound "ptr_A" = some (.kernarg 0 (.pointer (.float .bf16))) ∧ bound "ptr_A.dtype" = some (.compileTimeString "bf16") ∧
  bound "ptr_A.elementBytes" = some (.compileTime 2) ∧ bound "dA[0]" = some (.kernarg 8 (.int .w32 true)) ∧
  bound "shape_A" = some (.kernarg 12 (.int .w32 true)) ∧ bound "clusterDim.x" = some (.compileTime 2) ∧
  bound "clusterDim.y" = some (.compileTime 1) ∧ bound "gridDim.x" = some (.dispatch (.groups .x)) ∧ bound "dA[1]" = none ∧
  (Ptx.Launch.value (𝕜 := ℚ) ⟨fun _ _ _ => none, fun _ _ => some ⟨4096, [4096], [2048, 7]⟩, ⟨1, 1, 1⟩, none, ⟨2, 1, 1⟩, 0⟩
    (.descriptor "params" 32 (.stride 0 2) (.int .w64 true))) = some (.int 2048)

end AMDGPU.Lowering.Contract
