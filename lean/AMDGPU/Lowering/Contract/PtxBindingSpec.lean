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
  | .descriptor name offset field type =>
      (launch.count name offset field).map (fun count => SrcValue.int count) =
        (placement.count name offset field type).bind fun argument =>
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

/-- A parameter block of `size` bytes with the arguments `args`, where each parameter starts, and the variables that lie in it.
Each lies in one argument. A PTX launch that passes the block gives each variable the value of its bytes. -/
structure BlockPassed [RatCast 𝕜] (vars : List Ptx.Var) (launch : Ptx.Launch 𝕜) (block : Memory) (start : String → Option ℕ)
    (args : List Launch.Arg) (size : ℕ) : Prop where
  within : ∀ arg ∈ args, arg.offset + arg.size ≤ size
  inside : ∀ name offset type, .param name offset type ∈ vars → ∀ first, start name = some first →
    ∀ width, type.width? = some width → ∃ arg ∈ args, arg.offset ≤ first + offset ∧
      first + offset + width.bytes ≤ arg.offset + arg.size
  value : ∀ name offset type, .param name offset type ∈ vars →
    launch.param name offset type = (start name).bind fun first => MemRead.load block (first + offset) type

/-- The type of a variable, if it has one. -/
def _root_.AMDGPU.Lowering.Ptx.Var.type? : Ptx.Var → Option SrcType
  | .param _ _ type | .descriptor _ _ _ type => some type
  | _ => none

/-- Every launch has a dispatch that gets the same arguments: the parameter block as it is, and behind it eight bytes for each
base address, stride and extent of a descriptor. They and the number of the launch have at most 64 bits. Each variable that has
an argument lies in one of these, as the reader of a binding file demands. -/
def PtxPassedExpected : Prop :=
  ∀ {𝕜 : Type} [Field 𝕜] (vars : List (String × Ptx.Var)) (launch : Ptx.Launch 𝕜) (block : Memory) (start : String → Option ℕ)
    (args : List Launch.Arg) (size : ℕ) (extent : Extent), BlockPassed (vars.map Prod.snd) launch block start args size →
    launch.block = some extent →
    (∀ name offset map, launch.descriptor name offset = some map →
      map.base < 2 ^ 64 ∧ (∀ bytes ∈ map.strides, bytes < 2 ^ 64) ∧ ∀ count ∈ map.dims, count < 2 ^ 64) →
    launch.gridId < 2 ^ 64 →
    ∃ placement L, ∃ fields : ℕ, Passes (ptxBinding vars) placement launch L ∧
      ∀ var ∈ vars, (∀ type, var.2.type? = some type → PtxWritten type) → ∀ placed, var.2.place placement = some placed →
        placed.fits (args ++ (List.range fields).map fun k => ⟨size + 8 * k, 8⟩) = true

/-! ### Binding files -/

/-- The variables placed one by one have the binding that places every name of the PTX one: the names that pointers add, also the
base addresses of descriptors, and those of the launch and its clusters. -/
def PtxFileExpected : Prop :=
  ∀ (placement : Placement) (vars : List (String × Ptx.Var)) (placed : List (String × SrcVar)),
    (∀ var ∈ vars, ∀ type, var.2.type? = some type → PtxWritten type) → placeVars placement vars = some placed →
    Binding.ofVars placed = Binding.ofPtx placement (ptxBinding vars)

/-- The PTX variable that an entry of a binding file for AMDGPU stands for. A field of a descriptor is the field of the same
name, offset and kind. The bytes of a plain argument are those of some parameter, which the entry does not name. -/
inductive StandsFor (target : Target) (json : Json) : Ptx.Var → Prop
  | descriptor {descriptor} (is : IsDescriptor target json descriptor) :
      StandsFor target json (.descriptor descriptor.name descriptor.byteOffset descriptor.field descriptor.type)
  | argument {name place offset type} (plain : Lacks json "tensorMap") (reads : ReadsVar target json (.kernarg offset type)) :
      StandsFor target json (.param name place type)
  | compileTime {value} (reads : ReadsVar target json (.compileTime value)) : StandsFor target json (.compileTime value)
  | compileTimeReal {value} (reads : ReadsVar target json (.compileTimeReal value)) :
      StandsFor target json (.compileTimeReal value)
  | compileTimeString {name} (reads : ReadsVar target json (.compileTimeString name)) :
      StandsFor target json (.compileTimeString name)

/-- The placement puts what each entry stands for where the entry says. -/
def FilePlaced (target : Target) (written : List (String × Json)) (placement : Placement) (vars : List (String × Ptx.Var)) :
    Prop :=
  List.Forall₂ (fun source var => var.1 = source.1 ∧ StandsFor target source.2 var.2 ∧
    ∀ read, ReadsVar target source.2 read → var.2.place placement = some read) written vars

/-- A binding that is read is the one that a placement gives the PTX variables of the file. With the extents of a cluster it has
every name. Without them it has every name but those of the cluster, which are then unbound. The types of plain arguments are those
that PTX has, so the FNUZ formats, which no PTX variable has, are left out. -/
def PtxReadExpected : Prop :=
  ∀ (target : Target) (args : List Launch.Arg) (json : Json) (kernel : Option String) (entry : Json)
    (written : Std.TreeMap.Raw String Json) (binding : Binding),
    EntryOf json kernel entry → entry.getObjVal? "vars" = .ok (.obj written) →
    Binding.ofJson target args json kernel = .ok binding →
    (∀ source ∈ written.toList, Lacks source.2 "tensorMap" → ∀ offset type, ReadsVar target source.2 (.kernarg offset type) →
      PtxWritten type) →
    (∀ x y z : ℕ, ClusterOf entry [("clusterDim.x", .compileTime x), ("clusterDim.y", .compileTime y),
        ("clusterDim.z", .compileTime z)] →
      ∃ placement vars, FilePlaced target written.toList placement vars ∧ placement.cluster = ⟨x, y, z⟩ ∧
        binding = Binding.ofPtx placement (ptxBinding vars)) ∧
    (Lacks entry "clusterDim" → ∃ placement vars, FilePlaced target written.toList placement vars ∧ ∀ name,
      ((∃ axis, ptxBinding vars name = some (.launch (.cluster axis))) → binding name = none) ∧
      ((∀ axis, ptxBinding vars name ≠ some (.launch (.cluster axis))) →
        binding name = Binding.ofPtx placement (ptxBinding vars) name))

/-! ### A launch with the arguments of a file -/

/-- What a launch gives a field of a descriptor, if the field exists. -/
def Ptx.Launch.number (launch : Ptx.Launch 𝕜) (name : String) (offset : ℕ) : Ptx.Field → Option ℕ
  | .base => (launch.descriptor name offset).map Descriptor.base
  | field => launch.count name offset field

/-- The argument can hold the number: a signed one of `n` bits those below `2 ^ (n - 1)`. -/
def Holds : SrcType → ℕ → Prop
  | .int width signed, number => number < 2 ^ (if signed then width.bits - 1 else width.bits)
  | .pointer _, number => number < 2 ^ 64
  | _, _ => False

/-- `Holds` is exact: some launch passes the number in the argument just where it holds it. -/
def HoldsExpected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] (offset number : ℕ),
    (∀ width signed, (∃ L : Dispatch, argumentValue (𝕜 := 𝕜) L offset (.int width signed) = some (.int number)) ↔
      Holds (.int width signed) number) ∧
    ∀ target, (∃ L : Dispatch, argumentValue (𝕜 := 𝕜) L offset (.pointer target) = some (.pointer number target)) ↔
      Holds (.pointer target) number

/-- The launch and the dispatch are the same one. Its grid and its number are those of the dispatch, as is the block where the launch
says it. Each field of a descriptor exists, and its argument can hold it. -/
structure SameLaunch (target : Target) (written : List (String × Json)) (launch : Ptx.Launch 𝕜) (start : Dispatch) : Prop where
  grid : launch.grid = start.groups
  block : ∀ extent, launch.block = some extent → extent = start.groupSize
  gridId : launch.gridId = start.dispatchId.toNat
  fields : ∀ source ∈ written, ∀ descriptor, IsDescriptor target source.2 descriptor →
    ∃ number, launch.number descriptor.name descriptor.byteOffset descriptor.field = some number ∧ Holds descriptor.argument number

/-- The launch has what the entries of a file ask for. Each plain argument of the dispatch has the value of the parameter it stands
for. -/
structure Asked [RatCast 𝕜] (target : Target) (written : List (String × Json)) (vars : List (String × Ptx.Var))
    (launch : Ptx.Launch 𝕜) (start : Dispatch) : Prop extends SameLaunch target written launch start where
  plain : List.Forall₂ (fun source var => ∀ name place type offset, var.2 = .param name place type →
    ReadsVar target source.2 (.kernarg offset type) → launch.param name place type = argumentValue start offset type) written vars

/-- A file that is read has a dispatch for every launch that has what it asks for, with the arguments where the file says. It is the
given one but for the bytes of the arguments with fields of descriptors, and stays one that the ABI allows. Every name that the file
binds has its PTX value there. A block that the PTX launch does not say has no PTX value, and a cluster has the extents that the
program is compiled for, so the launch has to have them. -/
def PtxLaunchExpected : Prop :=
  ∀ {𝕜 : Type} [Field 𝕜] (target : Target) (args : List Launch.Arg) (json : Json) (kernel : Option String) (entry : Json)
    (written : Std.TreeMap.Raw String Json) (binding : Binding) (vars : List (String × Ptx.Var)) (launch : Ptx.Launch 𝕜)
    (start : Dispatch),
    EntryOf json kernel entry → entry.getObjVal? "vars" = .ok (.obj written) → Binding.ofJson target args json kernel = .ok binding →
    List.Forall₂ (fun source var => var.1 = source.1 ∧ StandsFor target source.2 var.2) written.toList vars →
    (∀ var ∈ vars, ∀ type, var.2.type? = some type → PtxWritten type) → Asked target written.toList vars launch start →
    ∃ kernarg : Memory, let L := { start with kernarg := kernarg }
      (∀ address, (∀ source ∈ written.toList, ∀ descriptor, IsDescriptor target source.2 descriptor → ¬Covers descriptor.var address) →
        kernarg address = start.kernarg address) ∧
      (∀ abi, start.Legal abi → (∀ hidden ∈ abi.hidden, ∀ arg ∈ args,
          hidden.2 + (match hidden.1 with | .blockCount _ => 4 | _ => 2) ≤ arg.offset ∨ arg.offset + arg.size ≤ hidden.2) →
        L.Legal abi) ∧
      ∀ name, (∀ axis, ptxBinding vars name = some (.launch (.block axis)) → launch.block ≠ none) →
        (∀ axis, ptxBinding vars name = some (.launch (.cluster axis)) →
          ClusterOf entry [("clusterDim.x", .compileTime launch.cluster.x), ("clusterDim.y", .compileTime launch.cluster.y),
            ("clusterDim.z", .compileTime launch.cluster.z)]) →
        srcVar (𝕜 := 𝕜) binding L name = (ptxBinding vars name).bind launch.value

/-- The entry is a plain argument for a parameter that starts at `first`, and has byte `byte` of the PTX parameters at `address`. -/
def Takes (target : Target) (first : String → Option ℕ) (pair : (String × Json) × (String × Ptx.Var)) (address byte : ℕ) : Prop :=
  ∃ name place type offset start, pair.2.2 = .param name place type ∧ ReadsVar target pair.1.2 (.kernarg offset type) ∧
    first name = some start ∧ Covers (.kernarg offset type) address ∧ byte = start + place + (address - offset)

/-- The PTX launch passes the bytes `block`. Each parameter that a variable names exists and starts at `first`, and the variable has the
value of its bytes. Where two plain arguments share a byte, the bytes of their parameters are equal there. -/
structure PlainPassed [RatCast 𝕜] (target : Target) (written : List (String × Json)) (vars : List (String × Ptx.Var))
    (launch : Ptx.Launch 𝕜) (block : Memory) (first : String → Option ℕ) : Prop where
  value : ∀ var ∈ vars, ∀ name place type, var.2 = .param name place type →
    ∃ start, first name = some start ∧ launch.param name place type = MemRead.load block (start + place) type
  agree : ∀ one ∈ written.zip vars, ∀ other ∈ written.zip vars, ∀ address a b,
    Takes target first one address a → Takes target first other address b → block a = block b

/-- `PtxLaunchExpected` from the bytes of the PTX parameters. The plain arguments get the bytes of the parameters with the names of
their variables, so `Asked.plain` is no premise. -/
def PtxArgumentsExpected : Prop :=
  ∀ {𝕜 : Type} [Field 𝕜] (target : Target) (args : List Launch.Arg) (json : Json) (kernel : Option String) (entry : Json)
    (written : Std.TreeMap.Raw String Json) (binding : Binding) (vars : List (String × Ptx.Var)) (launch : Ptx.Launch 𝕜)
    (start : Dispatch) (block : Memory) (first : String → Option ℕ),
    EntryOf json kernel entry → entry.getObjVal? "vars" = .ok (.obj written) → Binding.ofJson target args json kernel = .ok binding →
    List.Forall₂ (fun source var => var.1 = source.1 ∧ StandsFor target source.2 var.2) written.toList vars →
    (∀ var ∈ vars, ∀ type, var.2.type? = some type → PtxWritten type) → SameLaunch target written.toList launch start →
    PlainPassed target written.toList vars launch block first →
    ∃ kernarg : Memory, let L := { start with kernarg := kernarg }
      (∀ address, (∀ source ∈ written.toList, ∀ read, ReadsVar target source.2 read → ¬Covers read address) →
        kernarg address = start.kernarg address) ∧
      (∀ abi, start.Legal abi → (∀ hidden ∈ abi.hidden, ∀ arg ∈ args,
          hidden.2 + (match hidden.1 with | .blockCount _ => 4 | _ => 2) ≤ arg.offset ∨ arg.offset + arg.size ≤ hidden.2) →
        L.Legal abi) ∧
      ∀ name, (∀ axis, ptxBinding vars name = some (.launch (.block axis)) → launch.block ≠ none) →
        (∀ axis, ptxBinding vars name = some (.launch (.cluster axis)) →
          ClusterOf entry [("clusterDim.x", .compileTime launch.cluster.x), ("clusterDim.y", .compileTime launch.cluster.y),
            ("clusterDim.z", .compileTime launch.cluster.z)]) →
        srcVar (𝕜 := 𝕜) binding L name = (ptxBinding vars name).bind launch.value

/-- `PlainPassed.agree` leaves out no launch that an integer, a Boolean or a pointer argument can have: one with the value of the bytes at
`source` has these bytes. So arguments that share a byte of the segment have one value there. -/
def PlainBytesExpected : Prop :=
  ∀ {𝕜 : Type} [Field 𝕜] (L : Dispatch) (block : Memory) (offset source : ℕ) (type : SrcType), (∀ format, type ≠ .float format) →
    argumentValue (𝕜 := 𝕜) L offset type = MemRead.load block source type →
    ∀ address, Covers (.kernarg offset type) address → L.kernarg address = block (source + (address - offset))

/-- Every field that has a value in PTX can be written for an argument at any place. A stride or an extent can have an argument that
holds every number of 64 bits. -/
def PtxFieldWrittenExpected : Prop :=
  ∀ (target : Target) (name : String) (byteOffset offset : ℕ) (field : Ptx.Field) (type : SrcType), HasArgument field type →
    ∃ json, IsDescriptor target json ⟨name, byteOffset, field, offset, type, if field = .base then type else .int .w64 false⟩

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
      count := fun _ _ field _ => match field with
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

/-- An extent of 256 for a variable of type `bool`, which PTX passes as any other. An unsigned byte holds 255 and not 256, a signed one
127 and not 128, and 64 bits hold both. -/
def HoldsExample : Prop :=
  Ptx.Launch.value (𝕜 := ℚ) ⟨fun _ _ _ => none, fun _ _ => some ⟨4096, [4096], [2048, 256]⟩, ⟨1, 1, 1⟩, none, ⟨1, 1, 1⟩, 0⟩
    (.descriptor "params" 32 (.dim 1) .bool) = some (.int 256) ∧
  Holds (.int .w8 false) 255 ∧ ¬Holds (.int .w8 false) 256 ∧ Holds (.int .w8 true) 127 ∧ ¬Holds (.int .w8 true) 128 ∧
  Holds (.int .w64 false) 256

end AMDGPU.Lowering.Contract
