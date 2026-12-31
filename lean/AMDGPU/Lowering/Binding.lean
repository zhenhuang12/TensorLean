import AMDGPU.Frontend.Launch
import AMDGPU.Lowering.FloatFormat
import Lean.Data.Json
import Spec.Attribute

/-!
Which part of an AMDGPU launch each source variable is. A code object describes its explicit
arguments by byte offset and size in the kernarg segment, so a binding uses offsets:

```
"DO"        ↦ kernarg 8 (pointer (float bf16))
"stride_ob" ↦ kernarg 24 (int w32 true)
"BLOCK_M"   ↦ compileTime 128
```

A field of a struct passed by value is bound at the struct's offset plus the field's.
-/

namespace AMDGPU.Lowering

open Lean (Json)
open Spec (SrcKernel)
open Spec.Numerics (FloatFormat)

inductive Width | w8 | w16 | w32 | w64
  deriving DecidableEq, Repr

def Width.bytes : Width → Nat
  | .w8 => 1 | .w16 => 2 | .w32 => 4 | .w64 => 8

def Width.bits (width : Width) : Nat := 8 * width.bytes

/-- The width of a stored format. Formats of other sizes have no address of their own. -/
def floatWidth? (format : FloatFormat) : Option Width :=
  match 1 + format.ebits + format.mbits with
  | 8 => some .w8 | 16 => some .w16 | 32 => some .w32 | 64 => some .w64 | _ => none

/-- A source variable's type. -/
inductive SrcType where
  | float (format : FloatFormat)
  | int (width : Width) (signed : Bool)
  | bool
  | pointer (target : SrcType)
  deriving DecidableEq

/-- The width of a stored value of this type. -/
def SrcType.width? : SrcType → Option Width
  | .float format => floatWidth? format
  | .int width _ => some width
  | .bool => some .w8
  | .pointer _ => some .w64

inductive Axis | x | y | z
  deriving DecidableEq, Repr

/-- Values of the dispatch itself, the same for every work-item. -/
inductive DispatchVar where
  /-- the number of workgroups -/
  | groups (axis : Axis)
  /-- the number of work-items of a workgroup -/
  | groupSize (axis : Axis)
  | dispatchId
  deriving DecidableEq

/-- Where the value of a source variable comes from. -/
inductive SrcVar where
  /-- the value of type `type` at `offset` bytes into the kernarg segment -/
  | kernarg (offset : Nat) (type : SrcType)
  | dispatch (var : DispatchVar)
  /-- fixed when the kernel is compiled -/
  | compileTime (value : ℤ)
  | compileTimeReal (value : ℚ)
  | compileTimeString (name : String)
  deriving DecidableEq

abbrev Binding := (srcName : String) → Option SrcVar

/-- The launch's own variables. A dispatch has no clusters of workgroups, so `clusterDim` is
unbound. -/
def dispatchVars : List (String × SrcVar) :=
  [("gridDim.x", .dispatch (.groups .x)), ("gridDim.y", .dispatch (.groups .y)),
   ("gridDim.z", .dispatch (.groups .z)), ("blockDim.x", .dispatch (.groupSize .x)),
   ("blockDim.y", .dispatch (.groupSize .y)), ("blockDim.z", .dispatch (.groupSize .z)),
   ("gridid", .dispatch .dispatchId)]

/-- The element type and size of a pointer argument: `Out.dtype` and `Out.elementBytes`. -/
def elementVars : String × SrcVar → List (String × SrcVar)
  | (srcName, .kernarg _ (.pointer (.float format))) =>
    (srcName ++ ".dtype", .compileTimeString (formatName format)) ::
      ((floatWidth? format).map fun width =>
        (srcName ++ ".elementBytes", .compileTime width.bytes)).toList
  | (srcName, .kernarg _ (.pointer (.int width _))) =>
    [(srcName ++ ".elementBytes", .compileTime width.bytes)]
  | _ => []

/-- The binding of a kernel's variables, with the variables every kernel has. -/
def Binding.ofVars (vars : List (String × SrcVar)) : Binding :=
  fun srcName => (vars ++ vars.flatMap elementVars ++ dispatchVars).lookup srcName

/-- A kernarg variable lies within one explicit argument of the code object. -/
def SrcVar.fits (args : List Launch.Arg) : SrcVar → Bool
  | .kernarg offset type =>
    match type.width? with
    | some width => args.any fun arg =>
      decide (arg.offset ≤ offset ∧ offset + width.bytes ≤ arg.offset + arg.size)
    | none => false
  | _ => true

/-! ### Reading

```
{"kernel": "_bwd_preprocess",
 "vars": {"DO": {"kernarg": 8, "srcType": {"pointer": {"float": "bf16"}}},
          "BLOCK_M": {"compileTime": 128}}}
```
A file of several kernels lists such entries under `kernels`. -/

/-- A format by the name `formatName` gives it, or by its short name. -/
def readFormat : Json → Except String FloatFormat
  | .str "f16" | .str "fp16" => .ok .fp16
  | .str "bf16" => .ok .bf16
  | .str "f32" | .str "fp32" => .ok .fp32
  | .str "f64" => .ok ⟨11, 52, 1023, .ieee⟩
  | .str "e4m3" | .str "e4m3fn" => .ok .e4m3fn
  | .str "e4m3fnuz" => .ok .e4m3fnuz
  | .str "e5m2" => .ok .e5m2
  | .str "e5m2fnuz" => .ok e5m2fnuz
  | json => .error s!"not a float format: {json}"

def readWidth (json : Json) : Except String Width := do
  match ← json.getNat? with
  | 8 => .ok .w8
  | 16 => .ok .w16
  | 32 => .ok .w32
  | 64 => .ok .w64
  | bits => .error s!"not a width: {bits}"

/-- A source type with at most `depth` pointers. -/
def readType : (depth : Nat) → Json → Except String SrcType
  | _, .str "bool" => .ok .bool
  | depth, json =>
    match json.getObjVal? "pointer", json.getObjVal? "float", json.getObjVal? "int" with
    | .ok target, _, _ =>
      match depth with
      | 0 => .error s!"too many pointers: {json}"
      | depth + 1 => (readType depth target).map .pointer
    | _, .ok format, _ => (readFormat format).map .float
    | _, _, .ok int => do
      return .int (← readWidth (← int.getObjVal? "width")) (← (← int.getObjVal? "signed").getBool?)
    | _, _, _ => .error s!"not a source type: {json}"

def readVar (json : Json) : Except String SrcVar :=
  if (json.getObjVal? "tensorMap").isOk then .error "tensor maps have no AMDGPU counterpart" else
  match json.getObjVal? "kernarg", json.getObjVal? "compileTime", json.getObjVal? "compileTimeReal",
    json.getObjVal? "compileTimeString" with
  | .ok offset, _, _, _ => do
    return .kernarg (← offset.getNat?) (← readType 8 (← json.getObjVal? "srcType"))
  | _, .ok value, _, _ => return .compileTime (← value.getInt?)
  | _, _, .ok (.num value), _ => .ok (.compileTimeReal (value.mantissa / 10 ^ value.exponent))
  | _, _, _, .ok (.str name) => .ok (.compileTimeString name)
  | _, _, _, _ => .error s!"not an AMDGPU variable: {json}"

/-- Read one variable and check it against the code object's arguments. -/
def readEntry (args : List Launch.Arg) (entry : String × Json) :
    Except String (String × SrcVar) :=
  match readVar entry.2 with
  | .error message => .error s!"{entry.1}: {message}"
  | .ok var =>
    if var.fits args then .ok (entry.1, var)
    else .error s!"{entry.1}: outside the kernel arguments of the code object"

/-- The variables of one kernel's entry. -/
def readVars (args : List Launch.Arg) (json : Json) : Except String (List (String × SrcVar)) :=
  match json.getObjVal? "vars" with
  | .ok (.obj vars) => vars.toList.mapM (readEntry args)
  | _ => .error "`vars` is not an object"

/-- The entry of `kernel` in a binding file. -/
def kernelEntry (json : Json) (kernel : String) : Except String Json :=
  let named (entry : Json) : Bool :=
    match entry.getObjVal? "kernel" with
    | .ok (.str name) => name == kernel
    | _ => false
  match json.getObjVal? "kernels" with
  | .ok (.arr entries) =>
    match entries.toList.filter named with
    | [entry] => .ok entry
    | [] => .error s!"no kernel {kernel}"
    | _ => .error s!"several kernels {kernel}"
  | _ => if named json then .ok json else .error s!"no kernel {kernel}"

def Binding.ofJson (args : List Launch.Arg) (json : Json) (kernel : String) :
    Except String Binding := do
  return .ofVars (← readVars args (← kernelEntry json kernel))

def readBinding (path : System.FilePath) (args : List Launch.Arg) (kernel : String) :
    IO Binding := do
  IO.ofExcept (Binding.ofJson args (← IO.ofExcept (Json.parse (← IO.FS.readFile path))) kernel)

/-! ### Source kernels -/

/-- The source kernel of each entry symbol of a code object. -/
abbrev NameBinding := (symbol : String) → Option SrcKernel

/-- `chars` without the namespaces a demangler prints as `(anonymous namespace)::`. -/
def dropAnonymous (chars : List Char) : List Char :=
  let anonymous := "(anonymous namespace)::".toList
  (List.range chars.length).foldl (fun kept _ =>
    match (List.range kept.length).find? fun k => anonymous.isPrefixOf (kept.drop k) with
    | some k => kept.take k ++ kept.drop (k + anonymous.length)
    | none => kept) chars

/-- The qualified name in a demangled signature: `flash::flash_fwd_kernel` in
`void flash::flash_fwd_kernel<…>(…)`. -/
def demangledName (signature : String) : String :=
  let chars := dropAnonymous signature.toList
  let chars := if "void ".toList.isPrefixOf chars then chars.drop 5 else chars
  String.ofList (chars.takeWhile fun c => c != '<' && c != '(' && c != ' ')

/-- A Triton code object has one entry, `{"kernel": …, "file": …}`. A HIP code object lists
`{"name": …, "demangled": …}` under `kernels`. -/
def NameBinding.ofJson (json : Json) : Except String NameBinding :=
  let file := match json.getObjVal? "file" with
    | .ok (.str file) => some file
    | _ => none
  let entry (kernel : Json) : Except String (String × SrcKernel) := do
    return (← (← kernel.getObjVal? "name").getStr?,
      { srcName := demangledName (← (← kernel.getObjVal? "demangled").getStr?), file })
  match json.getObjVal? "kernels", json.getObjVal? "kernel" with
  | .ok (.arr kernels), _ => do
    let entries ← kernels.toList.mapM entry
    return fun symbol => entries.lookup symbol
  | _, .ok (.str name) => .ok fun symbol =>
    if symbol == name then some { srcName := name, file } else none
  | _, _ => .error "no kernel is named"

def readNameBinding (path : System.FilePath) : IO NameBinding := do
  IO.ofExcept (NameBinding.ofJson (← IO.ofExcept (Json.parse (← IO.FS.readFile path))))

end AMDGPU.Lowering
