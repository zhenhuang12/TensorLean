import AMDGPU.Lowering.Binding

/-!
Expected behaviour of AMDGPU bindings, written from the code object metadata and the binding file
format without importing proofs. `captured…` is the metadata of the official `_bwd_preprocess` code
objects, gfx950's `9367e91f…` and gfx942's `bcc995a5…`, whose arguments are positional.
-/

namespace AMDGPU.Lowering.Contract

open Lean (Json)
open Spec Spec.Numerics

/-! ### Types -/

/-- Stored sizes in bytes. A format without a whole number of bytes has no cell. -/
def WidthExpected : Prop :=
  (SrcType.width? (.float .fp32)).map Width.bytes = some 4 ∧
  (SrcType.width? (.float .bf16)).map Width.bytes = some 2 ∧
  (SrcType.width? (.float .fp16)).map Width.bytes = some 2 ∧
  (∀ target : Target, (SrcType.width? (.float target.fp8)).map Width.bytes = some 1 ∧
    (SrcType.width? (.float target.bf8)).map Width.bytes = some 1) ∧
  SrcType.width? (.float .e2m1) = none ∧ (SrcType.width? .bool).map Width.bytes = some 1 ∧
  (∀ target, (SrcType.width? (.pointer target)).map Width.bytes = some 8) ∧
  (∀ width signed, SrcType.width? (.int width signed) = some width) ∧
  [Width.w8, .w16, .w32, .w64].map Width.bits = [8, 16, 32, 64]

/-! ### Variables -/

/-- Every kernel sees the dispatch by the source's names. AMDGPU has no clusters to name. -/
def DispatchVarsExpected : Prop :=
  let binding := Binding.ofVars []
  binding "gridDim.x" = some (.dispatch (.groups .x)) ∧
  binding "gridDim.y" = some (.dispatch (.groups .y)) ∧
  binding "gridDim.z" = some (.dispatch (.groups .z)) ∧
  binding "blockDim.x" = some (.dispatch (.groupSize .x)) ∧
  binding "blockDim.y" = some (.dispatch (.groupSize .y)) ∧
  binding "blockDim.z" = some (.dispatch (.groupSize .z)) ∧
  binding "gridid" = some (.dispatch .dispatchId) ∧
  binding "clusterDim.x" = none ∧ binding "unknown" = none

/-- A bound name has its first binding, and a name that nothing binds has none. -/
def BoundNamesExpected : Prop :=
  ∀ (name : String) (var : SrcVar) (rest : List (String × SrcVar)),
    Binding.ofVars ((name, var) :: rest) name = some var

/-- A pointer also binds its element type and size. gfx942's BF8 keeps its own name. -/
def ElementVarsExpected : Prop :=
  let binding := Binding.ofVars [("DO", .kernarg 8 (.pointer (.float .bf16))),
    ("kv", .kernarg 16 (.pointer (.float e5m2fnuz))),
    ("idx", .kernarg 24 (.pointer (.int .w32 true))), ("n", .kernarg 32 (.int .w32 true))]
  binding "DO.dtype" = some (.compileTimeString "bf16") ∧
  binding "DO.elementBytes" = some (.compileTime 2) ∧
  binding "kv.dtype" = some (.compileTimeString "e5m2fnuz") ∧
  binding "kv.elementBytes" = some (.compileTime 1) ∧
  binding "idx.elementBytes" = some (.compileTime 4) ∧ binding "idx.dtype" = none ∧
  binding "n.elementBytes" = none

/-- An argument variable must lie in one argument of the code object. Others need no argument. -/
def FitsExpected : Prop :=
  (∀ args offset type, (SrcVar.kernarg offset type).fits args = true ↔
    ∃ width, type.width? = some width ∧ ∃ arg ∈ args,
      arg.offset ≤ offset ∧ offset + width.bytes ≤ arg.offset + arg.size) ∧
  ∀ args var value real name, (SrcVar.dispatch var).fits args = true ∧
    (SrcVar.compileTime value).fits args = true ∧ (SrcVar.compileTimeReal real).fits args = true ∧
    (SrcVar.compileTimeString name).fits args = true

/-! ### Files -/

/-- How a binding file writes a format, a width and a type. -/
def formatNames : List (String × FloatFormat) :=
  [("f16", .fp16), ("bf16", .bf16), ("f32", .fp32), ("f64", ⟨11, 52, 1023, .ieee⟩),
   ("e4m3", .e4m3fn), ("e5m2", .e5m2), ("e4m3fnuz", .e4m3fnuz), ("e5m2fnuz", e5m2fnuz)]

inductive WrittenAs : ℕ → Json → SrcType → Prop
  | bool (depth) : WrittenAs depth (.str "bool") .bool
  | float (depth) {name format} (named : (name, format) ∈ formatNames) :
      WrittenAs depth (.mkObj [("float", .str name)]) (.float format)
  | int (depth) (width : Width) (signed : Bool) :
      WrittenAs depth (.mkObj [("int", .mkObj [("width", .num width.bits), ("signed", .bool signed)])])
        (.int width signed)
  | pointer {depth json type} (target : WrittenAs depth json type) :
      WrittenAs (depth + 1) (.mkObj [("pointer", json)]) (.pointer type)

def ReadTypeExpected : Prop :=
  ∀ depth json type, WrittenAs depth json type → readType depth json = .ok type

/-- Each kind of variable is read as written. -/
def ReadVarExpected : Prop :=
  (∀ (offset : ℕ) json type, WrittenAs 8 json type →
    readVar (.mkObj [("kernarg", .num offset), ("srcType", json)]) = .ok (.kernarg offset type)) ∧
  (∀ value : ℤ, readVar (.mkObj [("compileTime", .num value)]) = .ok (.compileTime value)) ∧
  (∀ (mantissa : ℤ) (exponent : ℕ), readVar (.mkObj [("compileTimeReal", .num ⟨mantissa, exponent⟩)]) =
    .ok (.compileTimeReal (mantissa / 10 ^ exponent))) ∧
  ∀ name, readVar (.mkObj [("compileTimeString", .str name)]) = .ok (.compileTimeString name)

/-- PTX parameters and tensor maps, unknown types and missing types are errors. -/
def ReadVarRejects : Prop :=
  let rejected (json : Json) : Prop := (readVar json).toOption = none
  let type := Json.mkObj [("float", .str "f32")]
  rejected (.mkObj [("param", .str "f_param_0"), ("byteOffset", .num 0), ("srcType", type)]) ∧
  rejected (.mkObj [("tensorMap", .mkObj [("param", .str "p"), ("byteOffset", .num 0)]),
    ("field", .str "base"), ("srcType", type)]) ∧
  -- a tensor map is not dropped where the entry also reads as an argument
  rejected (.mkObj [("tensorMap", .mkObj [("param", .str "p"), ("byteOffset", .num 0)]),
    ("kernarg", .num 0), ("srcType", type)]) ∧
  rejected (.mkObj [("kernarg", .num 0)]) ∧
  rejected (.mkObj [("kernarg", .num 0), ("srcType", .mkObj [("float", .str "e3m4")])]) ∧
  rejected (.mkObj [("kernarg", .num 0),
    ("srcType", .mkObj [("int", .mkObj [("width", .num 24), ("signed", .bool true)])])])

/-! ### A real kernel -/

/-- `.args` of each captured code object, as offset and size. -/
def capturedArgs : Target → List Launch.Arg
  | .gfx950 =>
    [⟨0, 8⟩, ⟨8, 8⟩, ⟨16, 8⟩, ⟨24, 4⟩, ⟨28, 4⟩, ⟨32, 4⟩, ⟨36, 4⟩, ⟨40, 4⟩, ⟨44, 4⟩, ⟨48, 4⟩,
     ⟨52, 4⟩, ⟨56, 4⟩, ⟨64, 8⟩, ⟨72, 8⟩]
  | .gfx942 =>
    [⟨0, 8⟩, ⟨8, 8⟩, ⟨16, 8⟩, ⟨24, 4⟩, ⟨28, 4⟩, ⟨32, 4⟩, ⟨36, 4⟩, ⟨40, 4⟩, ⟨44, 4⟩, ⟨48, 4⟩,
     ⟨52, 4⟩, ⟨56, 4⟩, ⟨64, 8⟩, ⟨72, 8⟩]

def pointerTo (format : String) : Json := .mkObj [("pointer", .mkObj [("float", .str format)])]
def int32 : Json := .mkObj [("int", .mkObj [("width", .num 32), ("signed", .bool true)])]
def argument (offset : ℕ) (type : Json) : Json := .mkObj [("kernarg", .num offset), ("srcType", type)]

/-- The Triton signature, the same in both captures' `kernel.ttir`. -/
def capturedFile (vars : List (String × Json)) : Json :=
  .mkObj [("kernel", .str "_bwd_preprocess"), ("vars", .mkObj vars)]

def capturedVars : List (String × Json) :=
  [("Out", argument 0 (pointerTo "bf16")), ("DO", argument 8 (pointerTo "bf16")),
   ("Delta", argument 16 (pointerTo "f32")), ("stride_ob", argument 24 int32),
   ("stride_oh", argument 28 int32), ("stride_om", argument 32 int32),
   ("stride_dob", argument 36 int32), ("stride_doh", argument 40 int32),
   ("stride_dom", argument 44 int32), ("stride_delta_b", argument 48 int32),
   ("stride_delta_h", argument 52 int32), ("max_seqlen_q", argument 56 int32)]

/-- What a name is bound to, or `none` where the file is rejected. -/
def lookupIn (args : List Launch.Arg) (file : Json) (kernel name : String) : Option (Option SrcVar) :=
  (Binding.ofJson args file kernel).toOption.map (· name)

def CapturedBindingExpected : Prop :=
  ∀ target : Target,
  let bound := lookupIn (capturedArgs target) (capturedFile capturedVars) "_bwd_preprocess"
  bound "Out" = some (some (.kernarg 0 (.pointer (.float .bf16)))) ∧
  bound "DO" = some (some (.kernarg 8 (.pointer (.float .bf16)))) ∧
  bound "Delta" = some (some (.kernarg 16 (.pointer (.float .fp32)))) ∧
  bound "Delta.elementBytes" = some (some (.compileTime 4)) ∧
  bound "stride_ob" = some (some (.kernarg 24 (.int .w32 true))) ∧
  bound "max_seqlen_q" = some (some (.kernarg 56 (.int .w32 true))) ∧
  bound "gridDim.y" = some (some (.dispatch (.groups .y))) ∧ bound "BLOCK_M" = some none

/-- A file for another kernel, an argument in padding, past the end or across two arguments, and
one invalid variable among valid ones are all rejected. -/
def CapturedBindingRejects : Prop :=
  ∀ target : Target,
  let rejects (vars : List (String × Json)) : Prop :=
    lookupIn (capturedArgs target) (capturedFile vars) "_bwd_preprocess" "Out" = none
  lookupIn (capturedArgs target) (capturedFile capturedVars) "attn_fwd" "Out" = none ∧
  rejects [("n", argument 60 int32)] ∧ rejects [("n", argument 80 int32)] ∧
  rejects [("n", argument 26 int32)] ∧
  -- an 8-byte pointer over the two 4-byte strides
  rejects [("p", argument 24 (pointerTo "f32"))] ∧
  rejects (("bad", .null) :: capturedVars)

/-- The error for a tensor map names its variable. -/
def TensorMapNamed : Prop :=
  ∀ (args : List Launch.Arg) (name : String) (map : Json), readEntry args (name, .mkObj [("tensorMap", map)]) =
    .error (name ++ ": tensor maps have no AMDGPU counterpart")

/-- A file of several kernels gives the named one, and an ambiguous name is rejected. -/
def KernelEntryExpected : Prop :=
  let one (name : String) (value : ℤ) : Json :=
    .mkObj [("kernel", .str name), ("vars", .mkObj [("n", .mkObj [("compileTime", .num value)])])]
  let file := Json.mkObj [("kernels", .arr #[one "a" 1, one "b" 2, one "c" 3, one "c" 4])]
  lookupIn [] file "a" "n" = some (some (.compileTime 1)) ∧
  lookupIn [] file "b" "n" = some (some (.compileTime 2)) ∧
  lookupIn [] file "c" "n" = none ∧ lookupIn [] file "d" "n" = none

/-! ### Kernel names -/

def DemangledNameExpected : Prop :=
  demangledName "void flash::flash_fwd_kernel<flash::Traits<float>, false>(Flash_fwd_params)" =
    "flash::flash_fwd_kernel" ∧
  demangledName "void flash::(anonymous namespace)::gather<int>(int)" = "flash::gather" ∧
  demangledName "_bwd_preprocess" = "_bwd_preprocess"

/-- Each symbol names its own source kernel, and other symbols none. -/
def NameBindingExpected : Prop :=
  let named (file : Json) (symbol : String) : Option (Option (String × Option String)) :=
    (NameBinding.ofJson file).toOption.map fun names =>
      (names symbol).map fun kernel => (kernel.srcName, kernel.file)
  let triton := Json.mkObj [("kernel", .str "_bwd_preprocess"), ("file", .str "bwd.py")]
  let hip := Json.mkObj [("kernels", .arr #[
    .mkObj [("name", .str "_Z1fv"), ("demangled", .str "void ns::f<1>(P)")],
    .mkObj [("name", .str "_Z1gv"), ("demangled", .str "void ns::g(P)")]])]
  named triton "_bwd_preprocess" = some (some ("_bwd_preprocess", some "bwd.py")) ∧
  named triton "attn_fwd" = some none ∧ named hip "_Z1fv" = some (some ("ns::f", none)) ∧
  named hip "_Z1gv" = some (some ("ns::g", none)) ∧ named hip "_Z1h" = some none ∧
  named (.mkObj []) "f" = none

end AMDGPU.Lowering.Contract
