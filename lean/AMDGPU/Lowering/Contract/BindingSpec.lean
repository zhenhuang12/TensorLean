import AMDGPU.Lowering.Contract.LaunchedEntries

/-!
Expected behaviour of AMDGPU bindings, written from the code object metadata and the binding file
format without importing proofs. `captured…` is the metadata of the official `_bwd_preprocess` code
objects, gfx950's `9367e91f…` and gfx942's `bcc995a5…`, whose arguments are positional.
-/

namespace AMDGPU.Lowering.Contract

open Lean (Json)
open Spec Spec.Numerics

/-! ### Types -/

/-- The size of a stored value in bytes. A format without a whole number of bytes has no cell. -/
def storedBytes : SrcType → Option ℕ
  | .float format =>
    if 1 + format.ebits + format.mbits = 8 then some 1
    else if 1 + format.ebits + format.mbits = 16 then some 2
    else if 1 + format.ebits + format.mbits = 32 then some 4
    else if 1 + format.ebits + format.mbits = 64 then some 8
    else none
  | .int .w8 _ | .bool => some 1
  | .int .w16 _ => some 2
  | .int .w32 _ => some 4
  | .int .w64 _ | .pointer _ => some 8

def WidthExpected : Prop :=
  (∀ type : SrcType, type.width?.map Width.bytes = storedBytes type) ∧
  (∀ width signed, SrcType.width? (.int width signed) = some width) ∧
  [Width.w8, .w16, .w32, .w64].map Width.bits = [8, 16, 32, 64]

/-! ### Variables -/

/-- The names by which every kernel sees the dispatch. AMDGPU has no clusters to name. -/
def launchNames : List (String × SrcVar) :=
  [("gridDim.x", .dispatch (.groups .x)), ("gridDim.y", .dispatch (.groups .y)),
   ("gridDim.z", .dispatch (.groups .z)), ("blockDim.x", .dispatch (.groupSize .x)),
   ("blockDim.y", .dispatch (.groupSize .y)), ("blockDim.z", .dispatch (.groupSize .z)),
   ("gridid", .dispatch .dispatchId)]

/-- The names a variable adds: a pointer to floats their format and size, a pointer to integers
their size. A pointer to pointers or to `bool`, and a variable that is no pointer, add none. -/
def elementNames : String × SrcVar → List (String × SrcVar)
  | (name, .kernarg _ (.pointer (.float format))) =>
    (name ++ ".dtype", .compileTimeString (formatName format)) ::
      (storedBytes (.float format)).toList.map fun bytes : ℕ =>
        (name ++ ".elementBytes", .compileTime bytes)
  | (name, .kernarg _ (.pointer (.int width signed))) =>
    (storedBytes (.int width signed)).toList.map fun bytes : ℕ =>
      (name ++ ".elementBytes", .compileTime bytes)
  | _ => []

/-- A name's first binding among the kernel's variables, then among the names those add, then among
the dispatch's. -/
def boundName (vars : List (String × SrcVar)) (name : String) : Option SrcVar :=
  ((vars.lookup name).or ((vars.flatMap elementNames).lookup name)).or (launchNames.lookup name)

/-- Every name is bound as `boundName` says, and no other name is bound. -/
def BoundNamesExpected : Prop :=
  ∀ (vars : List (String × SrcVar)) (name : String), Binding.ofVars vars name = boundName vars name

/-- The names of real pointers. gfx942's BF8 keeps its own name. -/
def ElementVarsExpected : Prop :=
  let binding := Binding.ofVars [("DO", .kernarg 8 (.pointer (.float .bf16))),
    ("kv", .kernarg 16 (.pointer (.float e5m2fnuz))),
    ("idx", .kernarg 24 (.pointer (.int .w32 true))), ("n", .kernarg 32 (.int .w32 true))]
  binding "DO.dtype" = some (.compileTimeString "bf16") ∧
  binding "DO.elementBytes" = some (.compileTime 2) ∧
  binding "kv.dtype" = some (.compileTimeString "e5m2fnuz") ∧
  binding "kv.elementBytes" = some (.compileTime 1) ∧
  binding "idx.elementBytes" = some (.compileTime 4) ∧ binding "idx.dtype" = none ∧
  binding "n.elementBytes" = none ∧ binding "clusterDim.x" = none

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
   ("fp16", .fp16), ("fp32", .fp32), ("e4m3fn", .e4m3fn), ("e4m3fnuz", .e4m3fnuz),
   ("e5m2fnuz", e5m2fnuz), ("e5m2ocp", .e5m2)]

/-- The 8-bit formats each target converts and multiplies, by the names both share. The FNUZ formats
of gfx942 have bias 8 and 16, the OCP formats of gfx950 7 and 15. -/
def sharedNames : Target → List (String × FloatFormat)
  | .gfx942 => [("e4m3", ⟨4, 3, 8, .fnuz⟩), ("e5m2", ⟨5, 2, 16, .fnuz⟩)]
  | .gfx950 => [("e4m3", ⟨4, 3, 7, .fn⟩), ("e5m2", ⟨5, 2, 15, .ieee⟩)]

inductive WrittenAs (target : Target) : Json → SrcType → Prop
  | bool : WrittenAs target (.str "bool") .bool
  | float {name format} (named : (name, format) ∈ formatNames ++ sharedNames target) :
      WrittenAs target (.mkObj [("float", .str name)]) (.float format)
  | int (width : Width) (signed : Bool) :
      WrittenAs target
        (.mkObj [("int", .mkObj [("width", .num width.bits), ("signed", .bool signed)])])
        (.int width signed)
  | pointer {json type} (pointee : WrittenAs target json type) :
      WrittenAs target (.mkObj [("pointer", json)]) (.pointer type)

/-- A type is read as written, behind any number of pointers. -/
def ReadTypeExpected : Prop :=
  ∀ target json type, WrittenAs target json type → readType target json = .ok type

/-- An unknown format, and a format of another target's name for it, is not taken for one of these. -/
def ReadFormatRejects : Prop :=
  ∀ target name, name ∉ (formatNames ++ sharedNames target).map Prod.fst →
    (readFormat target (.str name)).toOption = none

/-- An integer type of any other width is an error. -/
def ReadWidthRejects : Prop :=
  ∀ (target : Target) (bits : ℕ) (signed : Bool), (∀ width : Width, bits ≠ width.bits) →
    (readType target (.mkObj [("int",
      .mkObj [("width", .num bits), ("signed", .bool signed)])])).toOption = none

/-- Each kind of variable is read as written. -/
def ReadVarExpected : Prop :=
  ∀ target : Target,
  (∀ (offset : ℕ) json type, WrittenAs target json type →
    readVar target (.mkObj [("kernarg", .num offset), ("srcType", json)]) = .ok (.kernarg offset type)) ∧
  (∀ value : ℤ, readVar target (.mkObj [("compileTime", .num value)]) = .ok (.compileTime value)) ∧
  (∀ (mantissa : ℤ) (exponent : ℕ),
    readVar target (.mkObj [("compileTimeReal", .num ⟨mantissa, exponent⟩)]) =
    .ok (.compileTimeReal (mantissa / 10 ^ exponent))) ∧
  ∀ name, readVar target (.mkObj [("compileTimeString", .str name)]) = .ok (.compileTimeString name)

/-- PTX parameters, tensor maps without an argument, unknown types and missing types are errors. -/
def ReadVarRejects : Prop :=
  ∀ target : Target,
  let rejected (json : Json) : Prop := (readVar target json).toOption = none
  let type := Json.mkObj [("float", .str "f32")]
  rejected (.mkObj [("param", .str "f_param_0"), ("byteOffset", .num 0), ("srcType", type)]) ∧
  rejected (.mkObj [("tensorMap", .mkObj [("param", .str "p"), ("byteOffset", .num 0)]),
    ("field", .str "base"), ("srcType", type)]) ∧
  -- a tensor map is not dropped where the entry also reads as an argument, here of a base that is no pointer
  rejected (.mkObj [("tensorMap", .mkObj [("param", .str "p"), ("byteOffset", .num 0)]),
    ("kernarg", .num 0), ("srcType", type)]) ∧
  rejected (.mkObj [("kernarg", .num 0)]) ∧
  rejected (.mkObj [("kernarg", .num 0), ("srcType", .mkObj [("float", .str "e3m4")])]) ∧
  rejected (.mkObj [("kernarg", .num 0),
    ("srcType", .mkObj [("int", .mkObj [("width", .num 24), ("signed", .bool true)])])])

/-! ### Exactly what is read

Each reader succeeds on the forms below and on nothing else. A member that no form names is ignored,
as the PTX reader ignores it. -/

/-- The object has no member `field`. -/
def Lacks (json : Json) (field : String) : Prop := ∀ value, json.getObjVal? field ≠ .ok value

/-- The type a JSON value stands for. An object written as several types is a pointer first, then a
float, then an integer. -/
inductive ReadsType (target : Target) : Json → SrcType → Prop
  | bool : ReadsType target (.str "bool") .bool
  | pointer {json pointee type} (member : json.getObjVal? "pointer" = .ok pointee)
      (read : ReadsType target pointee type) : ReadsType target json (.pointer type)
  | float {json name format} (first : Lacks json "pointer")
      (member : json.getObjVal? "float" = .ok (.str name))
      (named : (name, format) ∈ formatNames ++ sharedNames target) :
      ReadsType target json (.float format)
  | int {json int} (width : Width) (signed : Bool)
      (first : Lacks json "pointer") (second : Lacks json "float")
      (member : json.getObjVal? "int" = .ok int)
      (bits : int.getObjVal? "width" = .ok (.num width.bits))
      (sign : int.getObjVal? "signed" = .ok (.bool signed)) :
      ReadsType target json (.int width signed)

/-- A type is read exactly where the JSON value stands for one. -/
def ReadTypeExact : Prop :=
  ∀ target json type, readType target json = .ok type ↔ ReadsType target json type

/-- The formats that a PTX binding file writes. -/
def ptxFormats : List FloatFormat := [.fp16, .bf16, .fp32, ⟨11, 52, 1023, .ieee⟩, .e4m3fn, .e5m2]

/-- A type that a PTX binding file writes. -/
inductive PtxWritten : SrcType → Prop
  | float {format} (known : format ∈ ptxFormats) : PtxWritten (.float format)
  | int (width : Width) (signed : Bool) : PtxWritten (.int width signed)
  | bool : PtxWritten .bool
  | pointer {type} (target : PtxWritten type) : PtxWritten (.pointer type)

/-- How an entry names a field of a descriptor. An object with an extent and a stride is an extent. -/
inductive ReadsField (json : Json) : Ptx.Field → Prop
  | base (is : json = .str "base") : ReadsField json .base
  | dim (k : ℕ) (member : json.getObjVal? "dim" = .ok (.num k)) : ReadsField json (.dim k)
  | stride (k elementBytes : ℕ) (first : Lacks json "dim") (member : json.getObjVal? "stride" = .ok (.num k))
      (bytes : json.getObjVal? "elementBytes" = .ok (.num elementBytes)) : ReadsField json (.stride k elementBytes)

/-- The fields that have a value in PTX, with a type that PTX has: a base address that is a pointer, a stride in elements of some
bytes, and an extent. -/
inductive HasArgument : Ptx.Field → SrcType → Prop
  | base {target} (known : PtxWritten target) : HasArgument .base (.pointer target)
  | stride (k : ℕ) {elementBytes : ℕ} (some_ : elementBytes ≠ 0) {type} (known : PtxWritten type) :
      HasArgument (.stride k elementBytes) type
  | dim (k : ℕ) {type} (known : PtxWritten type) : HasArgument (.dim k) type

/-- The type of the argument for a field of an entry. A stride and an extent are integers in PTX whatever the type of the variable.
The entry may give the integer type. Otherwise it is that of the variable, or an unsigned one of 64 bits if the variable has no
integer type. -/
inductive ArgumentType (target : Target) (json : Json) : Ptx.Field → SrcType → SrcType → Prop
  | base (type : SrcType) (own : Lacks json "kernargType") : ArgumentType target json .base type type
  | given {field type written} (count : field ≠ .base) (member : json.getObjVal? "kernargType" = .ok written)
      (width : Width) (signed : Bool) (reads : ReadsType target written (.int width signed)) :
      ArgumentType target json field type (.int width signed)
  | integer {field} (count : field ≠ .base) (own : Lacks json "kernargType") (width : Width) (signed : Bool) :
      ArgumentType target json field (.int width signed) (.int width signed)
  | other {field type} (count : field ≠ .base) (own : Lacks json "kernargType") (none_ : ∀ width signed, type ≠ .int width signed) :
      ArgumentType target json field type (.int .w64 false)

/-- The field of a descriptor that an entry names: the parameter and the offset of the descriptor and the field as in a PTX
binding, and the offset and the type of the argument. -/
structure ReadsDescriptor (target : Target) (json : Json) (descriptor : DescriptorField) : Prop where
  map : ∃ map, json.getObjVal? "tensorMap" = .ok map ∧ map.getObjVal? "param" = .ok (.str descriptor.name) ∧
    map.getObjVal? "byteOffset" = .ok (.num descriptor.byteOffset)
  field : ∃ field, json.getObjVal? "field" = .ok field ∧ ReadsField field descriptor.field
  offset : json.getObjVal? "kernarg" = .ok (.num descriptor.offset)
  type : ∃ type, json.getObjVal? "srcType" = .ok type ∧ ReadsType target type descriptor.type
  has : HasArgument descriptor.field descriptor.type
  argument : ArgumentType target json descriptor.field descriptor.type descriptor.argument

/-- The variable a JSON value stands for. The order of the kinds is that of the PTX reader:
`compileTime` whatever its value, `compileTimeReal` if it is a number, `compileTimeString` if it is a
string, `tensorMap`, whose field is an argument of the AMDGPU kernel, and a plain argument last. -/
inductive ReadsVar (target : Target) (json : Json) : SrcVar → Prop
  | compileTime (value : ℤ) (member : json.getObjVal? "compileTime" = .ok (.num value)) :
      ReadsVar target json (.compileTime value)
  | compileTimeReal (mantissa : ℤ) (exponent : ℕ) (first : Lacks json "compileTime")
      (member : json.getObjVal? "compileTimeReal" = .ok (.num ⟨mantissa, exponent⟩)) :
      ReadsVar target json (.compileTimeReal (mantissa / 10 ^ exponent))
  | compileTimeString (name : String) (first : Lacks json "compileTime")
      (second : ∀ number, json.getObjVal? "compileTimeReal" ≠ .ok (.num number))
      (member : json.getObjVal? "compileTimeString" = .ok (.str name)) :
      ReadsVar target json (.compileTimeString name)
  | tensorMap {descriptor : DescriptorField} (first : Lacks json "compileTime")
      (second : ∀ number, json.getObjVal? "compileTimeReal" ≠ .ok (.num number))
      (third : ∀ name, json.getObjVal? "compileTimeString" ≠ .ok (.str name))
      (read : ReadsDescriptor target json descriptor) :
      ReadsVar target json (.kernarg descriptor.offset descriptor.argument)
  | kernarg {written type} (offset : ℕ) (first : Lacks json "compileTime")
      (second : ∀ number, json.getObjVal? "compileTimeReal" ≠ .ok (.num number))
      (third : ∀ name, json.getObjVal? "compileTimeString" ≠ .ok (.str name))
      (fourth : Lacks json "tensorMap")
      (member : json.getObjVal? "kernarg" = .ok (.num offset))
      (typed : json.getObjVal? "srcType" = .ok written) (read : ReadsType target written type) :
      ReadsVar target json (.kernarg offset type)

/-- A variable is read exactly where the JSON value stands for one. -/
def ReadVarExact : Prop :=
  ∀ target json var, readVar target json = .ok var ↔ ReadsVar target json var

/-- The variable lies in one argument of the code object, if it is an argument. -/
def LiesIn (args : List Launch.Arg) : SrcVar → Prop
  | .kernarg offset type => ∃ bytes, storedBytes type = some bytes ∧
      ∃ arg ∈ args, arg.offset ≤ offset ∧ offset + bytes ≤ arg.offset + arg.size
  | _ => True

/-- An entry is read exactly where its value stands for a variable inside the arguments. Every error
begins with the entry's name, and goes on with the reason. -/
def ReadEntryExact : Prop :=
  ∀ (target : Target) (args : List Launch.Arg) (name : String) (json : Json),
    let read := readEntry target args (name, json)
    (∀ bound, read = .ok bound ↔
      bound.1 = name ∧ ReadsVar target json bound.2 ∧ LiesIn args bound.2) ∧
    (∀ message, read = .error message → ∃ reason, message = name ++ ": " ++ reason) ∧
    (∀ reason, readVar target json = .error reason → read = .error (name ++ ": " ++ reason)) ∧
    ∀ var, ReadsVar target json var → ¬LiesIn args var →
      read = .error (name ++ ": outside the kernel arguments of the code object")

/-- The string that is a member of an object. -/
def textAt (json : Json) (field : String) : Option String :=
  match json.getObjVal? field with
  | .ok (.str text) => some text
  | _ => none

/-- The entry of `kernel` in a file: the first of that name where the file lists kernels, and
otherwise the file itself. A list needs a name. A file of one kernel needs none, and one that is given
must be the file's, if the file has one. -/
inductive EntryOf (json : Json) : (kernel : Option String) → Json → Prop
  | file {kernel} (single : ∀ entries, json.getObjVal? "kernels" ≠ .ok (.arr entries))
      (agrees : ∀ given own, kernel = some given → textAt json "kernel" = some own → own = given) :
      EntryOf json kernel json
  | listed {entries before entry after name}
      (several : json.getObjVal? "kernels" = .ok (.arr entries))
      (place : entries.toList = before ++ entry :: after)
      (named : textAt entry "kernel" = some name)
      (first : ∀ other ∈ before, textAt other "kernel" ≠ some name) :
      EntryOf json (some name) entry

/-- An entry is read as a field of a descriptor: no constant comes first. -/
def IsDescriptor (target : Target) (json : Json) (descriptor : DescriptorField) : Prop :=
  ReadsDescriptor target json descriptor ∧ ReadsVar target json (.kernarg descriptor.offset descriptor.argument)

/-- The variable uses the byte at `address` of the kernarg segment. -/
def Covers : SrcVar → ℕ → Prop
  | .kernarg offset type, address => ∃ bytes, storedBytes type = some bytes ∧ offset ≤ address ∧ address < offset + bytes
  | _, _ => False

/-- Two entries for fields of descriptors can have their values at once. Entries for the same field have the same argument. A stride
or an extent of another type may have its own, and the targets of pointers to a base may differ. Arguments with a common byte are
for the same field and start together, so that one number gives the bytes of both. -/
structure Together (one other : DescriptorField) : Prop where
  base : one.SameField other → one.field = .base → one.offset = other.offset
  typed : one.SameField other → one.type = other.type → one.offset = other.offset ∧ one.argument = other.argument
  shared : ∀ address, Covers one.var address → Covers other.var address → one.SameField other ∧ one.offset = other.offset

/-- No bytes of the arguments have to hold two values: the fields of descriptors fit together, and plain arguments have no byte of
theirs. -/
def OneArgument (target : Target) (written : List (String × Json)) : Prop :=
  ∀ first ∈ written, ∀ second ∈ written, ∀ one, IsDescriptor target first.2 one →
    (∀ other, IsDescriptor target second.2 other → Together one other) ∧
    ∀ offset type, Lacks second.2 "tensorMap" → ReadsVar target second.2 (.kernarg offset type) →
      ∀ address, Covers one.var address → ¬Covers (.kernarg offset type) address

/-- The extents of a cluster that the entry of a kernel gives, all positive. An entry without them has none. -/
inductive ClusterOf (json : Json) : List (String × SrcVar) → Prop
  | none (lacks : Lacks json "clusterDim") : ClusterOf json []
  | given {extents} {x y z : ℕ} (member : json.getObjVal? "clusterDim" = .ok extents)
      (along : extents.getObjVal? "x" = .ok (.num x) ∧ extents.getObjVal? "y" = .ok (.num y) ∧ extents.getObjVal? "z" = .ok (.num z))
      (positive : 0 < x ∧ 0 < y ∧ 0 < z) :
      ClusterOf json [("clusterDim.x", .compileTime x), ("clusterDim.y", .compileTime y), ("clusterDim.z", .compileTime z)]

/-- A file's binding is that of all variables its entry writes and of the extents of its cluster. A file is rejected where the
entry is missing, where one of them cannot be read, and where the arguments of two variables do not fit together. The
error names a variable or the cluster. -/
def BindingFileExact : Prop :=
  ∀ (target : Target) (args : List Launch.Arg) (json : Json) (kernel : Option String),
    (∀ binding, Binding.ofJson target args json kernel = .ok binding ↔
      ∃ entry written vars, EntryOf json kernel entry ∧
        entry.getObjVal? "vars" = .ok (.obj written) ∧
        List.Forall₂ (fun source bound => bound.1 = source.1 ∧ ReadsVar target source.2 bound.2 ∧
          LiesIn args bound.2) written.toList vars ∧
        OneArgument target written.toList ∧ ∃ cluster, ClusterOf entry cluster ∧
        binding = boundName (vars ++ cluster)) ∧
    (∀ names, Binding.namesOfFile json kernel = .ok names ↔
      ∃ entry written, EntryOf json kernel entry ∧ entry.getObjVal? "vars" = .ok (.obj written) ∧
        names = written.toList.map Prod.fst) ∧
    ∀ entry written message, EntryOf json kernel entry →
      entry.getObjVal? "vars" = .ok (.obj written) →
      Binding.ofJson target args json kernel = .error message →
      ∃ name ∈ "clusterDim" :: written.toList.map Prod.fst, ∃ reason, message = name ++ ": " ++ reason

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
def lookupIn (target : Target) (args : List Launch.Arg) (file : Json) (kernel name : String) :
    Option (Option SrcVar) :=
  (Binding.ofJson target args file kernel).toOption.map (· name)

def CapturedBindingExpected : Prop :=
  ∀ target : Target,
  let bound := lookupIn target (capturedArgs target) (capturedFile capturedVars) "_bwd_preprocess"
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
    lookupIn target (capturedArgs target) (capturedFile vars) "_bwd_preprocess" "Out" = none
  lookupIn target (capturedArgs target) (capturedFile capturedVars) "attn_fwd" "Out" = none ∧
  rejects [("n", argument 60 int32)] ∧ rejects [("n", argument 80 int32)] ∧
  rejects [("n", argument 26 int32)] ∧
  -- an 8-byte pointer over the two 4-byte strides
  rejects [("p", argument 24 (pointerTo "f32"))] ∧
  rejects (("bad", .null) :: capturedVars)

/-- The error for a tensor map without a field and an argument names its variable. -/
def TensorMapNamed : Prop :=
  ∀ (target : Target) (args : List Launch.Arg) (name : String) (map : Json),
    readEntry target args (name, .mkObj [("tensorMap", map)]) = .error (name ++ ": a field of a tensor map without an AMDGPU argument")

/-- CUTLASS's `tma_load_a` in an AMDGPU kernel with the address at 0, the stride at 8 and the extent at 12, and clusters of two
workgroups. A stride that the source takes for a float is still an integer, as in PTX, by default of 64 bits. An argument of one
byte is read where the entry says so, and a second variable for the same field may use the same argument. Each change of an entry
makes it one that the mapping does not cover, and the file is rejected: a base that is no pointer, a target that PTX has no format
for, a stride in elements of no bytes, a stride of a type that PTX does not have, an unknown field, no argument, an argument outside
the code object, the same field at two places, a cluster without workgroups or an axis, an extent of type `bool` in one byte, an
argument for a count that is no integer, a base address with an argument type, and bytes that two different values need: of an
extent and a stride, of two extents, of an extent and a plain argument, and of one extent at two offsets. -/
def TensorMapFileExpected : Prop :=
  ∀ target : Target,
  let args : List Launch.Arg := [⟨0, 8⟩, ⟨8, 4⟩, ⟨12, 4⟩, ⟨16, 8⟩, ⟨24, 1⟩]
  let map (field : Json) (offset : ℕ) (type : Json) : Json :=
    .mkObj [("tensorMap", .mkObj [("param", .str "params"), ("byteOffset", .num 32)]), ("field", field),
      ("kernarg", .num offset), ("srcType", type)]
  let held (field : Json) (offset : ℕ) (type argument : Json) : Json :=
    .mkObj [("tensorMap", .mkObj [("param", .str "params"), ("byteOffset", .num 32)]), ("field", field),
      ("kernarg", .num offset), ("srcType", type), ("kernargType", argument)]
  let unsigned (bits : ℕ) : Json := .mkObj [("int", .mkObj [("width", .num bits), ("signed", .bool false)])]
  let f32 : Json := .mkObj [("float", .str "f32")]
  let stride (bytes : ℕ) : Json := .mkObj [("stride", .num 0), ("elementBytes", .num bytes)]
  let extent : Json := .mkObj [("dim", .num 1)]
  let cluster (x : ℕ) : Json := .mkObj [("x", .num x), ("y", .num 1), ("z", .num 1)]
  let file (vars : List (String × Json)) (extents : Json) : Json := .mkObj [("vars", .mkObj vars), ("clusterDim", extents)]
  let vars := [("ptr_A", map (.str "base") 0 (pointerTo "bf16")), ("dA[0]", map (stride 2) 8 int32), ("shape_A", map extent 12 int32),
    ("real", map (stride 2) 16 f32), ("flag", held (.mkObj [("dim", .num 0)]) 24 (.str "bool") (unsigned 8)),
    ("again", map extent 12 (unsigned 32))]
  let bound (name : String) := (Binding.ofJson target args (file vars (cluster 2))).toOption.map (· name)
  let rejects (vars : List (String × Json)) (extents : Json) : Prop :=
    (Binding.ofJson target args (file vars extents)).toOption.isNone
  (bound "ptr_A" = some (some (.kernarg 0 (.pointer (.float .bf16)))) ∧
    bound "ptr_A.dtype" = some (some (.compileTimeString "bf16")) ∧ bound "ptr_A.elementBytes" = some (some (.compileTime 2)) ∧
    bound "dA[0]" = some (some (.kernarg 8 (.int .w32 true))) ∧ bound "shape_A" = some (some (.kernarg 12 (.int .w32 true))) ∧
    bound "real" = some (some (.kernarg 16 (.int .w64 false))) ∧ bound "flag" = some (some (.kernarg 24 (.int .w8 false))) ∧
    bound "again" = some (some (.kernarg 12 (.int .w32 false))) ∧
    bound "clusterDim.x" = some (some (.compileTime 2)) ∧ bound "clusterDim.z" = some (some (.compileTime 1))) ∧
  rejects [("p", map (.str "base") 8 int32)] (cluster 2) ∧
  rejects [("p", map (.str "base") 0 (pointerTo "e4m3fnuz"))] (cluster 2) ∧
  rejects [("s", map (stride 0) 8 int32)] (cluster 2) ∧
  rejects [("s", map (stride 2) 8 (.mkObj [("float", .str "e4m3fnuz")]))] (cluster 2) ∧
  rejects [("s", map (.str "stride") 8 int32)] (cluster 2) ∧
  rejects [("s", .mkObj [("tensorMap", .mkObj [("param", .str "params"), ("byteOffset", .num 32)]), ("field", extent),
    ("srcType", int32)])] (cluster 2) ∧
  rejects [("s", map extent 28 int32)] (cluster 2) ∧
  rejects [("s", map extent 8 int32), ("t", map extent 12 int32)] (cluster 2) ∧
  rejects vars (cluster 0) ∧ rejects vars (.mkObj [("x", .num 2), ("y", .num 1)]) ∧
  rejects [("s", map extent 24 (.str "bool"))] (cluster 2) ∧ rejects [("s", held extent 12 int32 f32)] (cluster 2) ∧
  rejects [("p", held (.str "base") 0 (pointerTo "bf16") (unsigned 64))] (cluster 2) ∧
  rejects [("s", map extent 12 int32), ("t", held (stride 2) 12 f32 (unsigned 32))] (cluster 2) ∧
  rejects [("s", map extent 12 int32), ("t", map (.mkObj [("dim", .num 0)]) 12 int32)] (cluster 2) ∧
  rejects [("s", map extent 12 int32), ("n", argument 12 int32)] (cluster 2) ∧
  rejects [("s", held extent 16 int32 (unsigned 64)), ("t", held extent 20 (unsigned 32) (unsigned 32))] (cluster 2)

/-- A file of several kernels gives the named one, the first if there are more. -/
def KernelEntryExpected : Prop :=
  ∀ target : Target,
  let one (name : String) (value : ℤ) : Json :=
    .mkObj [("kernel", .str name), ("vars", .mkObj [("n", .mkObj [("compileTime", .num value)])])]
  let file := Json.mkObj [("kernels", .arr #[one "a" 1, one "b" 2, one "c" 3, one "c" 4])]
  lookupIn target [] file "a" "n" = some (some (.compileTime 1)) ∧
  lookupIn target [] file "b" "n" = some (some (.compileTime 2)) ∧
  lookupIn target [] file "c" "n" = some (some (.compileTime 3)) ∧
  lookupIn target [] file "d" "n" = none ∧ (Binding.ofJson target [] file).toOption.isNone

/-- A file of one kernel is read without a name, whatever name it has or if it has none. A file without
a name is read by any. Both give the binding that the file's own name gives. -/
def SingleFileExpected : Prop :=
  ∀ (target : Target) (args : List Launch.Arg) (name : String) (vars : Json),
    let file := Json.mkObj [("kernel", .str name), ("vars", vars)]
    let unnamed := Json.mkObj [("vars", vars)]
    Binding.ofJson target args file = Binding.ofJson target args file (some name) ∧
    Binding.namesOfFile file = Binding.namesOfFile file (some name) ∧
    (∀ given : Option String, Binding.ofJson target args unnamed given =
      Binding.ofJson target args file) ∧
    ∀ other ≠ name, (Binding.ofJson target args file (some other)).toOption = none ∧
      (Binding.namesOfFile file (some other)).toOption = none

/-- The same file means the FP8 format of the target its kernel is built for. -/
def TargetFormatExpected : Prop :=
  let file := capturedFile [("kv", argument 0 (pointerTo "e4m3")), ("grad", argument 8 (pointerTo "e5m2"))]
  let bound (target : Target) := lookupIn target (capturedArgs target) file "_bwd_preprocess"
  bound .gfx942 "kv" = some (some (.kernarg 0 (.pointer (.float ⟨4, 3, 8, .fnuz⟩)))) ∧
  bound .gfx950 "kv" = some (some (.kernarg 0 (.pointer (.float ⟨4, 3, 7, .fn⟩)))) ∧
  bound .gfx942 "grad" = some (some (.kernarg 8 (.pointer (.float ⟨5, 2, 16, .fnuz⟩)))) ∧
  bound .gfx950 "grad" = some (some (.kernarg 8 (.pointer (.float ⟨5, 2, 15, .ieee⟩)))) ∧
  bound .gfx942 "kv.dtype" = some (some (.compileTimeString "e4m3fnuz")) ∧
  bound .gfx950 "kv.dtype" = some (some (.compileTimeString "e4m3fn"))

/-- The names of a file are those its entry writes, each once, however many there are. Its binding is
that of variables with exactly these names and of the extents of its cluster, so it has each of them. -/
def NamesOfFileExpected : Prop :=
  Binding.namesOfFile (capturedFile capturedVars) "_bwd_preprocess" =
    .ok ["DO", "Delta", "Out", "max_seqlen_q", "stride_delta_b", "stride_delta_h", "stride_dob",
      "stride_doh", "stride_dom", "stride_ob", "stride_oh", "stride_om"] ∧
  (Binding.namesOfFile (capturedFile capturedVars) "attn_fwd").toOption = none ∧
  (Binding.namesOfFile (.mkObj [("kernel", .str "f")]) "f").toOption = none ∧
  (∀ (kernel : String) (written : List (String × Json)), ∃ names,
    Binding.namesOfFile (.mkObj [("kernel", .str kernel), ("vars", .mkObj written)]) kernel =
      .ok names ∧ names.Nodup ∧ ∀ name, name ∈ names ↔ name ∈ written.map Prod.fst) ∧
  ∀ target args json (kernel : Option String) binding, Binding.ofJson target args json kernel = .ok binding →
    ∃ vars cluster : List (String × SrcVar), Binding.namesOfFile json kernel = .ok (vars.map Prod.fst) ∧
      (cluster = [] ∨ cluster.map Prod.fst = ["clusterDim.x", "clusterDim.y", "clusterDim.z"]) ∧
      binding = Binding.ofVars (vars ++ cluster) ∧ ∀ name ∈ vars.map Prod.fst, (binding name).isSome

/-- The readers parse the whole file they are given and add nothing to what it says. -/
def FileReadersExpected : Prop :=
  ∀ (path bindingPath : System.FilePath) (target : Target) (args : List Launch.Arg)
    (kernel : Option String) (symbol : String),
    let parsed (path : System.FilePath) : IO Json := do
      let text ← IO.FS.readFile path
      IO.ofExcept (Json.parse text)
    readBinding path target args kernel = (do
      let json ← parsed path
      IO.ofExcept (Binding.ofJson target args json kernel)) ∧
    readBindingNames path kernel = (do
      let json ← parsed path
      IO.ofExcept (Binding.namesOfFile json kernel)) ∧
    readNameBinding path bindingPath = (do
      let json ← parsed path
      let bindingJson ← parsed bindingPath
      IO.ofExcept (NameBinding.ofJson json bindingJson)) ∧
    readLaunchBinding path bindingPath target args symbol = (do
      let json ← parsed path
      let bindingJson ← parsed bindingPath
      IO.ofExcept (Binding.ofLaunch target args json bindingJson symbol))

/-! ### Kernel names -/

/-- Every entry the native captures launched has its source kernel's name, from the name the capture
lists it by and from its symbol. A C symbol is its own name. -/
def LaunchNamesExpected : Prop :=
  launchedEntries.length = 51 ∧
  ∀ entry ∈ launchedEntries, entryKernelName entry.listed = .ok entry.source ∧
    entryKernelName entry.symbol = .ok entry.source

/-- A character that is no bracket, comma or space. -/
def Plain (text : List Char) : Prop := ∀ char ∈ text, char ∉ "<>()[]{}, ".toList

/-- `kentry` launches the class among its template arguments, whichever it is. So two entries that
launch different classes have different names. The first form is that of the compilers' packed
binary32 dispatch, the second of older Composable Kernel. -/
def WrapperExpected : Prop :=
  kernelWrappers = ["ck_tile::kentry"] ∧
  ∀ name parameters arguments : String, name ≠ "" → Plain name.toList → Plain parameters.toList →
    Plain arguments.toList →
    srcKernelName ("std::enable_if<!(kattr_no_packed_fp32_ops_v<ck_tile::gfx950_t>), void>::type " ++
      "ck_tile::kentry<ck_tile::gfx950_t, 2, " ++ name ++ "<" ++ parameters ++ ">>(" ++ arguments) =
        .ok name ∧
    srcKernelName ("void ck_tile::kentry<1, " ++ name ++ "<" ++ parameters ++ ">>(" ++ arguments) =
      .ok name

/-- Return type, template arguments, parameters and anonymous namespaces are no part of a name. A
class inside a template keeps the template's name before its own. A wrapper without a class, and a
symbol whose encoding is not understood, are errors. -/
def KernelNameExpected : Prop :=
  srcKernelName "void flash::flash_fwd_kernel<flash::Traits<float>, false>(Flash_fwd_params)" =
    .ok "flash::flash_fwd_kernel" ∧
  srcKernelName "void flash::(anonymous namespace)::gather<int>(int)" = .ok "flash::gather" ∧
  srcKernelName "_bwd_preprocess" = .ok "_bwd_preprocess" ∧
  srcKernelName "unsigned int ns::Outer<(ns::Kind)0, 3>::run<2>(int (*)(int))" = .ok "ns::Outer::run" ∧
  mangledKernelName? "_ZN2ns5OuterILNS_4KindE0ELi3EE3runILi2EEEjPFiiE" = some "ns::Outer::run" ∧
  mangledKernelName? "_ZN5flash12_GLOBAL__N_16gatherIiEEvi" = some "flash::gather" ∧
  mangledKernelName? "_ZN2ns3fooIiE3barEv" = some "ns::foo::bar" ∧
  mangledKernelName? "_Z3runPf" = some "run" ∧
  mangledKernelName? "_ZN7ck_tile6kentryILi1E3runJiEEEvv" = some "run" ∧
  -- anonymous namespaces anywhere, and integers and lengths of several digits
  srcKernelName "a::(anonymous namespace)::b::(anonymous namespace)::k" = .ok "a::b::k" ∧
  mangledKernelName? "_ZN12_GLOBAL__N_13runIiEEvi" = some "run" ∧
  srcKernelName "void ck_tile::kentry<ck_tile::gfx950_t, 16, ns::K<int>>()" = .ok "ns::K" ∧
  mangledKernelName? "_ZN7ck_tile6kentryILi16EN2ns1KIiEEEEvv" = some "ns::K" ∧
  mangledKernelName? ("_ZN2ns100".toList ++ List.replicate 100 'k' ++ "Ev".toList |> String.ofList) =
    some ("ns::".toList ++ List.replicate 100 'k' |> String.ofList) ∧
  -- commas inside brackets separate no arguments, and an integer is an `int`
  srcKernelName "void ck_tile::kentry<decltype(f(1, 2, ns::Wrong<int>, 0)), 2, ns::K<int>>()" =
    .ok "ns::K" ∧
  mangledKernelName? "_ZN7ck_tile6kentryILj1E3runJiEEEvv" = none ∧
  (srcKernelName "void ck_tile::kentry<1u, run<int>>()").toOption = none ∧
  (srcKernelName "void ck_tile::kentry<a, b, 1, run<int>>()").toOption = none ∧
  (srcKernelName "void ck_tile::kentry<1, 2, run<int>>()").toOption = none ∧
  (srcKernelName "void run<(1>2)>()").toOption = none ∧
  mangledKernelName? "_ZN12_GLOBAL__N_1E" = none ∧
  (srcKernelName "").toOption = none ∧ (srcKernelName "void ck_tile::kentry<1>(int)").toOption = none ∧
  (srcKernelName "void ck_tile::kentry<ns::A, ns::B>(int)").toOption = none ∧
  -- a literal's type may be an enumeration without a namespace, whose name has a length like any other
  mangledKernelName? "_ZN2ns3fooIL2EE1EE3barEv" = some "ns::foo::bar" ∧
  mangledKernelName? "_ZN7ck_tile6kentryINS_8gfx950_tELi2EN2ns3fooIL2EE2EEEJEEEvDpT2_" = some "ns::foo" ∧
  mangledKernelName? "_ZN2ns3fooILNS_2EEE1ELin5ELPKi0ELSt4byte1EL3BoxIiE0EE3barEv" = some "ns::foo::bar" ∧
  mangledKernelName? "_ZN2ns3fooIL1EE3barEv" = none ∧ mangledKernelName? "_ZN2ns3fooIL12EE3barEv" = none ∧
  -- a braced expression has an `E` of its own, so a symbol with an expression is rejected
  mangledKernelName? "_ZN2ns5f_boxIXtl3BoxLi1EEEE3barEv" = none ∧
  mangledKernelName? "_ZN2ns6f_box2IXtl3BoxLi7EEEE3runILi3EEEvPf" = none ∧
  mangledKernelName? "_Z3fooIXtl3BoxLi1EEEEvv" = none ∧
  mangledKernelName? "_Z3fooIXplLi1ELi2EEEvv" = none ∧
  mangledKernelName? "_Z3fooILi1E3BoxIiEEvv" = some "foo" ∧
  mangledKernelName? "_Z4fooXILi1EEvv" = some "fooX" ∧
  mangledKernelName? "_Z3fooILi1E" = none ∧
  mangledKernelName? "_bwd_preprocess" = none ∧ mangledKernelName? "_ZN9short" = none ∧
  mangledKernelName? "_ZNS_3barEv" = none ∧ mangledKernelName? "_ZN2nsS_3barEv" = none ∧ mangledKernelName? "_ZN2ns3fooIZ4mainE" = none ∧
  mangledKernelName? "_ZN7ck_tile6kentryIfEEvv" = none ∧
  (entryKernelName "_ZN2nsplEv").toOption = none

/-- An encoding this reader does not know is an error wherever it stands among a template's
arguments, and so is a name component it does not know. `known` is every first character of an
argument that is read, besides digits and the lower-case letters of builtin types. -/
def UnknownEncodingRejects : Prop :=
  let known := "ELNIJPROKVDST".toList
  let rejected (symbol : List Char) : Prop := (entryKernelName (.ofList symbol)).toOption = none
  (∀ (before : List Char) (char : Char) (rest : List Char),
    (∀ c ∈ before, c.isLower ∨ c ∈ "PROKV".toList) →
    char ∉ known → char.isDigit = false → char.isLower = false →
    rejected ("_ZN2ns3fooI".toList ++ before ++ char :: rest) ∧
    rejected ("_ZN2ns3fooIN2ns3barI".toList ++ before ++ char :: rest) ∧
    rejected ("_ZN7ck_tile6kentryILi1EN2ns3barI".toList ++ before ++ char :: rest)) ∧
  -- of the encodings that begin with `D`, only `_Float16`, bit-precise integers and packs are read
  (∀ (char : Char) (rest : List Char), char ∉ "FBUp".toList →
    rejected ("_ZN2ns3fooID".toList ++ char :: rest)) ∧
  -- an operator, a constructor or a qualifier in the place of a name
  ∀ (char : Char) (rest : List Char), char ∉ "ESI".toList → char.isDigit = false →
    rejected ("_ZN2ns".toList ++ char :: rest)

/-! ### The grammar of kernel names

Written from how the demangler prints a signature and from the encoding of names in the Itanium C++
ABI. Each relation holds between a text and what it stands for. -/

/-- Each opening bracket with the one that closes it. -/
def brackets : List (Char × Char) := [('<', '>'), ('(', ')'), ('[', ']'), ('{', '}')]

/-- A text in which every bracket is closed by one of its own kind. The characters `outside` do not
appear outside its brackets. -/
inductive Closed : (outside : List Char) → List Char → Prop
  | nil {outside} : Closed outside []
  | char {outside char rest} (plain : char ∉ "<>()[]{}".toList) (allowed : char ∉ outside)
      (after : Closed outside rest) : Closed outside (char :: rest)
  | group {outside opening closing inner rest} (pair : (opening, closing) ∈ brackets)
      (inside : Closed [] inner) (after : Closed outside rest) :
      Closed outside (opening :: (inner ++ closing :: rest))

/-- A text and what is left of it without its anonymous namespaces, wherever and however many. -/
inductive WithoutAnonymous : List Char → List Char → Prop
  | nil : WithoutAnonymous [] []
  | anonymous {rest clean} (after : WithoutAnonymous rest clean) :
      WithoutAnonymous ("(anonymous namespace)::".toList ++ rest) clean
  | char {char rest clean} (other : ¬"(anonymous namespace)::".toList <+: char :: rest)
      (after : WithoutAnonymous rest clean) : WithoutAnonymous (char :: rest) (char :: clean)

/-- A qualified name with template argument lists after its parts, the name without the lists, and the
list at its end, which is empty where the name ends without one. -/
inductive QualifiedName : (text name list : List Char) → Prop
  | nil : QualifiedName [] [] []
  | char {text name list char} (before : QualifiedName text name list)
      (plain : char ∉ "<>()[]{}, ".toList) : QualifiedName (text ++ [char]) (name ++ [char]) []
  | list {text name list inner} (before : QualifiedName text name list) (inside : Closed [] inner) :
      QualifiedName (text ++ '<' :: (inner ++ ['>'])) name inner

/-- A signature: the words of a return type, each with a space after it, the qualified name, and the
parameters if there are any. -/
inductive Signature : (text name list : List Char) → Prop
  | name {text name list} (written : QualifiedName text name list) : Signature text name list
  | parameters {text name list after} (written : QualifiedName text name list) :
      Signature (text ++ '(' :: after) name list
  | returnType {word wordName wordList text name list}
      (written : QualifiedName word wordName wordList) (rest : Signature text name list) :
      Signature (word ++ ' ' :: text) name list

/-- The arguments of a template argument list, which the commas outside brackets separate. -/
def Separated (list : List Char) (arguments : List (List Char)) : Prop :=
  arguments ≠ [] ∧ list = [','].intercalate arguments ∧
    ∀ argument ∈ arguments, Closed [','] argument

/-- A decimal number of any number of digits. -/
def Number (digits : List Char) : Prop := digits ≠ [] ∧ ∀ digit ∈ digits, digit.isDigit = true

/-- An argument that is an integer of type `int`, printed after the spaces that follow a comma. Other
types have a suffix or a cast. -/
def IntegerArgument (argument : List Char) : Prop :=
  ∃ spaces digits, argument = spaces ++ digits ∧ (∀ space ∈ spaces, space = ' ') ∧ Number digits

/-- The class that `kentry<[architecture,] minimum block size, Kernel, Arguments…>` launches. -/
inductive Launches : (arguments : List (List Char)) → (kernel : List Char) → Prop
  | size {size kernel rest} (integer : IntegerArgument size) (launched : ¬IntegerArgument kernel) :
      Launches (size :: kernel :: rest) kernel
  | architecture {architecture size kernel rest} (class_ : ¬IntegerArgument architecture)
      (integer : IntegerArgument size) (launched : ¬IntegerArgument kernel) :
      Launches (architecture :: size :: kernel :: rest) kernel

/-- The source kernel's name in a demangled entry. -/
inductive DemangledNames (listed : List Char) : (source : List Char) → Prop
  | function {text name list} (clean : WithoutAnonymous listed text)
      (written : Signature text name list) (own : name ≠ "ck_tile::kentry".toList)
      (given : name ≠ []) : DemangledNames listed name
  | wrapper {text list arguments launched name launchedList} (clean : WithoutAnonymous listed text)
      (written : Signature text "ck_tile::kentry".toList list)
      (separated : Separated list arguments) (launches : Launches arguments launched)
      (named : Signature launched name launchedList) (given : name ≠ []) :
      DemangledNames listed name

/-- The value of decimal digits, the most significant first. -/
def decimal : List Char → ℕ
  | [] => 0
  | digit :: rest => (digit.toNat - '0'.toNat) * 10 ^ rest.length + decimal rest

/-- An identifier has a character, and its first is no digit. -/
def IsName (name : List Char) : Prop := ∃ char rest, name = char :: rest ∧ char.isDigit = false

/-- `<source-name>`: an identifier after its length, a number of any number of digits. -/
def SourceName (text : List Char) (name : String) : Prop :=
  ∃ digits, text = digits ++ name.toList ∧ Number digits ∧ decimal digits = name.length ∧
    IsName name.toList

/-- The parts of a template argument that have no bracket of their own. Digits are the length of a name. In
the type of a literal, `after` is the place behind the part: more of the type, the arguments of the named type
or the value, or the value. -/
inductive ArgumentPart : List Char → (after : Place) → Prop
  /-- a pointer, a reference or a qualifier, or `u` before the name of a vendor's type -/
  | qualifier {char} (read : char ∈ "PROKVru".toList) : ArgumentPart [char] .type
  /-- a builtin type -/
  | letter {char} (read : char.isLower = true) (own : char ≠ 'r' ∧ char ≠ 'u') : ArgumentPart [char] .value
  | name {text name} (written : SourceName text name) : ArgumentPart text .named
  /-- a pack expansion -/
  | pack : ArgumentPart "Dp".toList .type
  /-- `std`, before a name in it -/
  | std : ArgumentPart "St".toList .type
  /-- `DF16b`, `DF16_` and `DF32x` -/
  | float {digits mark} (size : Number digits) (kind : mark ∈ "b_x".toList) :
      ArgumentPart ('D' :: 'F' :: (digits ++ [mark])) .value
  /-- `_BitInt(8)` and `unsigned _BitInt(8)` -/
  | integer {kind digits} (sign : kind ∈ "BU".toList) (size : Number digits) :
      ArgumentPart ('D' :: kind :: (digits ++ ['_'])) .value
  | substitution {place} (read : ∀ char ∈ place, char.isDigit = true ∨ char.isUpper = true) :
      ArgumentPart ('S' :: (place ++ ['_'])) .named
  | parameter {place} (read : ∀ char ∈ place, char.isDigit = true) :
      ArgumentPart ('T' :: (place ++ ['_'])) .named

/-- What a bracket holds from a place on, with the `E` that closes it. `L` opens a literal, a type and then a
value of digits and lower-case letters. `N`, `I` and `J` open a nested name, a template argument list and a pack.
An expression, which `X` opens, is not read, because its operators have brackets of their own. -/
inductive Inside : Place → List Char → Prop
  | close : Inside .list ['E']
  | literal {text rest} (written : Inside .type text) (after : Inside .list rest) :
      Inside .list ('L' :: (text ++ rest))
  | bracket {opening text rest} (opens : opening ∈ "NIJ".toList) (list : Inside .list text)
      (after : Inside .list rest) : Inside .list (opening :: (text ++ rest))
  | part {text place rest} (read : ArgumentPart text place) (after : Inside .list rest) :
      Inside .list (text ++ rest)
  /-- a literal whose type is a nested name -/
  | nested {text rest} (name : Inside .list text) (value : Inside .value rest) :
      Inside .type ('N' :: (text ++ rest))
  | type {text place rest} (read : ArgumentPart text place) (after : Inside place rest) :
      Inside .type (text ++ rest)
  /-- the template arguments of a literal's type -/
  | arguments {text rest} (list : Inside .list text) (value : Inside .value rest) :
      Inside .named ('I' :: (text ++ rest))
  | character {place char rest} (behind : place = .named ∨ place = .value)
      (read : char.isDigit = true ∨ char.isLower = true) (after : Inside .value rest) :
      Inside place (char :: rest)
  | closeLiteral {place} (behind : place = .named ∨ place = .value) : Inside place ['E']

/-- The parts of a nested name, their identifiers, and the template argument list at the end with its
`E`. `S_` stands for the first name of the symbol, `first`. -/
inductive NestedParts (first : Option String) : List Char → List String → List Char → Prop
  | nil : NestedParts first [] [] []
  | name {text names list written name} (before : NestedParts first text names list)
      (read : SourceName written name) : NestedParts first (text ++ written) (names ++ [name]) []
  | substitution {text names list name} (before : NestedParts first text names list)
      (is : first = some name) : NestedParts first (text ++ ['S', '_']) (names ++ [name]) []
  | list {text names list inner} (before : NestedParts first text names list) (after : names ≠ [])
      (inside : Inside .list inner) : NestedParts first (text ++ 'I' :: inner) names inner

/-- A name in a symbol, its identifiers, and the template argument list a nested one ends with. -/
inductive MangledName (first : Option String) : List Char → List String → List Char → Prop
  | nested {text names list} (parts : NestedParts first text names list) (given : names ≠ []) :
      MangledName first ('N' :: (text ++ ['E'])) names list
  | plain {text name} (read : SourceName text name) : MangledName first text [name] []

/-- Identifiers as a qualified name. `_GLOBAL__N_1` is an anonymous namespace, which has no name. -/
def Qualified (names : List String) (source : String) : Prop :=
  names.filter (· ≠ "_GLOBAL__N_1") ≠ [] ∧
    source = "::".intercalate (names.filter (· ≠ "_GLOBAL__N_1"))

/-- A template argument list directly behind a name is one the grammar has. -/
def ArgumentsRead (after : List Char) : Prop :=
  ∀ rest, after = 'I' :: rest → ∃ inner later, Inside .list inner ∧ rest = inner ++ later

/-- The source kernel's name in a symbol. The template arguments behind the name have to be read, and the
parameters after them are not. A wrapper's integer is an `int` of any number of digits, `Li16E`. -/
inductive MangledNames : (symbol : List Char) → (source : String) → Prop
  | function {text names list after source} (written : MangledName none text names list)
      (named : Qualified names source) (own : source ≠ "ck_tile::kentry")
      (read : ArgumentsRead after) :
      MangledNames ('_' :: 'Z' :: (text ++ after)) source
  | wrapper {text names list after architecture digits kernel launched launchedList rest source}
      (written : MangledName none text names list) (wraps : Qualified names "ck_tile::kentry")
      (arguments : list = architecture ++ 'L' :: 'i' :: (digits ++ 'E' :: (kernel ++ rest)))
      (class_ : architecture = [] ∨ ∃ inner classNames classList, architecture = 'N' :: inner ∧
        MangledName names.head? architecture classNames classList)
      (size : Number digits) (launches : MangledName names.head? kernel launched launchedList)
      (named : Qualified launched source) (read : ArgumentsRead after) :
      MangledNames ('_' :: 'Z' :: (text ++ after)) source

/-- The source kernel's name in the name a tool lists an entry by, a symbol or its demangled form. -/
def KernelNamed (listed source : String) : Prop :=
  if "_Z".toList <+: listed.toList then MangledNames listed.toList source
  else DemangledNames listed.toList source.toList

/-- An entry's kernel is read exactly where the grammar names one, and it is the one named. -/
def EntryNameExact : Prop :=
  ∀ listed source, entryKernelName listed = .ok source ↔ KernelNamed listed source

/-- A path is given below the official checkout that holds it. Composable Kernel is a submodule of
AITER. A file elsewhere, such as an installed copy, has no such path. -/
def SrcFileExpected : Prop :=
  srcFile "/work/aiter/aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/bwd.py" =
    some "aiter/ops/triton/_triton_kernels/flash_attn_triton_amd/bwd.py" ∧
  srcFile "/aiter/csrc/kernels/mhc_kernels.cu" = some "csrc/kernels/mhc_kernels.cu" ∧
  srcFile "/w/aiter/third_party/composable_kernel/include/ck_tile/ops/fmha/kernel/fmha_bwd_kernel.hpp" =
    some "include/ck_tile/ops/fmha/kernel/fmha_bwd_kernel.hpp" ∧
  srcFile "composable_kernel/library/src/k.cpp" = some "library/src/k.cpp" ∧
  srcFile "/w/composable_kernel/example/ck_tile/01_fmha/fmha_fwd.cpp" =
    some "example/ck_tile/01_fmha/fmha_fwd.cpp" ∧
  srcFile "/w/flash-attention/csrc/flash_attn_ck/mha_fwd_kvcache.cpp" =
    some "csrc/flash_attn_ck/mha_fwd_kvcache.cpp" ∧
  srcFile "/usr/lib/python3/site-packages/aiter/ops/mha.py" = none ∧ srcFile "bwd.py" = none ∧
  srcFile "/w/other/csrc/k.cu" = none ∧ srcFile "" = none

/-- Each official checkout with a directory of it that holds kernel source. -/
def officialDirectories : List (String × String) :=
  [("aiter", "aiter"), ("aiter", "csrc"), ("composable_kernel", "include"),
   ("composable_kernel", "library"), ("composable_kernel", "example"), ("flash-attention", "csrc")]

/-- For every path, given by its components: the file's path starts at the first component that is a
source directory directly below its official checkout. Without one the path is none. -/
def SrcFileExact : Prop :=
  ∀ components : List String, components ≠ [] → (∀ name ∈ components, '/' ∉ name.toList) →
    let file := srcFile ("/".intercalate components)
    (∀ before root directory below, components = before ++ root :: directory :: below →
      (root, directory) ∈ officialDirectories →
      (∀ outer inner, [outer, inner] <:+: before ++ [root] → (outer, inner) ∉ officialDirectories) →
      file = some ("/".intercalate (directory :: below))) ∧
    ((∀ outer inner, [outer, inner] <:+: components → (outer, inner) ∉ officialDirectories) →
      file = none)

/-- What a name binding gives a symbol: the source kernel's name and file, no kernel, or an error in
the file. -/
def namedIn (file binding : Json) (symbol : String) : Option (Option (String × Option String)) :=
  (NameBinding.ofJson file binding).toOption.map fun names =>
    (names symbol).map fun kernel => (kernel.srcName, kernel.file)

/-- A Triton file has one entry, and whatever its symbol it is the source function the file names, or
the method its binding names. The official launches of `_fp8_mqa_logits_kernel` on gfx942 and of
`_gluon_fp8_mqa_logits_kernel` on gfx950 have symbols with the compile-time arguments appended. -/
def TritonNamesExpected : Prop :=
  (∀ name path symbol : String,
    let file := Json.mkObj [("kernel", .str name), ("file", .str path)]
    namedIn file .null symbol = some (some (name, srcFile path)) ∧
    ∀ method : String, namedIn file (.mkObj [("kernel", .str name), ("qualname", .str method)]) symbol =
      some (some (method, srcFile path))) ∧
  let file (name path : String) : Json := .mkObj [("kernel", .str name), ("file", .str path)]
  namedIn (file "_fp8_mqa_logits_kernel"
      "/w/aiter/aiter/ops/triton/_triton_kernels/attention/fp8_mqa_logits.py") .null
      "_fp8_mqa_logits_kernel_NUM_HEADS_32_HEAD_SIZE_128_BLOCK_KV_64" =
    some (some ("_fp8_mqa_logits_kernel",
      some "aiter/ops/triton/_triton_kernels/attention/fp8_mqa_logits.py")) ∧
  namedIn (file "_gluon_fp8_mqa_logits_kernel" "fp8_mqa_logits.py") .null
      ("_gluon_fp8_mqa_logits_kernel_NUM_HEADS_32_HEAD_SIZE_128_BLOCK_KV_64_NUM_WARPS_2_" ++
        "NUM_BUFFERS_2_NUM_CHAINS_1_USE_BUFFER_LOAD_1_USE_BUFFER_STORE_1_USE_PADDED_SHARED_LAYOUT_1_" ++
        "BLOCK_M_1_MFMA_NONK_DIM_32_M_CHUNK_0_UNROLL_2_RELAXED_STORE_0_HAS_KV_SPLIT_0") =
    some (some ("_gluon_fp8_mqa_logits_kernel", none))

/-- A class file names exactly the symbols it lists, however many. Each is of the class its binding
gives it, the first if there are several, and otherwise of the file's class. -/
def ClassNamesExpected : Prop :=
  ∀ (className path symbol : String) (symbols : List String) (classes : List (String × String)),
    let file := Json.mkObj [("class", .str className), ("file", .str path),
      ("kernels", .arr (symbols.map Json.str).toArray)]
    let binding := Json.mkObj [("kernels", .arr (classes.map fun entry =>
      Json.mkObj [("kernel", .str entry.1), ("class", .str entry.2)]).toArray)]
    namedIn file .null symbol =
      some (if symbol ∈ symbols then some (className, srcFile path) else none) ∧
    namedIn file binding symbol = some (if symbol ∈ symbols then
      some ((classes.lookup symbol).getD className, srcFile path) else none)

/-- A file of several kernels names exactly the symbols it lists, each by the name it is listed
with. One entry that names no kernel makes the file an error. -/
def ListedNamesExpected : Prop :=
  ∀ (path symbol : String) (entries : List (String × String)),
    let file := Json.mkObj [("file", .str path), ("kernels", .arr (entries.map fun entry =>
      Json.mkObj [("name", .str entry.1), ("demangled", .str entry.2)]).toArray)]
    (∀ sources : List String, entries.map (fun entry => entryKernelName entry.2) = sources.map .ok →
      namedIn file .null symbol = some (((entries.map Prod.fst).zip sources).lookup symbol |>.map
        fun source => (source, srcFile path))) ∧
    ((∃ entry ∈ entries, (entryKernelName entry.2).toOption = none) →
      namedIn file .null symbol = none)

/-- Each symbol of a file of several kernels names its own source kernel, and other symbols none. A
Triton file names its one kernel for every symbol. -/
def NameBindingExpected : Prop :=
  let named := namedIn
  let path := ("file", Json.str "/w/aiter/aiter/ops/bwd.py")
  let triton := Json.mkObj [("kernel", .str "_bwd_preprocess"), path]
  let method := Json.mkObj [("kernel", .str "_bwd_preprocess"), ("qualname", .str "Backward.kernel")]
  let hip := Json.mkObj [path, ("kernels", .arr #[
    .mkObj [("name", .str "_Z1fv"), ("demangled", .str "void ns::f<1>(P)")],
    .mkObj [("name", .str "g.kd"), ("demangled", .str "_ZN2ns1gIiEEvv")]])]
  let unnamed := Json.mkObj [("kernels", .arr #[
    .mkObj [("name", .str "f"), ("demangled", .str "void ns::f<1>(P)")],
    .mkObj [("name", .str "g"), ("demangled", .str "_ZN2nsplEv")]])]
  let classes := Json.mkObj [("class", .str "Forward"), path, ("kernels", .arr #[.str "k0", .str "k1"])]
  let perKernel := Json.mkObj [("kernels", .arr #[
    .mkObj [("kernel", .str "k1"), ("class", .str "Decode")], .mkObj [("kernel", .str "k0")]])]
  named triton .null "_bwd_preprocess" = some (some ("_bwd_preprocess", some "aiter/ops/bwd.py")) ∧
  named triton .null "_bwd_preprocess_BLOCK_M_128" =
    some (some ("_bwd_preprocess", some "aiter/ops/bwd.py")) ∧
  named triton method "_bwd_preprocess" = some (some ("Backward.kernel", some "aiter/ops/bwd.py")) ∧
  named hip .null "_Z1fv" = some (some ("ns::f", some "aiter/ops/bwd.py")) ∧
  named hip .null "g.kd" = some (some ("ns::g", some "aiter/ops/bwd.py")) ∧
  named hip .null "_Z1h" = some none ∧ named unnamed .null "f" = none ∧
  named classes .null "k1" = some (some ("Forward", some "aiter/ops/bwd.py")) ∧
  named classes perKernel "k1" = some (some ("Decode", some "aiter/ops/bwd.py")) ∧
  named classes perKernel "k0" = some (some ("Forward", some "aiter/ops/bwd.py")) ∧
  named classes perKernel "k2" = some none ∧
  named (.mkObj [("kernel", .str "f"), ("file", .str "bwd.py")]) .null "f" = some (some ("f", none)) ∧
  named (.mkObj []) .null "f" = none

/-- The list that is a member of an object. -/
def listAt (json : Json) (field : String) : Option (List Json) :=
  match json.getObjVal? field with
  | .ok (.arr entries) => some entries.toList
  | _ => none

/-- The class of the first entry of a binding file that has the kernel's name and a class. -/
def classGiven (binding : Json) (symbol : String) : Option String :=
  ((listAt binding "kernels").getD []).findSome? fun entry =>
    if textAt entry "kernel" = some symbol then textAt entry "class" else none

/-- A symbol of a list, and one with the name its entry is listed by. -/
def listedSymbol : Json → Option String
  | .str symbol => some symbol
  | _ => none

def listedKernel (entry : Json) : Option (String × String) :=
  match textAt entry "name", textAt entry "demangled" with
  | some symbol, some listed => (entryKernelName listed).toOption.map (symbol, ·)
  | _, _ => none

/-- What any file names, in the order of the PTX reader. A `class` needs a list of symbols. Without
one, a list names each of its entries. A file with neither, such as a Triton file whose `kernels` is
no list, names its one `kernel` for every symbol. The source file is the member `file`. -/
def NameBindingExact : Prop :=
  ∀ (json binding : Json) (symbol : String),
    let file := (textAt json "file").bind srcFile
    namedIn json binding symbol =
      match textAt json "class", listAt json "kernels", textAt json "kernel" with
      | some className, some entries, _ => (entries.mapM listedSymbol).map fun symbols =>
          if symbol ∈ symbols then some ((classGiven binding symbol).getD className, file) else none
      | some _, none, _ => none
      | none, some entries, _ => (entries.mapM listedKernel).map fun kernels =>
          (kernels.lookup symbol).map fun source => (source, file)
      | none, none, some name => some (some ((textAt binding "qualname").getD name, file))
      | none, none, none => none

/-- Only `S_` stands for the symbol's first name. Any other substitution, `S0_` and the later ones
and `St` among them, in the place of a name is an error: at the start, after a name, and in the class
a wrapper launches. -/
def SubstitutionRejects : Prop :=
  let rejected (symbol : List Char) : Prop := (entryKernelName (.ofList symbol)).toOption = none
  (∀ (char : Char) (rest : List Char), char ≠ '_' →
    rejected ("_ZNS".toList ++ char :: rest) ∧ rejected ("_ZN2nsS".toList ++ char :: rest)) ∧
  ∀ (number : List Char), number ≠ [] → (∀ char ∈ number, char.isDigit ∨ char.isUpper) →
    rejected ("_ZN7ck_tile6kentryILi1ENS".toList ++ number ++ "_3barEEEvv".toList)

/-! ### The binding of a launched symbol -/

/-- The name that a binding file has for a launched symbol: the function a Triton file names, and else
the symbol. -/
def nameInBinding (json : Json) (symbol : String) : String :=
  match listAt json "kernels", textAt json "kernel" with
  | none, some name => name
  | _, _ => symbol

/-- A symbol's source kernel is what the name file gives it, and its binding that of the kernel's entry
in the binding file. There is nothing for a symbol without a source kernel or without an entry. -/
def LaunchBindingExact : Prop :=
  ∀ (target : Target) (args : List Launch.Arg) (json bindingJson : Json) (symbol : String)
    (kernel : SrcKernel) (binding : Binding),
    Binding.ofLaunch target args json bindingJson symbol = .ok (kernel, binding) ↔
      namedIn json bindingJson symbol = some (some (kernel.srcName, kernel.file)) ∧
      Binding.ofJson target args bindingJson (some (nameInBinding json symbol)) = .ok binding

/-- What a launch gives a name: the source kernel, its file, and what the name is bound to. -/
def launchedIn (target : Target) (args : List Launch.Arg) (json bindingJson : Json)
    (symbol name : String) : Option (String × Option String × Option SrcVar) :=
  (Binding.ofLaunch target args json bindingJson symbol).toOption.map fun launch =>
    (launch.1.srcName, launch.1.file, launch.2 name)

/-- A Triton kernel launched by any symbol, such as one that ends in compile-time arguments, has the
binding of its source function, though the symbol is no name in the binding file. A method is named by
its `qualname`. A binding file of another function is an error. The last part is the captured
`_bwd_preprocess`. -/
def TritonLaunchExpected : Prop :=
  (∀ (target : Target) (args : List Launch.Arg) (name path symbol method : String) (vars : Json),
    let file := Json.mkObj [("kernel", .str name), ("file", .str path)]
    let binding := Json.mkObj [("kernel", .str name), ("vars", vars)]
    let ofMethod := Json.mkObj [("kernel", .str name), ("qualname", .str method), ("vars", vars)]
    Binding.ofLaunch target args file binding symbol = (Binding.ofJson target args binding).map
      (fun binding => ({ srcName := name, file := srcFile path }, binding)) ∧
    Binding.ofLaunch target args file ofMethod symbol = (Binding.ofJson target args binding).map
      (fun binding => ({ srcName := method, file := srcFile path }, binding)) ∧
    (symbol ≠ name → (Binding.ofJson target args binding (some symbol)).toOption = none) ∧
    ∀ other ≠ name, (Binding.ofLaunch target args file
      (.mkObj [("kernel", .str other), ("vars", vars)]) symbol).toOption = none) ∧
  ∀ target : Target,
    let file := Json.mkObj [("kernel", .str "_bwd_preprocess"), ("file", .str "/w/aiter/aiter/bwd.py")]
    launchedIn target (capturedArgs target) file (capturedFile capturedVars)
      "_bwd_preprocess_BLOCK_M_128_BLOCK_H_32" "DO" =
        some ("_bwd_preprocess", some "aiter/bwd.py", some (.kernarg 8 (.pointer (.float .bf16))))

/-- A kernel of a file that lists symbols has the binding entry of its own symbol, so two instances of
one template have different bindings. A symbol that either file lacks is an error. -/
def ListedLaunchExpected : Prop :=
  ∀ target : Target,
    let kernel (symbol listed : String) : Json :=
      .mkObj [("name", .str symbol), ("demangled", .str listed)]
    let names := Json.mkObj [("kernels", .arr #[kernel "_Z1fILi1EEvv" "void f<1>()",
      kernel "_Z1fILi2EEvv" "void f<2>()", kernel "_Z1gv" "g()"])]
    let entry (symbol : String) (value : ℤ) : Json := .mkObj [("kernel", .str symbol),
      ("vars", .mkObj [("n", .mkObj [("compileTime", .num value)])])]
    let binding := Json.mkObj [("kernels", .arr #[entry "_Z1fILi1EEvv" 1, entry "_Z1fILi2EEvv" 2,
      entry "_Z1hv" 3])]
    let launched (symbol : String) := launchedIn target [] names binding symbol "n"
    launched "_Z1fILi1EEvv" = some ("f", none, some (.compileTime 1)) ∧
    launched "_Z1fILi2EEvv" = some ("f", none, some (.compileTime 2)) ∧
    launched "_Z1gv" = none ∧ launched "_Z1hv" = none

end AMDGPU.Lowering.Contract
