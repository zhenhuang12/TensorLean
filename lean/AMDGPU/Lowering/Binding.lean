import AMDGPU.Frontend.Launch
import AMDGPU.Semantics.FloatFormat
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
bound only where the program chooses a grouping (`readCluster`). -/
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
A file of several kernels lists such entries under `kernels`.

An AMDGPU kernel in the place of one with tensor maps has an argument for each field of a descriptor that its source names. The
entry says which field it is, as in a PTX binding, and where the argument is:
```
"dA[0]": {"tensorMap": {"param": "params", "byteOffset": 32}, "field": {"stride": 0, "elementBytes": 2},
          "kernarg": 8, "srcType": {"int": {"width": 32, "signed": true}}}
```
A stride or an extent is an integer whatever type the source gives the variable. The argument has the source's type if that is an
integer, and is a 64-bit unsigned integer otherwise. `"kernargType"` gives another integer type for it. No other variable may use
bytes of the argument, except one for the same field.

The member `"clusterDim": {"x": 2, "y": 1, "z": 1}` of a kernel's entry gives the workgroups that the program treats as a cluster.
-/

/-- A format by its short name, or by a name that says which FP8 or BF8 format is meant. The short
names `e4m3` and `e5m2` are the target's own: FNUZ on gfx942 and OCP on gfx950. `e4m3fn` and
`e5m2ocp` are the OCP formats, which the short names mean in a PTX binding. -/
def readFormat (target : Target) : Json → Except String FloatFormat
  | .str "f16" | .str "fp16" => .ok .fp16
  | .str "bf16" => .ok .bf16
  | .str "f32" | .str "fp32" => .ok .fp32
  | .str "f64" => .ok ⟨11, 52, 1023, .ieee⟩
  | .str "e4m3" => .ok target.fp8
  | .str "e4m3fn" => .ok .e4m3fn
  | .str "e4m3fnuz" => .ok .e4m3fnuz
  | .str "e5m2" => .ok target.bf8
  | .str "e5m2fnuz" => .ok e5m2fnuz
  | .str "e5m2ocp" => .ok .e5m2
  | json => .error s!"not a float format: {json}"

def readWidth (json : Json) : Except String Width := do
  match ← json.getNat? with
  | 8 => .ok .w8
  | 16 => .ok .w16
  | 32 => .ok .w32
  | 64 => .ok .w64
  | bits => .error s!"not a width: {bits}"

/-- A member of an object is smaller than the object. -/
theorem sizeOf_member {json value : Json} {field : String}
    (found : json.getObjVal? field = .ok value) : sizeOf value < sizeOf json := by
  have inTree : ∀ tree : Std.DTreeMap.Internal.Impl String (fun _ => Json),
      Std.DTreeMap.Internal.Impl.Const.get? tree field = some value →
        sizeOf value < sizeOf tree := by
    intro tree
    induction tree with
    | leaf => intro read; simp [Std.DTreeMap.Internal.Impl.Const.get?] at read
    | inner size key member left right inLeft inRight =>
      intro read
      simp only [Std.DTreeMap.Internal.Impl.Const.get?] at read
      split at read
      · have := inLeft read; simp; omega
      · have := inRight read; simp; omega
      · cases read; simp; omega
  cases json with
  | obj fields =>
    obtain ⟨⟨tree⟩⟩ := fields
    simp only [Json.getObjVal?] at found
    split at found
    · rename_i read
      cases found
      have := inTree tree read
      simp only [Json.obj.sizeOf_spec, Std.TreeMap.Raw.mk.sizeOf_spec,
        Std.DTreeMap.Raw.mk.sizeOf_spec]
      omega
    · cases found
  | _ => cases found

/-- A source type, behind any number of pointers. -/
def readType (target : Target) (json : Json) : Except String SrcType :=
  match _found : json.getObjVal? "pointer" with
  | .ok pointee => (readType target pointee).map .pointer
  | .error _ =>
    match json, json.getObjVal? "float", json.getObjVal? "int" with
    | .str "bool", _, _ => .ok .bool
    | _, .ok format, _ => (readFormat target format).map .float
    | _, _, .ok int => do
      return .int (← readWidth (← int.getObjVal? "width")) (← (← int.getObjVal? "signed").getBool?)
    | _, _, _ => .error s!"not a source type: {json}"
termination_by sizeOf json
decreasing_by exact sizeOf_member ‹_›

namespace Ptx

/-- A field of a tensor map descriptor. A stride is that of dimension `k + 1`, in elements of `elementBytes` bytes. -/
inductive Field where
  | base
  | stride (k elementBytes : ℕ)
  | dim (k : ℕ)
  deriving DecidableEq

end Ptx

/-- A field of a descriptor and the argument that holds it. PTX names the descriptor by its parameter and the offset there. -/
structure DescriptorField where
  name : String
  byteOffset : ℕ
  field : Ptx.Field
  /-- the kernarg offset of the argument -/
  offset : ℕ
  /-- the type that the source gives the variable -/
  type : SrcType
  /-- the type of the argument -/
  argument : SrcType
  deriving DecidableEq

def DescriptorField.var (descriptor : DescriptorField) : SrcVar := .kernarg descriptor.offset descriptor.argument

/-- The type of an argument with a stride or an extent, where the entry does not give it. -/
def SrcType.counted : SrcType → SrcType
  | .int width signed => .int width signed
  | _ => .int .w64 false

/-- The type of the argument for a field. Only an integer can hold a stride or an extent, and a base address has the type of the
variable. -/
def readArgument (target : Target) (json : Json) (field : Ptx.Field) (type : SrcType) : Option SrcType :=
  match field, json.getObjVal? "kernargType" with
  | .base, .error _ => some type
  | .base, .ok _ => none
  | _, .error _ => some type.counted
  | _, .ok given =>
    match readType target given with
    | .ok (.int width signed) => some (.int width signed)
    | _ => none

/-- The types that a PTX binding can write. -/
def SrcType.inPtx : SrcType → Bool
  | .float format => decide (format ∈ [.fp16, .bf16, .fp32, ⟨11, 52, 1023, .ieee⟩, .e4m3fn, .e5m2])
  | .int .. | .bool => true
  | .pointer target => target.inPtx

/-- Whether the field has a value in a PTX launch and a type of PTX. A base address is a pointer, and a stride in elements of no
bytes has no value. -/
def DescriptorField.hasArgument (descriptor : DescriptorField) : Bool :=
  match descriptor.field, descriptor.type with
  | .base, .pointer target => target.inPtx
  | .base, _ => false
  | .stride _ elementBytes, type => elementBytes != 0 && type.inPtx
  | .dim _, type => type.inPtx

/-- Whether two variables use a byte of the kernarg segment together. -/
def SrcVar.overlaps : SrcVar → SrcVar → Bool
  | .kernarg first type, .kernarg second other =>
    match type.width?, other.width? with
    | some width, some wide => decide (first < second + wide.bytes ∧ second < first + width.bytes)
    | _, _ => false
  | _, _ => false

/-- Whether two entries name the same field of the same descriptor. -/
def DescriptorField.SameField (first second : DescriptorField) : Prop :=
  first.name = second.name ∧ first.byteOffset = second.byteOffset ∧ first.field = second.field

instance (first second : DescriptorField) : Decidable (first.SameField second) := inferInstanceAs (Decidable (_ ∧ _))

/-- Two entries for the same field name the same argument. A stride or an extent may have one argument for each type, and the
pointers to a base address may differ in their targets. Arguments with common bytes are for the same field and start together, so
that one number gives the bytes of both. -/
def DescriptorField.agrees (first second : DescriptorField) : Bool :=
  decide ((first.SameField second → (first.field = .base → first.offset = second.offset) ∧
      (first.type = second.type → first.offset = second.offset ∧ first.argument = second.argument)) ∧
    (first.var.overlaps second.var = true → first.SameField second ∧ first.offset = second.offset))

def natMember? (json : Json) (member : String) : Option ℕ :=
  match json.getObjVal? member with
  | .ok value => value.getNat?.toOption
  | .error _ => none

/-- `"base"`, `{"dim": k}` or `{"stride": k, "elementBytes": b}`. An object with both is an extent, as for the PTX reader. -/
def readField (json : Json) : Option Ptx.Field :=
  match json, json.getObjVal? "dim" with
  | .str "base", _ => some .base
  | _, .ok k => k.getNat?.toOption.map .dim
  | _, _ => do some (.stride (← natMember? json "stride") (← natMember? json "elementBytes"))

/-- The field of a descriptor that an entry names, with its argument. -/
def readDescriptor (target : Target) (json : Json) : Option DescriptorField := do
  let map ← (json.getObjVal? "tensorMap").toOption
  let name ← (← (map.getObjVal? "param").toOption).getStr?.toOption
  let byteOffset ← natMember? map "byteOffset"
  let field ← readField (← (json.getObjVal? "field").toOption)
  let offset ← natMember? json "kernarg"
  let type ← (readType target (← (json.getObjVal? "srcType").toOption)).toOption
  let argument ← readArgument target json field type
  let descriptor : DescriptorField := { name, byteOffset, field, offset, type, argument }
  if descriptor.hasArgument then some descriptor else none

/-- One variable. An entry written as several kinds is the first of `compileTime`,
`compileTimeReal`, `compileTimeString`, `tensorMap` and an argument, the order of the PTX reader. A field of a tensor map is the
argument that holds it. -/
def readVar (target : Target) (json : Json) : Except String SrcVar :=
  match json.getObjVal? "compileTime", json.getObjVal? "compileTimeReal",
    json.getObjVal? "compileTimeString", json.getObjVal? "tensorMap", json.getObjVal? "kernarg" with
  | .ok value, _, _, _, _ => return .compileTime (← value.getInt?)
  | _, .ok (.num value), _, _, _ => .ok (.compileTimeReal (value.mantissa / 10 ^ value.exponent))
  | _, _, .ok (.str name), _, _ => .ok (.compileTimeString name)
  | _, _, _, .ok _, _ =>
    match readDescriptor target json with
    | some descriptor => .ok descriptor.var
    | none => .error "a field of a tensor map without an AMDGPU argument"
  | _, _, _, _, .ok offset => do
    return .kernarg (← offset.getNat?) (← readType target (← json.getObjVal? "srcType"))
  | _, _, _, _, _ => .error s!"not an AMDGPU variable: {json}"

/-- Read one variable and check it against the code object's arguments. -/
def readEntry (target : Target) (args : List Launch.Arg) (entry : String × Json) :
    Except String (String × SrcVar) :=
  match readVar target entry.2 with
  | .error message => .error s!"{entry.1}: {message}"
  | .ok var =>
    if var.fits args then .ok (entry.1, var)
    else .error s!"{entry.1}: outside the kernel arguments of the code object"

/-- The field of a descriptor that an entry is read as. An entry that is also written as a constant is none. -/
def descriptorOf (target : Target) (json : Json) : Option DescriptorField :=
  match readVar target json with
  | .ok (.kernarg _ _) => readDescriptor target json
  | _ => none

/-- Whether the first entry is a field of a descriptor whose argument the second does not allow: that of another variable, or a
second one for the same field. -/
def clashes (target : Target) (first second : Json) : Bool :=
  match descriptorOf target first, descriptorOf target second, readVar target second with
  | some one, some other, _ => !one.agrees other
  | some one, none, .ok other => one.var.overlaps other
  | _, _, _ => false

/-- The variables of one kernel's entry. -/
def readVars (target : Target) (args : List Launch.Arg) (json : Json) :
    Except String (List (String × SrcVar)) :=
  match json.getObjVal? "vars" with
  | .ok (.obj vars) => do
    let entries := vars.toList
    let read ← entries.mapM (readEntry target args)
    match entries.find? fun entry => entries.any fun other => clashes target entry.2 other.2 with
    | some entry => .error s!"{entry.1}: a field of a tensor map with two arguments or with bytes of another variable"
    | none => .ok read
  | _ => .error "`vars` is not an object"

/-- The workgroups of a cluster along each axis, if the entry of a kernel gives them. -/
def readCluster (json : Json) : Except String (List (String × SrcVar)) :=
  match json.getObjVal? "clusterDim" with
  | .error _ => .ok []
  | .ok extents =>
    match natMember? extents "x", natMember? extents "y", natMember? extents "z" with
    | some (x + 1), some (y + 1), some (z + 1) =>
      .ok [("clusterDim.x", .compileTime (x + 1 : ℕ)), ("clusterDim.y", .compileTime (y + 1 : ℕ)),
        ("clusterDim.z", .compileTime (z + 1 : ℕ))]
    | _, _, _ => .error "clusterDim: not three positive numbers of workgroups"

def stringField? (json : Json) (field : String) : Option String :=
  match json.getObjVal? field with
  | .ok (.str text) => some text
  | _ => none

/-- The entry of `kernel` in a binding file: the first of that name where the file lists several
kernels, and otherwise the file. As for the PTX reader, a file of one kernel needs no name. A name
given for a file that has another is an error. -/
def kernelEntry (json : Json) (kernel : Option String) : Except String Json :=
  match json.getObjVal? "kernels", kernel with
  | .ok (.arr entries), some name =>
    match entries.toList.find? fun entry => stringField? entry "kernel" == some name with
    | some entry => .ok entry
    | none => .error s!"no kernel {name}"
  | .ok (.arr _), none => .error "a file of several kernels: name one"
  | _, some name =>
    match stringField? json "kernel" with
    | some other =>
      if other = name then .ok json else .error s!"a file of kernel {other} and none of {name}"
    | none => .ok json
  | _, none => .ok json

/-- The binding of `kernel` in a binding file, for the target its code object is built for. A launch
symbol may differ from the name in the file. `Binding.ofLaunch` reads the binding of a symbol. -/
def Binding.ofJson (target : Target) (args : List Launch.Arg) (json : Json)
    (kernel : Option String := none) : Except String Binding := do
  let entry ← kernelEntry json kernel
  return .ofVars ((← readVars target args entry) ++ (← readCluster entry))

/-- The source names that `kernel`'s entry in a binding file binds. -/
def Binding.namesOfFile (json : Json) (kernel : Option String := none) :
    Except String (List String) := do
  match (← kernelEntry json kernel).getObjVal? "vars" with
  | .ok (.obj vars) => return vars.toList.map (·.1)
  | _ => .error "`vars` is not an object"

def readJson (path : System.FilePath) : IO Json := do
  IO.ofExcept (Json.parse (← IO.FS.readFile path))

def readBinding (path : System.FilePath) (target : Target) (args : List Launch.Arg)
    (kernel : Option String := none) : IO Binding := do
  IO.ofExcept (Binding.ofJson target args (← readJson path) kernel)

/-- The source names that `kernel`'s entry in the file at `path` binds. -/
def readBindingNames (path : System.FilePath) (kernel : Option String := none) :
    IO (List String) := do
  IO.ofExcept (Binding.namesOfFile (← readJson path) kernel)

/-! ### Source kernels -/

/-- The source kernel of each entry symbol of a code object. -/
abbrev NameBinding := (symbol : String) → Option SrcKernel

/-- Function templates that launch the kernel class among their template arguments. Composable
Kernel's `kentry<[architecture,] minimum block size, Kernel, Arguments…>` is the only one an
official AMD library enters a code object by. -/
def kernelWrappers : List String := ["ck_tile::kentry"]

/-- `(anonymous namespace)::`. Character lists are written out where every character of a name is
compared with them, so that the kernel can compute the names. -/
def anonymousNamespace : List Char :=
  ['(', 'a', 'n', 'o', 'n', 'y', 'm', 'o', 'u', 's', ' ', 'n', 'a', 'm', 'e', 's', 'p', 'a', 'c', 'e',
    ')', ':', ':']

/-- `chars` without the namespaces a demangler prints as `(anonymous namespace)::`. The first
`skip` characters belong to one already found. -/
def dropAnonymous (skip : Nat) : List Char → List Char
  | [] => []
  | char :: rest =>
    match skip with
    | skip + 1 => dropAnonymous skip rest
    | 0 =>
      if anonymousNamespace.isPrefixOf (char :: rest) then
        dropAnonymous (anonymousNamespace.length - 1) rest
      else char :: dropAnonymous 0 rest

/-- The bracket that closes `char`, if `char` opens one. -/
def closingBracket? : Char → Option Char
  | '<' => some '>'
  | '(' => some ')'
  | '[' => some ']'
  | '{' => some '}'
  | _ => none

/-- The closing brackets still awaited after `char`, innermost first. A closing bracket other than the
innermost one awaited is an error. -/
def awaitedAfter (awaited : List Char) (char : Char) : Option (List Char) :=
  match closingBracket? char with
  | some closing => some (closing :: awaited)
  | none =>
    if char = '>' ∨ char = ')' ∨ char = ']' ∨ char = '}' then
      match awaited with
      | closing :: outer => if char = closing then some outer else none
      | [] => none
    else some awaited

/-- The qualified name a signature declares, without template arguments, and the template argument
list it ends with. A return type ends at a space outside brackets, the name at its parameters. `name`
and `arguments` hold the characters read so far, last first. -/
def declaredName : (awaited name arguments : List Char) → List Char →
    Option (List Char × List Char)
  | [], name, arguments, [] => some (name.reverse, arguments.reverse)
  | _ :: _, _, _, [] => none
  | [], name, arguments, char :: rest =>
    if char = '(' then some (name.reverse, arguments.reverse)
    else if char = ' ' then declaredName [] [] [] rest
    else if char = '<' then declaredName ['>'] name [] rest
    else if char = ',' ∨ awaitedAfter [] char ≠ some [] then none
    else declaredName [] (char :: name) [] rest
  | closing :: outer, name, arguments, char :: rest =>
    match awaitedAfter (closing :: outer) char with
    | none => none
    | some [] => declaredName [] name arguments rest
    | some (next :: others) => declaredName (next :: others) name (char :: arguments) rest

/-- The template arguments of a list, which are separated by the commas outside brackets. `argument`
holds the characters of the current one, last first. -/
def templateArguments (awaited argument : List Char) : List Char → List (List Char)
  | [] => [argument.reverse]
  | char :: rest =>
    if awaited = [] ∧ char = ',' then argument.reverse :: templateArguments [] [] rest
    else templateArguments ((awaitedAfter awaited char).getD awaited) (char :: argument) rest

/-- Whether a template argument is an integer of type `int`, written in digits alone. -/
def isInteger (argument : List Char) : Bool :=
  let digits := argument.dropWhile (· = ' ')
  !digits.isEmpty && digits.all Char.isDigit

/-- The class among a wrapper's template arguments, the one after its integer. Only one argument, the
architecture, may come before the integer, and the class is no integer. -/
def launchedClass (arguments : List (List Char)) : Option (List Char) :=
  let fromInteger := match arguments with
    | first :: rest => if isInteger first then arguments else rest
    | [] => []
  match fromInteger with
  | size :: launched :: _ => if isInteger size && !isInteger launched then some launched else none
  | _ => none

/-- `name`, if it has a character. -/
def properName (name : List Char) : Option (List Char) :=
  if name.isEmpty then none else some name

/-- The name a signature declares, or for a wrapper the name of the class it launches. -/
def declaredKernel (signature : List Char) : Option (List Char) := do
  let (name, arguments) ← declaredName [] [] [] (dropAnonymous 0 signature)
  if kernelWrappers.contains (String.ofList name) then
    let launched ← launchedClass (templateArguments [] [] arguments)
    properName (← declaredName [] [] [] launched).1
  else properName name

/-- The source kernel's name in a demangled entry: `flash::flash_fwd_kernel` in
`void flash::flash_fwd_kernel<…>(…)`, and for a wrapper the class it launches,
`ck_tile::FmhaFwdKernel` in `std::enable_if<…>::type ck_tile::kentry<…, 2, ck_tile::FmhaFwdKernel<…>,
…>(…)`. Every instance of a template has the template's name. -/
def srcKernelName (demangled : String) : Except String String :=
  match declaredKernel demangled.toList with
  | some name => .ok (String.ofList name)
  | none => .error s!"no kernel is named by {demangled}"

/-! ### Mangled names

The names of the Itanium C++ ABI, for entries the demangler leaves as they are. -/

/-- The number `chars` begins with, and what follows it. -/
def leadingNumber (chars : List Char) : Nat × List Char :=
  ((chars.takeWhile Char.isDigit).foldl (fun value digit => 10 * value + (digit.toNat - '0'.toNat)) 0,
    chars.dropWhile Char.isDigit)

/-- The identifier `<length><characters>` that `chars` begins with, and what follows it. -/
def identifier (chars : List Char) : Option (String × List Char) :=
  let (length, rest) := leadingNumber chars
  if length = 0 ∨ rest.length < length then none
  else some (String.ofList (rest.take length), rest.drop length)

/-- What follows a number, which has at least one digit. -/
def afterNumber : List Char → Option (List Char)
  | [] => none
  | char :: rest => if char.isDigit then some (rest.dropWhile Char.isDigit) else none

/-- What follows one of `marks`. -/
def afterMark (marks : List Char) : List Char → Option (List Char)
  | [] => none
  | char :: rest => if marks.contains char then some rest else none

/-- What is read next inside an open bracket. A literal `L…E` is a type and then a value, so `L2EE1E` is the
value 1 of the type `EE`. -/
inductive Place where
  /-- arguments, a nested name or an expression -/
  | list
  /-- the type of a literal, or the rest of it behind a qualifier -/
  | type
  /-- behind a type's name, which may have template arguments: those or the value -/
  | named
  /-- the value of a literal -/
  | value
  deriving DecidableEq, Repr

/-- What follows the first part of a template argument that has no bracket, and the place behind it if the part
is in the type of a literal. Encodings that no captured kernel uses are rejected. -/
def skipToken : List Char → Option (Place × List Char)
  -- `Dp` is a pack, `St` is `std`, and more of the type follows both
  | 'D' :: 'p' :: rest | 'S' :: 't' :: rest => some (.type, rest)
  -- `DF16b`, `DF16_` and `DF32x` are floats, `DB8_` and `DU8_` integers
  | 'D' :: 'F' :: rest => ((afterNumber rest).bind (afterMark ['b', '_', 'x'])).map (.value, ·)
  | 'D' :: 'B' :: rest | 'D' :: 'U' :: rest => ((afterNumber rest).bind (afterMark ['_'])).map (.value, ·)
  -- `S…_` is a substitution, `T…_` a template parameter
  | 'S' :: rest => (afterMark ['_'] (rest.dropWhile fun char => char.isDigit || char.isUpper)).map (.named, ·)
  | 'T' :: rest => (afterMark ['_'] (rest.dropWhile Char.isDigit)).map (.named, ·)
  | char :: rest =>
    -- pointers, references, qualifiers, and `u` before the name of a vendor's type
    if ['P', 'R', 'O', 'K', 'V', 'r', 'u'].contains char then some (.type, rest)
    else if char.isLower then some (.value, rest)
    else (identifier (char :: rest)).map fun (_, rest) => (.named, rest)
  | [] => none

/-- What follows the innermost open bracket's list and those around it. `open_` has the place inside each open
bracket, for an outer one that behind the bracket inside it. -/
def skipArguments : (fuel : Nat) → (open_ : List Place) → List Char → Option (List Char)
  | _, [], chars => some chars
  | 0, _, _ => none
  | fuel + 1, .list :: outer, chars =>
    match chars with
    | 'E' :: rest => skipArguments fuel outer rest
    | 'L' :: rest => skipArguments fuel (.type :: .list :: outer) rest
    | 'N' :: rest | 'I' :: rest | 'J' :: rest =>
      skipArguments fuel (.list :: .list :: outer) rest
    | chars => (skipToken chars).bind fun (_, rest) => skipArguments fuel (.list :: outer) rest
  | fuel + 1, .type :: outer, chars =>
    match chars with
    | 'N' :: rest => skipArguments fuel (.list :: .value :: outer) rest
    | chars => (skipToken chars).bind fun (place, rest) => skipArguments fuel (place :: outer) rest
  | fuel + 1, place :: outer, chars =>
    match chars with
    | 'E' :: rest => skipArguments fuel outer rest
    | 'I' :: rest => if place = .named then skipArguments fuel (.list :: .value :: outer) rest else none
    | char :: rest =>
      if char.isDigit || char.isLower then skipArguments fuel (.value :: outer) rest else none
    | [] => none

/-- The identifiers of a nested name after its `N`, the template argument list it ends with, and what
follows its `E`. `S_` is the first name of the symbol, `first`. -/
def nestedName : (fuel : Nat) → (first : Option String) → (names : List String) →
    (arguments : List Char) → List Char → Option (List String × List Char × List Char)
  | 0, _, _, _, _ => none
  | fuel + 1, first, names, arguments, chars =>
    match chars with
    | 'E' :: rest => if names.isEmpty then none else some (names, arguments, rest)
    | 'S' :: '_' :: rest =>
      first.bind fun name => nestedName fuel first (names ++ [name]) [] rest
    | 'I' :: rest =>
      if names.isEmpty then none
      else (skipArguments rest.length [.list] rest).bind fun after =>
        nestedName fuel first names (rest.take (rest.length - after.length)) after
    | chars => (identifier chars).bind fun (name, rest) =>
      nestedName fuel first (names ++ [name]) [] rest

/-- A name after `_Z` or in place of a type, nested or not, with the template argument list a nested
one ends with, and what follows the name. -/
def mangledName (first : Option String) : List Char →
    Option (List String × List Char × List Char)
  | 'N' :: chars => nestedName (chars.length + 1) first [] [] chars
  | chars => (identifier chars).map fun (name, rest) => ([name], [], rest)

/-- A qualified name as `srcKernelName` writes it, without anonymous namespaces. -/
def joinNames (names : List String) : Option String :=
  match names.filter (· != "_GLOBAL__N_1") with
  | [] => none
  | names => some ("::".intercalate names)

/-- What follows an integer of type `int`, `Li2E`. -/
def afterInteger : List Char → Option (List Char)
  | 'L' :: 'i' :: digits => (afterNumber digits).bind (afterMark ['E'])
  | _ => none

/-- What follows the class at the start of a wrapper's template arguments, its architecture, or all of
them where there is none. -/
def afterArchitecture (first : Option String) : List Char → Option (List Char)
  | 'N' :: chars => (mangledName first ('N' :: chars)).map (·.2.2)
  | chars => some chars

/-- The names of the class a wrapper launches, which follows the integer among its template arguments.
Only the architecture may come before the integer. -/
def launchedNames (first : Option String) (arguments : List Char) : Option (List String) := do
  let (names, _, _) ← mangledName first (← afterInteger (← afterArchitecture first arguments))
  return names

/-- Whether the template argument list that may follow a function's name can be read. A list in a nested name
is read with the name. -/
def argumentsRead : List Char → Bool
  | 'I' :: rest => (skipArguments rest.length [.list] rest).isSome
  | _ => true

/-- The name after `_Z`, or for a wrapper the name of the class it launches. -/
def mangledKernel? : List Char → Option String
  | '_' :: 'Z' :: chars => do
    let (names, arguments, after) ← mangledName none chars
    guard (argumentsRead after)
    let name ← joinNames names
    if kernelWrappers.contains name then
      joinNames (← launchedNames names.head? arguments)
    else return name
  | _ => none

/-- The source kernel's name in a mangled entry, the same as in its demangled form:
`ck_tile::GroupedFlatmmKernel` in `_ZN7ck_tile6kentryILi1ENS_19GroupedFlatmmKernelI…`. -/
def mangledKernelName? (symbol : String) : Option String := mangledKernel? symbol.toList

/-- The source kernel's name in the name a tool lists an entry by, demangled where it could. -/
def entryKernelName (listed : String) : Except String String :=
  if "_Z".toList.isPrefixOf listed.toList then
    match mangledKernelName? listed with
    | some name => .ok name
    | none => .error s!"no kernel is named by {listed}"
  else srcKernelName listed

/-! ### Source files -/

/-- The checkouts official AMD kernels are compiled from, each with the directories that hold their
source. -/
def sourceRoots : List (String × List String) :=
  [("aiter", ["aiter", "csrc"]), ("composable_kernel", ["include", "library", "example"]),
   ("flash-attention", ["csrc"])]

/-- The components of a path. `component` holds the characters of the current one, last first. -/
def pathComponents (component : List Char) : List Char → List String
  | [] => [String.ofList component.reverse]
  | '/' :: rest => String.ofList component.reverse :: pathComponents [] rest
  | char :: rest => pathComponents (char :: component) rest

/-- The path below the checkout, `aiter/ops/mha.py` of `/work/aiter/aiter/ops/mha.py`. -/
def belowRoot : List String → Option (List String)
  | root :: directory :: rest =>
    match sourceRoots.lookup root with
    | some directories =>
      if directories.contains directory then some (directory :: rest)
      else belowRoot (directory :: rest)
    | none => belowRoot (directory :: rest)
  | _ => none

/-- A compiled file's path in its repository, as `@[kernel … in …]` writes it. A file outside the
checkouts has none, so it matches no mark with a file. -/
def srcFile (path : String) : Option String :=
  (belowRoot (pathComponents [] path.toList)).map ("/".intercalate ·)

/-- An entry of a file of several kernels, `{"name": …, "demangled": …}`. -/
def readKernelName (file : Option String) (entry : Json) : Except String (String × SrcKernel) := do
  let symbol ← (← entry.getObjVal? "name").getStr?
  let srcName ← entryKernelName (← (← entry.getObjVal? "demangled").getStr?)
  return (symbol, { srcName, file })

/-- The class a binding file gives one kernel of a class file, where it differs from the file's. It
is that of the first entry with both the kernel's name and a class. -/
def kernelClass? (bindingJson : Json) (symbol : String) : Option String :=
  match bindingJson.getObjVal? "kernels" with
  | .ok (.arr entries) =>
    entries.toList.findSome? fun entry =>
      if stringField? entry "kernel" == some symbol then stringField? entry "class" else none
  | _ => none

/-- A code object's kernels, in one of three forms. `file` is the source file in each.
- `{"kernel": …}` is a Triton file. `kernel` is the source function of its one entry, or the binding
  gives its `qualname`, a method of a kernel class. The entry may have any symbol. AITER's
  `_fp8_mqa_logits_kernel` is launched as `_fp8_mqa_logits_kernel_NUM_HEADS_32_…`, the kernel's
  `repr` with its compile-time arguments.
- `{"kernels": [{"name": …, "demangled": …}, …]}` lists entries by symbol.
- `{"class": …, "kernels": [symbol, …]}` has kernels of one class, or of the class the binding gives
  each. -/
def NameBinding.ofJson (json : Json) (bindingJson : Json := .null) : Except String NameBinding :=
  let file := (stringField? json "file").bind srcFile
  match json.getObjVal? "kernels", stringField? json "class", stringField? json "kernel" with
  | .ok (.arr entries), some className, _ => do
    let symbols ← entries.toList.mapM (·.getStr?)
    return fun symbol =>
      if symbols.contains symbol then
        some { srcName := (kernelClass? bindingJson symbol).getD className, file }
      else none
  | .ok (.arr entries), none, _ => do
    let kernels ← entries.toList.mapM (readKernelName file)
    return fun symbol => kernels.lookup symbol
  | _, none, some name => .ok fun _ =>
    some { srcName := (stringField? bindingJson "qualname").getD name, file }
  | _, _, _ => .error "no kernel is named"

/-- The name a binding file has for the kernel launched as `symbol`. In a Triton file it is the source
function, since the symbol may end in the kernel's compile-time arguments. A file that lists symbols
has the symbol. -/
def bindingName (json : Json) (symbol : String) : String :=
  match json.getObjVal? "kernels", stringField? json "kernel" with
  | .ok (.arr _), _ => symbol
  | _, some name => name
  | _, none => symbol

/-- The source kernel launched as `symbol` and its binding, from the name file `json` and the binding
file. The source kernel of a method is its `qualname`, and the binding is still found by the name of
the function, which both files give. -/
def Binding.ofLaunch (target : Target) (args : List Launch.Arg) (json bindingJson : Json)
    (symbol : String) : Except String (SrcKernel × Binding) := do
  match (← NameBinding.ofJson json bindingJson) symbol with
  | some kernel =>
    return (kernel, ← Binding.ofJson target args bindingJson (bindingName json symbol))
  | none => .error s!"no kernel is launched as {symbol}"

/-- The name binding in the file at `path`, with the binding at `bindingPath`. -/
def readNameBinding (path bindingPath : System.FilePath) : IO NameBinding := do
  IO.ofExcept (NameBinding.ofJson (← readJson path) (← readJson bindingPath))

/-- The source kernel launched as `symbol` and its binding, from the name file at `path` and the
binding file at `bindingPath`. -/
def readLaunchBinding (path bindingPath : System.FilePath) (target : Target)
    (args : List Launch.Arg) (symbol : String) : IO (SrcKernel × Binding) := do
  IO.ofExcept (Binding.ofLaunch target args (← readJson path) (← readJson bindingPath) symbol)

end AMDGPU.Lowering
