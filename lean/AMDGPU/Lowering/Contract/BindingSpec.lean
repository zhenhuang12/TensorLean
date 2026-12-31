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
   ("fp16", .fp16), ("fp32", .fp32), ("e4m3fn", .e4m3fn), ("e4m3fnuz", .e4m3fnuz),
   ("e5m2fnuz", e5m2fnuz)]

/-- The 8-bit formats each target converts and multiplies, by the names both share. The FNUZ formats
of gfx942 have bias 8 and 16, the OCP formats of gfx950 7 and 15. -/
def sharedNames : Target → List (String × FloatFormat)
  | .gfx942 => [("e4m3", ⟨4, 3, 8, .fnuz⟩), ("e5m2", ⟨5, 2, 16, .fnuz⟩)]
  | .gfx950 => [("e4m3", ⟨4, 3, 7, .fn⟩), ("e5m2", ⟨5, 2, 15, .ieee⟩)]

inductive WrittenAs (target : Target) : ℕ → Json → SrcType → Prop
  | bool (depth) : WrittenAs target depth (.str "bool") .bool
  | float (depth) {name format} (named : (name, format) ∈ formatNames ++ sharedNames target) :
      WrittenAs target depth (.mkObj [("float", .str name)]) (.float format)
  | int (depth) (width : Width) (signed : Bool) :
      WrittenAs target depth
        (.mkObj [("int", .mkObj [("width", .num width.bits), ("signed", .bool signed)])])
        (.int width signed)
  | pointer {depth json type} (pointee : WrittenAs target depth json type) :
      WrittenAs target (depth + 1) (.mkObj [("pointer", json)]) (.pointer type)

def ReadTypeExpected : Prop :=
  ∀ target depth json type, WrittenAs target depth json type → readType target depth json = .ok type

/-- An unknown format, and a format of another target's name for it, is not taken for one of these. -/
def ReadFormatRejects : Prop :=
  ∀ target name, name ∉ (formatNames ++ sharedNames target).map Prod.fst →
    (readFormat target (.str name)).toOption = none

/-- Each kind of variable is read as written. -/
def ReadVarExpected : Prop :=
  ∀ target : Target,
  (∀ (offset : ℕ) json type, WrittenAs target 8 json type →
    readVar target (.mkObj [("kernarg", .num offset), ("srcType", json)]) = .ok (.kernarg offset type)) ∧
  (∀ value : ℤ, readVar target (.mkObj [("compileTime", .num value)]) = .ok (.compileTime value)) ∧
  (∀ (mantissa : ℤ) (exponent : ℕ),
    readVar target (.mkObj [("compileTimeReal", .num ⟨mantissa, exponent⟩)]) =
    .ok (.compileTimeReal (mantissa / 10 ^ exponent))) ∧
  ∀ name, readVar target (.mkObj [("compileTimeString", .str name)]) = .ok (.compileTimeString name)

/-- PTX parameters and tensor maps, unknown types and missing types are errors. -/
def ReadVarRejects : Prop :=
  ∀ target : Target,
  let rejected (json : Json) : Prop := (readVar target json).toOption = none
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

/-- The error for a tensor map names its variable. -/
def TensorMapNamed : Prop :=
  ∀ (target : Target) (args : List Launch.Arg) (name : String) (map : Json),
    readEntry target args (name, .mkObj [("tensorMap", map)]) = .error (name ++ ": tensor maps have no AMDGPU counterpart")

/-- A file of several kernels gives the named one, and an ambiguous name is rejected. -/
def KernelEntryExpected : Prop :=
  ∀ target : Target,
  let one (name : String) (value : ℤ) : Json :=
    .mkObj [("kernel", .str name), ("vars", .mkObj [("n", .mkObj [("compileTime", .num value)])])]
  let file := Json.mkObj [("kernels", .arr #[one "a" 1, one "b" 2, one "c" 3, one "c" 4])]
  lookupIn target [] file "a" "n" = some (some (.compileTime 1)) ∧
  lookupIn target [] file "b" "n" = some (some (.compileTime 2)) ∧
  lookupIn target [] file "c" "n" = none ∧ lookupIn target [] file "d" "n" = none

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

/-- The names of a file are those its entry writes, in alphabetical order. The binding has each. -/
def NamesOfFileExpected : Prop :=
  Binding.namesOfFile (capturedFile capturedVars) "_bwd_preprocess" =
    .ok ["DO", "Delta", "Out", "max_seqlen_q", "stride_delta_b", "stride_delta_h", "stride_dob",
      "stride_doh", "stride_dom", "stride_ob", "stride_oh", "stride_om"] ∧
  (Binding.namesOfFile (capturedFile capturedVars) "attn_fwd").toOption = none ∧
  (Binding.namesOfFile (.mkObj [("kernel", .str "f")]) "f").toOption = none ∧
  ∀ target args json kernel binding, Binding.ofJson target args json kernel = .ok binding →
    ∃ names, Binding.namesOfFile json kernel = .ok names ∧ ∀ name ∈ names, (binding name).isSome

/-- The readers parse the whole file they are given and add nothing to what it says. -/
def FileReadersExpected : Prop :=
  ∀ (path bindingPath : System.FilePath) (target : Target) (args : List Launch.Arg) (kernel : String),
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
      IO.ofExcept (NameBinding.ofJson json bindingJson))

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
  (srcKernelName "").toOption = none ∧ (srcKernelName "void ck_tile::kentry<1>(int)").toOption = none ∧
  (srcKernelName "void ck_tile::kentry<ns::A, ns::B>(int)").toOption = none ∧
  mangledKernelName? "_bwd_preprocess" = none ∧ mangledKernelName? "_ZN9short" = none ∧
  mangledKernelName? "_ZNS_3barEv" = none ∧ mangledKernelName? "_ZN2nsS_3barEv" = none ∧ mangledKernelName? "_ZN2ns3fooIZ4mainE" = none ∧
  mangledKernelName? "_ZN7ck_tile6kentryIfEEvv" = none ∧
  (entryKernelName "_ZN2nsplEv").toOption = none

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

/-- Each symbol names its own source kernel, and other symbols none. -/
def NameBindingExpected : Prop :=
  let named (file binding : Json) (symbol : String) : Option (Option (String × Option String)) :=
    (NameBinding.ofJson file binding).toOption.map fun names =>
      (names symbol).map fun kernel => (kernel.srcName, kernel.file)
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
  named triton .null "attn_fwd" = some none ∧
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

end AMDGPU.Lowering.Contract
