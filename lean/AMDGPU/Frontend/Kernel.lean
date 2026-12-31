import AMDGPU.Frontend.DecodeMode
import AMDGPU.Frontend.Descriptor
import AMDGPU.Frontend.Metadata
import AMDGPU.Frontend.Targets

/-!
A kernel of a captured code object: from the bytes of the file to the words, the descriptor, the
arguments and the entry points that a launch uses. The three descriptions of a kernel, its symbols,
its descriptor and its metadata, must agree. A certificate states its theorem about
`file.kernel "name"`, so nothing it says about the program is copied by hand.
-/

namespace AMDGPU.Frontend

structure Kernel where
  name : String
  id : TargetId
  descriptor : Descriptor
  /-- the descriptor as sixteen words -/
  descriptorWords : List Nat
  metadata : Metadata
  /-- virtual address of the kernel's symbol, and the offset in the file of its first byte -/
  address : Nat
  offset : Nat
  /-- the code from the symbol on, up to the next function or the end of the section -/
  words : List Nat
  deriving DecidableEq

namespace Kernel

def target (k : Kernel) : Target := k.id.target

def params (k : Kernel) : List Param := k.metadata.params

/-- The instruction table in the mode of the descriptor: one entry for each word, empty inside an instruction. -/
def code (k : Kernel) : Result Table := Decode.codeInMode k.target k.descriptor.mode k.words

/-- First instruction, in words from the symbol, for firmware that does not preload arguments. -/
def plainEntry (_ : Kernel) : Nat := 0

/-- First instruction for firmware that preloads arguments. It skips the 256 bytes that load them. -/
def preloadedEntry (k : Kernel) : Nat := if k.descriptor.preloadWords = 0 then 0 else 64

/-- The distinct entry points. -/
def entryPoints (k : Kernel) : List Nat := [k.plainEntry, k.preloadedEntry].eraseDups

/-- The table, provided that its registers are allocated, that each entry point is the start of an
instruction, and that execution stays inside the code. -/
def checkedCode (k : Kernel) : Result Table := do
  let entries ← k.code
  checkRegisters k.descriptor.registers k.descriptor.privateBytes entries.length entries
  let code := withoutPadding entries
  k.entryPoints.forM fun pc =>
    require (isInstruction code pc) s!"word {pc}: entry point inside an instruction"
  checkTargets code code
  return entries

/-- The argument at a position of the signature. -/
def argument (k : Kernel) (index : Nat) : Result Param :=
  match k.params[index]? with
  | some param => .ok param
  | none => .error s!"{k.name}: no argument {index}, the kernel has {k.params.length}"

/-- The argument of this name. Triton writes no names, so its arguments are found by position. -/
def argumentNamed (k : Kernel) (name : String) : Result Param :=
  match k.params.filter (·.name == some name) with
  | [param] => .ok param
  | [] => .error (if k.params.all (·.name.isNone) then
      s!"{k.name}: no argument {name}, the metadata names no arguments"
    else s!"{k.name}: no argument {name}")
  | _ => .error s!"{k.name}: several arguments {name}"

end Kernel

namespace File

/-- The first function after `address` in the section, or the end of the section. -/
def codeEnd (symbols : List Symbol) (sectionIndex address stop : Nat) : Nat :=
  symbols.foldl (fun stop s =>
    if s.kind = 2 ∧ s.sectionIndex = sectionIndex ∧ address < s.address then min stop s.address
    else stop) stop

def requireEqual (what : String) (offset : Nat) (descriptor metadata : Nat) : Result Unit :=
  require (descriptor == metadata)
    s!"byte {offset}: {what} is {descriptor} in the descriptor and {metadata} in the metadata"

/-- The metadata describe exactly the kernels that the symbols define. -/
def checkDescribed (symbols : List Symbol) (metadata : List Metadata) (at_ : Nat) : Result Unit := do
  metadata.forM fun m => require (symbols.any (·.name == m.symbol))
    s!"byte {at_}: metadata of {m.name}, which is no kernel of the file"
  symbols.forM fun s => if isDescriptorName s.name then
      let count := (metadata.filter (·.symbol == s.name)).length
      require (count == 1) s!"byte {at_}: {count} metadata entries for {s.name}"
    else .ok ()

/-- The kernel whose link name is `name`, from what the file says of all its kernels. The metadata are used after
the descriptor, so a wrong one is reported before them. -/
def kernelIn (file : File) (id : TargetId) (container : Container) (all : Result (List Metadata))
    (name : String) : Result Kernel := do
  let { sections, segments, symbols } := container
  let (function, text) ← symbol sections symbols name 2
  let (object, _) ← symbol sections symbols (name ++ ".kd") 1
  -- code
  require (function.address % 256 == 0) s!"byte {function.entry}: {name} is not aligned to 256 bytes"
  let size := codeEnd symbols function.sectionIndex function.address (text.address + text.size) -
    function.address
  require (size % 4 == 0) s!"byte {function.entry}: {name} has code of {size} bytes"
  let offset ← place segments function.address size 5
  -- descriptor
  require (object.address % 64 == 0) s!"byte {object.entry}: {name}.kd is not aligned to 64 bytes"
  let start ← place segments object.address 64 4
  let descriptorFile ← file.slice start 64
  let descriptor ← Descriptor.decode start descriptorFile.bits
  require (object.address + descriptor.entryOffset == function.address)
    s!"byte {start + 16}: the descriptor does not enter at symbol {name}"
  require (descriptor.preloadWords == 0 || 256 < size)
    s!"byte {start + 58}: no code after the 256 bytes that preloading skips"
  -- metadata
  let all ← all
  checkDescribed symbols all (← section_ sections ".note").offset
  let metadata ← match all.filter (·.symbol == name ++ ".kd") with
    | [found] => .ok found
    | found => .error s!"{found.length} metadata entries for {name}.kd"
  requireEqual "group segment size" start descriptor.groupBytes metadata.groupBytes
  requireEqual "private segment size" (start + 4) descriptor.privateBytes metadata.privateBytes
  -- LLVM leaves the size unspecified with 0. AITER's assembly kernels do so.
  require (descriptor.kernargBytes == 0 || descriptor.kernargBytes == metadata.kernargBytes)
    s!"byte {start + 8}: kernarg segment size is {descriptor.kernargBytes} in the descriptor and {
      metadata.kernargBytes} in the metadata"
  requireEqual "wavefront size" (start + 57) id.target.lanes metadata.waveSize
  require (descriptor.dynamicStack == metadata.dynamicStack)
    s!"byte {start + 57}: descriptor and metadata disagree about a dynamic stack"
  require (metadata.sgprs ≤ descriptor.registers.sgprs &&
      metadata.vgprs ≤ descriptor.registers.vgprs)
    s!"byte {start + 48}: fewer registers allocated than the metadata requires"
  return { name, id, descriptor, descriptorWords := descriptorFile.words, metadata
           address := function.address, offset, words := (← file.slice offset size).words }

/-- The kernel whose link name is `name`. -/
def kernel (file : File) (name : String) : Result Kernel := do
  let id ← file.target
  let container ← file.container
  file.kernelIn id container (file.metadata container.sections id) name

/-- The link names of all kernels, in the order of the symbol table. -/
def kernelNames (file : File) : Result (List String) := do
  return ((← file.container).symbols.filter (·.kind == 2)).map (·.name)

/-- The kernel of a file that holds one. -/
def onlyKernel (file : File) : Result Kernel := do
  match ← file.kernelNames with
  | [name] => file.kernel name
  | names => .error s!"expected one kernel, found {names.length}"

/-- The kernels of a file, in the order of the symbol table. -/
def kernels (file : File) : Result (List Kernel) := do
  (← file.kernelNames).mapM file.kernel

end File

/-- The value of a check that a theorem has shown to succeed. -/
def Result.get {α : Type} : (result : Result α) → result.isOk = true → α
  | .ok value, _ => value

end AMDGPU.Frontend
