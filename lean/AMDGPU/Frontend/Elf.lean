import AMDGPU.Frontend.CodeObject
import AMDGPU.Target

/-!
The ELF container of a code object (LLVM AMDGPU usage, "ELF Code Object"): header, target, sections,
segments and symbols. Everything a launch uses is checked, and every problem is reported with the
byte at which it is. Only code object V5 is read, the version of all captured kernels.
-/

namespace AMDGPU.Frontend

/-- The target of a code object: the processor and the modes it is compiled for. `none` means that
the code runs in either mode. -/
structure TargetId where
  target : Target
  xnack : Option Bool
  sramecc : Option Bool
  deriving DecidableEq, Repr

/-- The target as `amdhsa.target` writes it. -/
def TargetId.name (id : TargetId) : String :=
  let feature (name : String) : Option Bool → String
    | none => ""
    | some true => ":" ++ name ++ "+"
    | some false => ":" ++ name ++ "-"
  "amdgcn-amd-amdhsa--" ++ (match id.target with | .gfx950 => "gfx950" | .gfx942 => "gfx942") ++
    feature "sramecc" id.sramecc ++ feature "xnack" id.xnack

/-- `EF_AMDGPU_FEATURE_*_V4`: 1 any, 2 off, 3 on. Both targets support both features, so 0 is wrong. -/
def featureMode (name : String) : Nat → Result (Option Bool)
  | 1 => .ok none
  | 2 => .ok (some false)
  | 3 => .ok (some true)
  | mode => .error s!"byte 48: {name} mode {mode} in e_flags"

/-- The target in `e_flags`, at byte 48 of the file. -/
def targetOf (flags : Nat) : Result TargetId := do
  let target ← match flags % 256 with
    | 0x4f => .ok Target.gfx950
    | 0x4c => .ok Target.gfx942
    | machine => .error s!"byte 48: unknown processor {machine} in e_flags"
  require (flags < 2 ^ 12) s!"byte 48: unknown bits in e_flags {flags}"
  return { target, xnack := ← featureMode "xnack" (flags / 2 ^ 8 % 4)
           sramecc := ← featureMode "sramecc" (flags / 2 ^ 10 % 4) }

structure Section where
  name : String
  kind : Nat
  flags : Nat
  address : Nat
  offset : Nat
  size : Nat
  link : Nat
  deriving DecidableEq, Repr

namespace File

/-- Check that `count` bytes at `offset` hold `expected`. -/
def expect (file : File) (offset count expected : Nat) (what : String) : Result Unit := do
  let value ← file.read offset count
  require (value == expected) s!"byte {offset}: {what} is {value}, expected {expected}"

/-- The bytes from `offset` up to a zero byte before `stop`. -/
def terminated (file : File) (stop : Nat) : (fuel offset : Nat) → Result (List Nat)
  | 0, offset => .error s!"byte {offset}: name without an end"
  | fuel + 1, offset => do
    require (offset < stop) s!"byte {offset}: name without an end"
    match file.field offset 1 with
    | 0 => return []
    | byte =>
      require (byte < 128) s!"byte {offset}: not an ASCII name"
      return byte :: (← file.terminated stop fuel (offset + 1))

/-- The name at `index` of a string table. -/
def nameAt (file : File) (table size index : Nat) : Result String := do
  require (table + size ≤ file.size) s!"byte {table}: string table past the end of the file"
  return String.ofList ((← file.terminated (table + size) size (table + index)).map Char.ofNat)

/-- The header fields that do not depend on the kernel. The result is the target. -/
def target (file : File) : Result TargetId := do
  file.expect 0 4 0x464c457f "ELF magic"
  file.expect 4 1 2 "ELF class"
  file.expect 5 1 1 "byte order"
  file.expect 6 1 1 "ELF version"
  file.expect 7 1 64 "OS ABI"
  file.expect 8 1 3 "code object ABI version"
  file.expect 16 2 3 "e_type"
  file.expect 18 2 224 "e_machine"
  file.expect 20 4 1 "e_version"
  file.expect 24 8 0 "e_entry"
  file.expect 52 2 64 "e_ehsize"
  file.expect 54 2 56 "e_phentsize"
  file.expect 58 2 64 "e_shentsize"
  targetOf (← file.read 48 4)

def sectionHeader (file : File) (names : Nat × Nat) (offset : Nat) : Result Section := do
  let header ← file.read offset 64
  let field (at_ count : Nat) : Nat := header >>> (8 * at_) % 2 ^ (8 * count)
  let name ← file.nameAt names.1 names.2 (field 0 4)
  let result : Section :=
    { name, kind := field 4 4, flags := field 8 8, address := field 16 8, offset := field 24 8
      size := field 32 8, link := field 40 4 }
  -- `SHT_NOBITS` occupies no bytes of the file.
  require (result.kind == 8 || result.offset + result.size ≤ file.size)
    s!"byte {offset}: section {name} ends past the end of the file"
  return result

def sections (file : File) : Result (List Section) := do
  let table ← file.read 40 8
  let count ← file.read 60 2
  let namesHeader := table + 64 * (← file.read 62 2)
  let names := (← file.read (namesHeader + 24) 8, ← file.read (namesHeader + 32) 8)
  (List.range count).mapM fun index => file.sectionHeader names (table + 64 * index)

/-- The one section of this name. -/
def section_ (sections : List Section) (name : String) : Result Section :=
  match sections.filter (·.name == name) with
  | [found] => .ok found
  | [] => .error s!"byte 40: no section {name}"
  | _ => .error s!"byte 40: several sections {name}"

/-- `count` bytes at a virtual address, read through the program headers as the loader does. The
result is their offset in the file. -/
def loaded (file : File) (address count : Nat) (executable : Bool) : Result Nat := do
  let table ← file.read 32 8
  let headers ← (List.range (← file.read 56 2)).mapM fun index => do
    let header ← file.read (table + 56 * index) 56
    let field (at_ width : Nat) : Nat := header >>> (8 * at_) % 2 ^ (8 * width)
    return (field 0 4, field 4 4, field 8 8, field 16 8, field 32 8, field 40 8)
  -- `PT_LOAD` segments whose memory overlaps the range
  let overlapping := headers.filter fun (kind, _, _, base, _, memory) =>
    kind == 1 && decide (base < address + count ∧ address < base + memory)
  match overlapping with
  | [(_, flags, offset, base, size, _)] =>
    require (base ≤ address && address + count ≤ base + size)
      s!"byte {table}: no segment holds all of address {address}"
    require (flags % 2 == executable.toNat && flags / 2 % 2 == 0)
      s!"byte {table}: segment of address {address} has flags {flags}"
    let start := offset + (address - base)
    require (start + count ≤ file.size) s!"byte {start}: segment past the end of the file"
    return start
  | [] => .error s!"byte {table}: no segment holds address {address}"
  | _ => .error s!"byte {table}: several segments hold address {address}"

/-- Relocations would change the loaded bytes, so neither relocation sections (`SHT_RELA`, `SHT_REL`,
`SHT_RELR`) nor dynamic entries that announce relocations are accepted. -/
def requireNoRelocations (file : File) (sections : List Section) : Result Unit := do
  sections.forM fun s =>
    require (!([4, 9, 19].contains s.kind)) s!"byte {s.offset}: relocation section {s.name}"
  (sections.filter (·.kind == 6)).forM fun s =>
    (List.range (s.size / 16)).forM fun index => do
      let tag ← file.read (s.offset + 16 * index) 8
      require (!([7, 17, 22, 23, 36].contains tag))
        s!"byte {s.offset + 16 * index}: dynamic relocation entry {tag}"

end File

structure Symbol where
  name : String
  /-- `STT_*`: 1 object, 2 function -/
  kind : Nat
  /-- `STB_*`: 1 global -/
  binding : Nat
  sectionIndex : Nat
  address : Nat
  size : Nat
  deriving DecidableEq, Repr

namespace File

def symbolsOf (file : File) (sections : List Section) (table : Section) : Result (List Symbol) := do
  let some strings := sections[table.link]?
    | .error s!"byte {table.offset}: symbol table without a string table"
  (List.range (table.size / 24)).mapM fun index => do
    let entry ← file.read (table.offset + 24 * index) 24
    let field (at_ count : Nat) : Nat := entry >>> (8 * at_) % 2 ^ (8 * count)
    return { name := ← file.nameAt strings.offset strings.size (field 0 4), kind := field 4 1 % 16
             binding := field 4 1 / 16, sectionIndex := field 6 2, address := field 8 8
             size := field 16 8 }

/-- The symbols the loader resolves: the dynamic symbol table. -/
def symbols (file : File) (sections : List Section) : Result (List Symbol) := do
  file.symbolsOf sections (← section_ sections ".dynsym")

/-- The definition of `name`: the only symbol of this name, global, of the given kind, inside its
section. The result is the symbol and its section. -/
def symbol (sections : List Section) (symbols : List Symbol) (name : String) (kind : Nat) :
    Result (Symbol × Section) :=
  match symbols.filter (·.name == name) with
  | [found] => do
    let some owner := sections[found.sectionIndex]? | .error s!"symbol {name}: undefined"
    require (found.kind == kind && found.binding == 1) s!"symbol {name}: kind or binding"
    require (0 < found.size && owner.address ≤ found.address &&
      found.address + found.size ≤ owner.address + owner.size) s!"symbol {name}: outside its section"
    return (found, owner)
  | [] => .error s!"no symbol {name}"
  | _ => .error s!"several symbols {name}"

end File

end AMDGPU.Frontend
