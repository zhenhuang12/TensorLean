import AMDGPU.Frontend.CodeObject
import AMDGPU.Target

/-!
The ELF container of a code object (LLVM AMDGPU usage, "ELF Code Object"): header, target, sections,
segments, dynamic table and symbols. A code object describes itself several times: by section and by
segment, in `.dynsym` and in `.symtab`, in the dynamic table and in the section headers. The
descriptions must agree. Every problem is reported with the byte at which it is.

What is read are the forms that occur in the official code objects of the captures, versions 5 and 6.
None of them has a relocation or an initialized variable, so there is no section for either.
-/

namespace AMDGPU.Frontend

/-- The target of a code object: the processor and the modes it is compiled for. `none` means that
the code runs in either mode. -/
structure TargetId where
  target : Target
  xnack : Option Bool
  sramecc : Option Bool
  deriving DecidableEq, Repr

/-- The processor and the target features, which end the target name. -/
def TargetId.processor (id : TargetId) : String :=
  let feature (name : String) : Option Bool → String
    | none => ""
    | some true => ":" ++ name ++ "+"
    | some false => ":" ++ name ++ "-"
  (match id.target with | .gfx950 => "gfx950" | .gfx942 => "gfx942") ++
    feature "sramecc" id.sramecc ++ feature "xnack" id.xnack

/-- The target as `amdhsa.target` writes it. -/
def TargetId.name (id : TargetId) : String :=
  "amdgcn-amd-amdhsa--" ++ id.processor

/-- The target as newer LLVM versions write it, with the subarchitecture in the triple. -/
def TargetId.subarchName (id : TargetId) : String :=
  (match id.target with | .gfx950 => "amdgpu9.50" | .gfx942 => "amdgpu9.42") ++
    "-amd-amdhsa-unknown-" ++ id.processor

/-- `EF_AMDGPU_FEATURE_*_V4`: 1 any, 2 off, 3 on. Both targets support both features, so 0 is wrong. -/
def featureMode (name : String) : Nat → Result (Option Bool)
  | 1 => .ok none
  | 2 => .ok (some false)
  | 3 => .ok (some true)
  | mode => .error s!"byte 48: {name} mode {mode} in e_flags"

/-- The target in `e_flags`, at byte 48 of the file. The bits from 12 on include the version of a
generic target, which code object V6 has and neither target is. -/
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
  /-- `SHT_*` -/
  kind : Nat
  /-- `SHF_*`: 1 writable, 2 allocated, 4 executable -/
  flags : Nat
  address : Nat
  offset : Nat
  size : Nat
  link : Nat
  info : Nat
  /-- size of an entry -/
  entry : Nat
  /-- byte of the section's header -/
  header : Nat
  deriving DecidableEq, Repr

/-- A program header. -/
structure Segment where
  /-- `PT_*`: 1 loaded, 2 dynamic table, 4 notes -/
  kind : Nat
  /-- `PF_*`: 1 executable, 2 writable, 4 readable -/
  flags : Nat
  offset : Nat
  address : Nat
  /-- bytes in the file. The rest of the segment's memory is zero. -/
  size : Nat
  memory : Nat
  /-- byte of the program header -/
  header : Nat
  deriving DecidableEq, Repr

structure Symbol where
  name : String
  /-- `STT_*`: 1 object, 2 function -/
  kind : Nat
  /-- `STB_*`: 0 local, 1 global -/
  binding : Nat
  /-- `st_other`: 0 default, 3 protected -/
  visibility : Nat
  sectionIndex : Nat
  address : Nat
  /-- 0 for the functions of AITER's assembly, which leaves it out -/
  size : Nat
  /-- byte of the symbol's entry -/
  entry : Nat
  deriving DecidableEq, Repr

/-- The second of two elements with the same name is reported. -/
def requireDistinct {α : Type} (what : String) (name : α → String) (place : α → Nat) :
    List α → Result Unit
  | [] => .ok ()
  | first :: rest => match rest.find? (name · == name first) with
    | some again => .error s!"byte {place again}: repeated {what} {name again}"
    | none => requireDistinct what name place rest

/-- Each section that a code object may have, with its type and the flags it may have. `.data`,
relocations and thread-local data are not among them. -/
def sectionForms : List (String × Nat × List Nat) :=
  [("", 0, [0]), (".note", 7, [2]), (".dynsym", 11, [2]), (".gnu.hash", 0x6ffffff6, [2]),
    (".hash", 5, [2]), (".dynstr", 3, [2]), (".rodata", 1, [2, 0x32]), (".eh_frame", 1, [2]),
    (".text", 1, [6]), (".dynamic", 6, [3]), (".relro_padding", 8, [3]), (".bss", 8, [3]),
    (".AMDGPU.csdata", 1, [0]), (".AMDGPU.gpr_maximums", 1, [0]), (".comment", 1, [0x30]),
    (".symtab", 2, [0]), (".shstrtab", 3, [0]), (".strtab", 3, [0])]

/-- Type and flags of the DWARF sections, which are not loaded. -/
def sectionForm? (name : String) : Option (Nat × List Nat) :=
  if ".debug_".toList.isPrefixOf name.toList then some (1, [0, 0x30]) else sectionForms.lookup name

namespace Section

def isLoaded (s : Section) : Bool := s.flags / 2 % 2 == 1

/-- `SHT_NOBITS` occupies no bytes of the file, its memory is zero. -/
def isZero (s : Section) : Bool := s.kind == 8

/-- The flags of the segment that a loaded section must be in. -/
def segmentFlags (s : Section) : Nat := 4 + s.flags / 4 % 2 + 2 * (s.flags % 2)

def check (s : Section) : Result Unit :=
  match sectionForm? s.name with
  | none => .error s!"byte {s.header}: section {s.name} is not supported"
  | some (kind, flags) => do
    require (s.kind == kind && flags.contains s.flags)
      s!"byte {s.header}: section {s.name} of type {s.kind} with flags {s.flags}"
    require (s.isLoaded || s.address == 0)
      s!"byte {s.header}: section {s.name} has an address and is not loaded"

end Section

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
  let version ← file.read 8 1
  require (version == 3 || version == 4)
    s!"byte 8: code object ABI version is {version}, expected 3 or 4"
  file.expect 16 2 3 "e_type"
  file.expect 18 2 224 "e_machine"
  file.expect 20 4 1 "e_version"
  file.expect 24 8 0 "e_entry"
  file.expect 52 2 64 "e_ehsize"
  file.expect 54 2 56 "e_phentsize"
  file.expect 58 2 64 "e_shentsize"
  targetOf (← file.read 48 4)

/-! ### Sections and segments -/

def sectionHeader (file : File) (names : Nat × Nat) (offset : Nat) : Result Section := do
  let header ← file.read offset 64
  let field (at_ count : Nat) : Nat := header >>> (8 * at_) % 2 ^ (8 * count)
  let name ← file.nameAt names.1 names.2 (field 0 4)
  let result : Section :=
    { name, kind := field 4 4, flags := field 8 8, address := field 16 8, offset := field 24 8
      size := field 32 8, link := field 40 4, info := field 44 4, entry := field 56 8
      header := offset }
  require (result.isZero || result.offset + result.size ≤ file.size)
    s!"byte {offset}: section {name} ends past the end of the file"
  result.check
  return result

/-- All sections, each of a known form and with a name of its own. -/
def sections (file : File) : Result (List Section) := do
  let table ← file.read 40 8
  let count ← file.read 60 2
  let namesHeader := table + 64 * (← file.read 62 2)
  let names := (← file.read (namesHeader + 24) 8, ← file.read (namesHeader + 32) 8)
  let found ← (List.range count).mapM fun index => file.sectionHeader names (table + 64 * index)
  requireDistinct "section" (·.name) (·.header) found
  return found

/-- The one section of this name. -/
def section_ (sections : List Section) (name : String) : Result Section :=
  match sections.filter (·.name == name) with
  | [found] => .ok found
  | [] => .error s!"byte 40: no section {name}"
  | _ => .error s!"byte 40: several sections {name}"

/-- `PT_LOAD`, `PT_DYNAMIC`, `PT_NOTE`, `PT_PHDR`, `PT_GNU_STACK` and `PT_GNU_RELRO`, with the flags each may
have. No memory is writable and executable. -/
def segmentForms : List (Nat × List Nat) :=
  [(1, [4, 5, 6]), (2, [6]), (4, [4]), (6, [4]), (0x6474e551, [6]), (0x6474e552, [4])]

def segment (file : File) (offset : Nat) : Result Segment := do
  let header ← file.read offset 56
  let field (at_ count : Nat) : Nat := header >>> (8 * at_) % 2 ^ (8 * count)
  let result : Segment :=
    { kind := field 0 4, flags := field 4 4, offset := field 8 8, address := field 16 8
      size := field 32 8, memory := field 40 8, header := offset }
  require ((segmentForms.lookup result.kind).any (·.contains result.flags))
    s!"byte {offset}: segment of type {result.kind} with flags {result.flags}"
  require (result.offset + result.size ≤ file.size && result.size ≤ result.memory)
    s!"byte {offset}: segment past the end of the file or larger than its memory"
  return result

/-- The loaded segments come in the order of their addresses, without overlap. -/
def requireOrdered : (stop : Nat) → List Segment → Result Unit
  | _, [] => .ok ()
  | stop, s :: rest => do
    require (stop ≤ s.address) s!"byte {s.header}: loaded segments overlap or are out of order"
    requireOrdered (s.address + s.memory) rest

def isLoad (s : Segment) : Bool := s.kind == 1

def segments (file : File) : Result (List Segment) := do
  let table ← file.read 32 8
  let found ← (List.range (← file.read 56 2)).mapM fun index => file.segment (table + 56 * index)
  requireOrdered 0 (found.filter isLoad)
  return found

/-- Where the loader finds `count` bytes at a virtual address: the offset in the file, if one loaded
segment with these flags has all of them there. -/
def place (segments : List Segment) (address count flags : Nat) : Result Nat :=
  match segments.filter fun s => isLoad s &&
      decide (s.address ≤ address ∧ address + count ≤ s.address + s.size) with
  | [s] => do
    require (s.flags == flags) s!"byte {s.header}: segment of address {address} has flags {s.flags}"
    return s.offset + (address - s.address)
  | [] => .error s!"no segment holds address {address}"
  | _ => .error s!"several segments hold address {address}"

/-- The memory of `count` zero bytes that a loaded segment has behind its bytes in the file. -/
def isZeroed (segments : List Segment) (address count flags : Nat) : Bool :=
  segments.any fun s => isLoad s && s.flags == flags &&
    decide (s.address + s.size ≤ address ∧ address + count ≤ s.address + s.memory)

/-- A loaded section is where its segment puts it. -/
def checkPlace (segments : List Segment) (s : Section) : Result Unit :=
  if !s.isLoaded then .ok ()
  else if s.isZero then
    require (isZeroed segments s.address s.size s.segmentFlags)
      s!"byte {s.header}: no segment has the zero bytes of {s.name}"
  else match place segments s.address s.size s.segmentFlags with
    | .error message => .error s!"byte {s.header}: section {s.name}: {message}"
    | .ok offset => require (offset == s.offset)
      s!"byte {s.header}: section and segment of {s.name} differ"

/-- The loaded sections come in the order of their addresses, without overlap. -/
def requireApart : (stop : Nat) → List Section → Result Unit
  | _, [] => .ok ()
  | stop, s :: rest => do
    require (stop ≤ s.address) s!"byte {s.header}: section {s.name} overlaps or is out of order"
    requireApart (s.address + s.size) rest

/-- The only segment of type `kind` is the section `s`. -/
def checkSegment (segments : List Segment) (kind : Nat) (s : Section) : Result Unit :=
  match segments.filter (·.kind == kind) with
  | [found] => require (found.offset == s.offset && found.address == s.address &&
      found.size == s.size && found.memory == s.size)
      s!"byte {found.header}: segment differs from section {s.name}"
  | found => .error s!"byte 32: {found.length} segments for section {s.name}"

/-! ### The dynamic table -/

/-- One entry of the dynamic table, against the tags and values that the sections call for. -/
def checkDynamicEntry (file : File) (expected : List (Nat × Nat)) (offset : Nat) : Result Nat := do
  let tag ← file.read offset 8
  match expected.lookup tag with
  | none => .error s!"byte {offset}: dynamic entry of type {tag}"
  | some value =>
    file.expect (offset + 8) 8 value s!"dynamic entry of type {tag}"
    return tag

/-- The dynamic table has the entries `DT_SYMTAB`, `DT_SYMENT`, `DT_STRTAB`, `DT_STRSZ`,
`DT_GNU_HASH`, `DT_HASH` and at the end `DT_NULL`. They name the sections `.dynsym`, `.dynstr`,
`.gnu.hash` and `.hash`. A relocation or a needed library would have an entry of its own. -/
def checkDynamic (file : File) (sections : List Section) : Result Unit := do
  let table ← section_ sections ".dynamic"
  let symbols ← section_ sections ".dynsym"
  let strings ← section_ sections ".dynstr"
  let expected := [(6, symbols.address), (11, 24), (5, strings.address), (10, strings.size),
    (0x6ffffef5, (← section_ sections ".gnu.hash").address),
    (4, (← section_ sections ".hash").address)]
  require (table.size == 16 * 7) s!"byte {table.header}: dynamic table of {table.size} bytes"
  let tags ← (List.range 6).mapM fun index =>
    file.checkDynamicEntry expected (table.offset + 16 * index)
  require (expected.all fun (tag, _) => tags.contains tag)
    s!"byte {table.offset}: a dynamic entry is missing or repeated"
  file.expect (table.offset + 16 * 6) 16 0 "end of the dynamic table"

/-! ### Symbols -/

def symbolAt (file : File) (strings : Section) (offset : Nat) : Result Symbol := do
  let entry ← file.read offset 24
  let field (at_ count : Nat) : Nat := entry >>> (8 * at_) % 2 ^ (8 * count)
  return { name := ← file.nameAt strings.offset strings.size (field 0 4), kind := field 4 1 % 16
           binding := field 4 1 / 16, visibility := field 5 1, sectionIndex := field 6 2
           address := field 8 8, size := field 16 8, entry := offset }

/-- The symbols of a table whose names are in the section `strings`, without the empty first one. The
local ones come first, and `sh_info` counts them. -/
def symbolsOf (file : File) (sections : List Section) (table : Section) (strings : String) :
    Result (List Symbol) := do
  let names ← section_ sections strings
  require (sections[table.link]? == some names)
    s!"byte {table.header}: the names of {table.name} are not in {strings}"
  require (table.entry == 24 && table.size % 24 == 0 && 24 ≤ table.size)
    s!"byte {table.header}: size of {table.name} or of its entries"
  file.expect table.offset 24 0 s!"first entry of {table.name}"
  let symbols ← (List.range (table.size / 24 - 1)).mapM fun index =>
    file.symbolAt names (table.offset + 24 * (index + 1))
  require (table.info == (symbols.filter (·.binding == 0)).length + 1 &&
      (symbols.drop (table.info - 1)).all (·.binding != 0))
    s!"byte {table.header}: sh_info of {table.name} does not count its local symbols"
  return symbols

/-- `name.kd` is the descriptor of the kernel `name`. The bytes are compared, since the kernel takes 2 GB to
split a name of 376 characters into them. -/
def isDescriptorName (name : String) : Bool :=
  ".kd".toByteArray.data.toList.isSuffixOf name.toByteArray.data.toList

/-- What the loader resolves is a kernel, its descriptor, or a variable without initial value: the
section, type, visibility and name that each of them has. -/
def symbolForm (owner : Section) (s : Symbol) : Bool :=
  s.binding == 1 && match s.kind with
    | 2 => owner.name == ".text" && s.visibility == 3 && !isDescriptorName s.name
    | 1 => if isDescriptorName s.name then
        owner.name == ".rodata" && s.size == 64 && (s.visibility == 0 || s.visibility == 3)
      else owner.name == ".bss" && s.visibility == 0
    | _ => false

def checkSymbol (sections : List Section) (s : Symbol) : Result Unit := do
  let some owner := sections[s.sectionIndex]? | .error s!"byte {s.entry}: symbol {s.name} is undefined"
  require (symbolForm owner s)
    s!"byte {s.entry}: symbol {s.name} of type {s.kind}, binding {s.binding} and visibility \
      {s.visibility} in {owner.name}"
  require ((s.kind == 2 || 0 < s.size) && owner.address ≤ s.address && s.address < owner.address + owner.size &&
      s.address + s.size ≤ owner.address + owner.size)
    s!"byte {s.entry}: symbol {s.name} is outside its section"

/-- The bytes of two symbols do not overlap. A function without a size has at least one. -/
def apart (a b : Symbol) : Bool :=
  decide (a.address + max 1 a.size ≤ b.address ∨ b.address + max 1 b.size ≤ a.address)

def requireSymbolsApart : List Symbol → Result Unit
  | [] => .ok ()
  | first :: rest => match rest.find? (!apart first ·) with
    | some other => .error s!"byte {other.entry}: symbols {first.name} and {other.name} overlap"
    | none => requireSymbolsApart rest

/-- Every kernel has a descriptor, and every descriptor a kernel. -/
def checkPairs (symbols : List Symbol) : Result Unit :=
  symbols.forM fun s =>
    let other := if isDescriptorName s.name then String.ofList (s.name.toList.take (s.name.length - 3))
      else s.name ++ ".kd"
    let paired := if isDescriptorName s.name then symbols.any (·.name ++ ".kd" == s.name)
      else symbols.any (·.name == s.name ++ ".kd")
    require (s.kind == 1 && !isDescriptorName s.name || paired)
      s!"byte {s.entry}: symbol {s.name} without {other}"

/-- The global symbols of `.symtab` are those of `.dynsym`, and its local ones have other names. -/
def checkStatic (dynamic static : List Symbol) : Result Unit := do
  dynamic.forM fun s => match static.filter (·.name == s.name) with
    | [other] => require ({ other with entry := s.entry } == s)
        s!"byte {other.entry}: symbol {s.name} differs from its entry at byte {s.entry}"
    | found => .error s!"byte {s.entry}: {found.length} symbols {s.name} in .symtab"
  static.forM fun s => require (s.binding == 0 || dynamic.any (·.name == s.name))
    s!"byte {s.entry}: symbol {s.name} is not in .dynsym"

/-- The symbols the loader resolves: the dynamic symbol table, checked against the sections and
against `.symtab`. `.hash` counts its entries, the empty one included. -/
def symbols (file : File) (sections : List Section) : Result (List Symbol) := do
  let table ← section_ sections ".dynsym"
  let found ← file.symbolsOf sections table ".dynstr"
  file.expect ((← section_ sections ".hash").offset + 4) 4 (found.length + 1) "symbol count of .hash"
  requireDistinct "symbol" (·.name) (·.entry) found
  found.forM (checkSymbol sections)
  requireSymbolsApart found
  checkPairs found
  checkStatic found (← file.symbolsOf sections (← section_ sections ".symtab") ".strtab")
  return found

/-- The definition of `name`: the only symbol of this name, global, of the given kind, inside its
section. The result is the symbol and its section. -/
def symbol (sections : List Section) (symbols : List Symbol) (name : String) (kind : Nat) :
    Result (Symbol × Section) :=
  match symbols.filter (·.name == name) with
  | [found] => do
    let some owner := sections[found.sectionIndex]? | .error s!"symbol {name}: undefined"
    require (found.kind == kind && found.binding == 1) s!"symbol {name}: kind or binding"
    require (owner.address ≤ found.address && found.address < owner.address + owner.size &&
      found.address + found.size ≤ owner.address + owner.size) s!"symbol {name}: outside its section"
    return (found, owner)
  | [] => .error s!"no symbol {name}"
  | _ => .error s!"several symbols {name}"

/-! ### The whole container -/

end File

/-- Sections, segments and symbols that agree with each other. -/
structure Container where
  sections : List Section
  segments : List Segment
  symbols : List Symbol
  deriving DecidableEq

def File.container (file : File) : Result Container := do
  let sections ← file.sections
  let segments ← file.segments
  sections.forM (checkPlace segments)
  requireApart 0 (sections.filter (·.isLoaded))
  checkSegment segments 2 (← section_ sections ".dynamic")
  checkSegment segments 4 (← section_ sections ".note")
  file.checkDynamic sections
  return { sections, segments, symbols := ← file.symbols sections }

end AMDGPU.Frontend
