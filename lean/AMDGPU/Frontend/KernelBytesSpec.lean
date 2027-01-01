import AMDGPU.Frontend.Kernel

/-!
What `file.kernel name` returns, said about the bytes of the file. The tables of LLVM's AMDGPU usage and
of the ELF and MessagePack formats are written out here a second time, and nothing of the reader is
used but `File.field`, whose meaning is `FieldExpected`, and the types of the results. The statement
fixes every field of the kernel (`KernelUniqueExpected`), so a reader that returns another value for
any of them contradicts it. No proofs are imported.
-/

namespace AMDGPU.Frontend

namespace Bytes

/-! ### ELF -/

/-- The ASCII characters are at byte `offset`, with a zero byte behind them. -/
def NameAt (file : File) : Nat → List Char → Prop
  | offset, [] => file.field offset 1 = 0
  | offset, char :: rest =>
    file.field offset 1 = char.toNat ∧ (char.toNat ≠ 0 ∧ char.toNat < 128) ∧ NameAt file (offset + 1) rest

/-- Byte of a section header: `e_shoff` is at 40 and a header has 64 bytes. -/
def sectionHeader (file : File) (index : Nat) : Nat := file.field 40 8 + 64 * index

/-- `sh_offset` of the section that `e_shstrndx` names, plus `sh_name`. -/
def sectionName (file : File) (index : Nat) : Nat :=
  file.field (sectionHeader file (file.field 62 2) + 24) 8 + file.field (sectionHeader file index) 4

/-- Where a section is in memory and in the file. -/
structure Extent where
  index : Nat
  address : Nat
  offset : Nat
  size : Nat

/-- `extent` is that of the only section called `name`, and the section has this type and these flags. -/
def SectionIs (file : File) (name : String) (kind flags : Nat) (extent : Extent) : Prop :=
  let header := sectionHeader file extent.index
  extent.index < file.field 60 2 ∧ NameAt file (sectionName file extent.index) name.toList ∧
  (∀ other < file.field 60 2, NameAt file (sectionName file other) name.toList → other = extent.index) ∧
  file.field (header + 4) 4 = kind ∧ file.field (header + 8) 8 = flags ∧
  file.field (header + 16) 8 = extent.address ∧ file.field (header + 24) 8 = extent.offset ∧
  file.field (header + 32) 8 = extent.size

/-- Byte of a symbol. An entry of a symbol table has 24 bytes. -/
def symbolEntry (table : Extent) (index : Nat) : Nat := table.offset + 24 * index

/-- The symbol `index` is called `name`. -/
def SymbolNamed (file : File) (table names : Extent) (index : Nat) (name : String) : Prop :=
  NameAt file (names.offset + file.field (symbolEntry table index) 4) name.toList

/-- The symbol `index` is global, of type `kind`, and lies in `owner` at `address`. -/
def SymbolIs (file : File) (table owner : Extent) (index kind address : Nat) : Prop :=
  let entry := symbolEntry table index
  0 < index ∧ index < table.size / 24 ∧ file.field (entry + 4) 1 = 16 + kind ∧
  file.field (entry + 6) 2 = owner.index ∧ file.field (entry + 8) 8 = address ∧
  owner.address ≤ address ∧ address < owner.address + owner.size

/-- The only symbol called `name` is this one. -/
def DefinedAt (file : File) (table names owner : Extent) (name : String) (kind address : Nat) : Prop :=
  ∃ index, SymbolIs file table owner index kind address ∧ SymbolNamed file table names index name ∧
    ∀ other, 0 < other → other < table.size / 24 → SymbolNamed file table names other name →
      other = index

/-- The code of the function at `address` ends where the next function starts, or with its section. -/
def CodeEnds (file : File) (table text : Extent) (address stop : Nat) : Prop :=
  address < stop ∧ stop ≤ text.address + text.size ∧
  (stop = text.address + text.size ∨ ∃ index, SymbolIs file table text index 2 stop) ∧
  ∀ index next, SymbolIs file table text index 2 next → address < next → stop ≤ next

/-- A program header maps `count` bytes at `address` to `offset` in the file, with these flags. -/
def Mapped (file : File) (address offset count flags : Nat) : Prop :=
  ∃ index < file.field 56 2, let header := file.field 32 8 + 56 * index
    file.field header 4 = 1 ∧ file.field (header + 4) 4 = flags ∧
    file.field (header + 16) 8 ≤ address ∧
    address + count ≤ file.field (header + 16) 8 + file.field (header + 32) 8 ∧
    offset = file.field (header + 8) 8 + (address - file.field (header + 16) 8)

/-- `e_flags`: the processor in the lowest byte, then two bits for XNACK and two for SRAM ECC. -/
def TargetIs (file : File) (id : TargetId) : Prop :=
  let mode : Option Bool → Nat
    | none => 1
    | some false => 2
    | some true => 3
  file.field 48 4 = (match id.target with | .gfx950 => 0x4f | .gfx942 => 0x4c) +
    256 * mode id.xnack + 1024 * mode id.sramecc

/-! ### Kernel descriptor -/

/-- The descriptor in the 512 bits `bits`, by the bit positions of the documentation:
`compute_pgm_rsrc3` starts at 352, `compute_pgm_rsrc1` at 384, `compute_pgm_rsrc2` at 416 and the kernel
code properties at 448. -/
def descriptorOf (bits : Nat) : Descriptor :=
  let field (low width : Nat) : Nat := bits / 2 ^ low % 2 ^ width
  let flag (low : Nat) : Bool := decide (field low 1 = 1)
  { groupBytes := field 0 32, privateBytes := field 32 32, kernargBytes := field 64 32
    entryOffset := if field 128 64 < 2 ^ 63 then field 128 64 else (field 128 64 : Int) - 2 ^ 64
    registers :=
      { sgprs := 8 * field 390 4 + 8, vgprs := 8 * field 384 6 + 8, accumOffset := 4 * field 352 6 + 4 }
    -- `FLOAT_ROUND_MODE` and `FLOAT_DENORM_MODE`, `ENABLE_DX10_CLAMP`, `ENABLE_IEEE_MODE`, `FP16_OVFL`
    mode := field 396 8 + 2 ^ 8 * field 405 1 + 2 ^ 9 * field 407 1 + 2 ^ 23 * field 410 1
    usesScratch := flag 416, userSgprs := field 417 5, groupIdX := flag 423, groupIdY := flag 424
    groupIdZ := flag 425, workItemDims := field 427 2, dispatchPtr := flag 449, queuePtr := flag 450
    kernargPtr := flag 451, dispatchId := flag 452, privateSizeSgpr := flag 454
    dynamicStack := flag 459, preloadWords := field 464 7, preloadOffset := field 471 9 }

/-- Lowest bit, width and value of every field that has one value. `compute_pgm_rsrc3`: nothing above
`ACCUM_OFFSET`, so no `TG_SPLIT`. `compute_pgm_rsrc1`: no `PRIORITY`, rounding to nearest even for both
widths, denormals of 16 and 64 bits kept, not privileged, no debug mode, nothing above.
`compute_pgm_rsrc2`: no trap handler, workgroup information, exceptions or group memory. Properties: no
private segment buffer, no flat scratch, waves of 64. The rest is reserved. -/
def fixedFields : List (Nat × Nat × Nat) :=
  [(96, 32, 0), (192, 160, 0), (358, 26, 0), (394, 2, 0), (396, 2, 0), (398, 2, 0),
    (402, 2, 3), (404, 1, 0), (406, 1, 0), (408, 8, 0), (422, 1, 0),
    (426, 1, 0), (429, 2, 0), (431, 9, 0), (440, 8, 0), (448, 1, 0), (453, 1, 0), (455, 3, 0),
    (458, 1, 0), (460, 4, 0), (480, 32, 0)]

/-- The descriptor is one that the semantics cover: the fixed fields have their values, denormals
of binary32 are all kept or all flushed, the register counts
are possible, and the user registers are exactly those of the enabled fields. -/
def DescriptorCovered (bits : Nat) (d : Descriptor) : Prop :=
  (∀ entry ∈ fixedFields, bits / 2 ^ entry.1 % 2 ^ entry.2.1 = entry.2.2) ∧
  (bits / 2 ^ 400 % 4 = 0 ∨ bits / 2 ^ 400 % 4 = 3) ∧
  d.registers.sgprs ≤ 112 ∧ d.registers.accumOffset ≤ d.registers.vgprs ∧ d.workItemDims ≤ 2 ∧
  d.userSgprs = 2 * d.dispatchPtr.toNat + 2 * d.queuePtr.toNat + 2 * d.kernargPtr.toNat +
    2 * d.dispatchId.toNat + d.privateSizeSgpr.toNat + d.preloadWords ∧
  d.userSgprs ≤ 16 ∧ (d.preloadWords = 0 ∨ d.kernargPtr = true) ∧
  4 * (d.preloadOffset + d.preloadWords) ≤ d.kernargBytes ∧ (d.privateBytes = 0 ∨ d.usesScratch = true)

/-! ### MessagePack -/

/-- The number in `count` bytes, the first one most significant. -/
def bigEndian (file : File) (offset : Nat) : Nat → Nat
  | 0 => 0
  | count + 1 => 256 * bigEndian file offset count + file.field (offset + count) 1

/-- The number of `count` bytes in two's complement. -/
def signed (file : File) (offset count : Nat) : Int :=
  let value := bigEndian file offset count
  if value < 2 ^ (8 * count - 1) then value else (value : Int) - 2 ^ (8 * count)

/-- What a value at `offset` starts with, and where its contents start. -/
def headAt (file : File) (offset : Nat) : Option (File.Head × Nat) :=
  let tag := file.field offset 1
  let number (count : Nat) : Nat := bigEndian file (offset + 1) count
  if tag ≤ 0x7f then some (.value (.int tag), offset + 1)
  else if tag ≤ 0x8f then some (.map (tag - 0x80), offset + 1)
  else if tag ≤ 0x9f then some (.array (tag - 0x90), offset + 1)
  else if tag ≤ 0xbf then some (.text (tag - 0xa0), offset + 1)
  else if 0xe0 ≤ tag then some (.value (.int (tag - 0x100)), offset + 1)
  else match tag with
    | 0xc0 => some (.value .null, offset + 1)
    | 0xc2 => some (.value (.bool false), offset + 1)
    | 0xc3 => some (.value (.bool true), offset + 1)
    | 0xcc => some (.value (.int (number 1)), offset + 2)
    | 0xcd => some (.value (.int (number 2)), offset + 3)
    | 0xce => some (.value (.int (number 4)), offset + 5)
    | 0xcf => some (.value (.int (number 8)), offset + 9)
    | 0xd0 => some (.value (.int (signed file (offset + 1) 1)), offset + 2)
    | 0xd1 => some (.value (.int (signed file (offset + 1) 2)), offset + 3)
    | 0xd2 => some (.value (.int (signed file (offset + 1) 4)), offset + 5)
    | 0xd3 => some (.value (.int (signed file (offset + 1) 8)), offset + 9)
    | 0xd9 => some (.text (number 1), offset + 2)
    | 0xda => some (.text (number 2), offset + 3)
    | 0xdb => some (.text (number 4), offset + 5)
    | 0xdc => some (.array (number 2), offset + 3)
    | 0xdd => some (.array (number 4), offset + 5)
    | 0xde => some (.map (number 2), offset + 3)
    | 0xdf => some (.map (number 4), offset + 5)
    | _ => none

/-- The characters of a text, one byte each. -/
def TextAt (file : File) (offset count : Nat) (text : String) : Prop :=
  text.toList.length = count ∧
  ∀ i char, text.toList[i]? = some char → file.field (offset + i) 1 = char.toNat

mutual
  /-- The bytes from `start` to `stop` hold the value. -/
  inductive Holds (file : File) : (start stop : Nat) → Value → Prop
    | value {start stop value} : headAt file start = some (.value value, stop) → Holds file start stop value
    | text {start next count text} : headAt file start = some (.text count, next) →
        TextAt file next count text → Holds file start (next + count) (.text text)
    | array {start next stop count items} : headAt file start = some (.array count, next) →
        HoldsItems file next stop count items → Holds file start stop (.array items)
    | map {start next stop count entries} : headAt file start = some (.map count, next) →
        HoldsEntries file next stop count entries → Holds file start stop (.map entries)

  /-- `count` values one after the other. -/
  inductive HoldsItems (file : File) : (start stop count : Nat) → List Value → Prop
    | nil {start} : HoldsItems file start start 0 []
    | cons {start next stop count first rest} : Holds file start next first →
        HoldsItems file next stop count rest → HoldsItems file start stop (count + 1) (first :: rest)

  /-- `count` pairs of a text and a value, each with the byte at which it starts. No key is repeated. -/
  inductive HoldsEntries (file : File) : (start stop count : Nat) → List (String × Nat × Value) → Prop
    | nil {start} : HoldsEntries file start start 0 []
    | cons {start middle next stop count key first rest} : Holds file start middle (.text key) →
        Holds file middle next first → HoldsEntries file next stop count rest →
        (∀ entry ∈ rest, entry.1 ≠ key) →
        HoldsEntries file start stop (count + 1) ((key, start, first) :: rest)
end

/-! ### Metadata -/

/-- A map has this value under this key. -/
def Has (value : Value) (key : String) (found : Value) : Prop :=
  ∃ entries offset, value = .map entries ∧ (key, offset, found) ∈ entries

/-- A key that may be missing. -/
def MayHave (value : Value) (key : String) (found : Option Value) : Prop :=
  match found with
  | some found => Has value key found
  | none => ∀ other, ¬Has value key other

/-- The kinds of arguments, by the size that the documentation gives them. -/
def KindHasSize (kind : String) (size : Nat) : Prop :=
  kind ∈ ["by_value", "hidden_none"] ∨
  size = 2 ∧ kind ∈ ["hidden_group_size_x", "hidden_group_size_y", "hidden_group_size_z",
    "hidden_remainder_x", "hidden_remainder_y", "hidden_remainder_z", "hidden_grid_dims"] ∨
  size = 4 ∧ kind ∈ ["dynamic_shared_pointer", "hidden_block_count_x", "hidden_block_count_y",
    "hidden_block_count_z", "hidden_dynamic_lds_size", "hidden_private_base", "hidden_shared_base"] ∨
  size = 8 ∧ kind ∈ ["global_buffer", "hidden_global_offset_x", "hidden_global_offset_y",
    "hidden_global_offset_z", "hidden_printf_buffer", "hidden_hostcall_buffer",
    "hidden_multigrid_sync_arg", "hidden_heap_v1", "hidden_default_queue", "hidden_completion_action",
    "hidden_queue_ptr"]

structure ParamIs (value : Value) (p : Param) : Prop where
  name : MayHave value ".name" (p.name.map .text)
  offset : Has value ".offset" (.int p.offset)
  size : Has value ".size" (.int p.size)
  kind : Has value ".value_kind" (.text p.kind)
  space : MayHave value ".address_space" (p.addressSpace.map .text)
  sized : KindHasSize p.kind p.size
  /-- Pointers are to global memory, or to group memory that the host sizes. -/
  pointer : p.addressSpace = if p.kind = "global_buffer" then some "global"
    else if p.kind = "dynamic_shared_pointer" then some "local" else none

structure MetadataIs (value : Value) (m : Metadata) : Prop where
  name : Has value ".name" (.text m.name)
  symbol : Has value ".symbol" (.text m.symbol)
  params : ∃ args, (Has value ".args" (.array args) ∨ (∀ other, ¬Has value ".args" other) ∧ args = []) ∧
    List.Forall₂ ParamIs args m.params
  kernargBytes : Has value ".kernarg_segment_size" (.int m.kernargBytes)
  kernargAlign : Has value ".kernarg_segment_align" (.int m.kernargAlign)
  groupBytes : Has value ".group_segment_fixed_size" (.int m.groupBytes)
  privateBytes : Has value ".private_segment_fixed_size" (.int m.privateBytes)
  waveSize : Has value ".wavefront_size" (.int m.waveSize)
  sgprs : Has value ".sgpr_count" (.int m.sgprs)
  vgprs : Has value ".vgpr_count" (.int m.vgprs)
  agprs : MayHave value ".agpr_count" (m.agprs.map fun count : Nat => .int count)
  maxWorkgroup : Has value ".max_flat_workgroup_size" (.int m.maxWorkgroup)
  /-- Three zeros mean that the shape is free. -/
  workgroup : match m.workgroup with
    | some (x, y, z) => Has value ".reqd_workgroup_size" (.array [.int x, .int y, .int z]) ∧ 0 < x * y * z
    | none => MayHave value ".reqd_workgroup_size" none ∨
        Has value ".reqd_workgroup_size" (.array [.int 0, .int 0, .int 0])
  /-- Every argument is in the kernarg segment, and they come in order without overlap. -/
  inside : ∀ p ∈ m.params, 0 < p.size ∧ p.offset + p.size ≤ m.kernargBytes
  apart : m.params.Pairwise fun a b => a.offset + a.size ≤ b.offset
  aligned : ∃ exponent, m.kernargAlign = 2 ^ exponent
  /-- A fixed shape is not larger than the largest workgroup. -/
  fits : 0 < m.maxWorkgroup ∧ ∀ x y z, m.workgroup = some (x, y, z) → x * y * z ≤ m.maxWorkgroup
  dynamicStack : if m.dynamicStack then Has value ".uses_dynamic_stack" (.bool true)
    else ¬Has value ".uses_dynamic_stack" (.bool true)
  uniform : if m.uniform then Has value ".uniform_work_group_size" (.int 1)
    else ¬Has value ".uniform_work_group_size" (.int 1)

/-- The note section is one note: the length 7 of the vendor's name, the length of the contents, type 32,
`AMDGPU` with a zero byte and one byte of padding, and the metadata. -/
def MetadataNote (file : File) (note : Extent) (top : Value) : Prop :=
  let size := file.field (note.offset + 4) 4
  file.field note.offset 4 = 7 ∧ file.field (note.offset + 8) 4 = 32 ∧
  NameAt file (note.offset + 12) "AMDGPU".toList ∧ note.size = 20 + (size + 3) / 4 * 4 ∧
  Holds file (note.offset + 20) (note.offset + 20 + size) top

/-- The metadata name the target of `e_flags`. Version 1.0 has no target. -/
def TargetNamed (top : Value) (id : TargetId) : Prop :=
  Has top "amdhsa.version" (.array [.int 1, .int 2]) ∧ Has top "amdhsa.target" (.text id.name) ∨
  Has top "amdhsa.version" (.array [.int 1, .int 2]) ∧ Has top "amdhsa.target" (.text id.subarchName) ∨
  Has top "amdhsa.version" (.array [.int 1, .int 0]) ∧ MayHave top "amdhsa.target" none

/-- `metadata` is the only entry for the descriptor `symbol`. -/
def DescribedBy (top : Value) (symbol : String) (metadata : Metadata) : Prop :=
  ∃ (kernels : List Value) (index : Nat) (own : Value), Has top "amdhsa.kernels" (.array kernels) ∧
    kernels[index]? = some own ∧ MetadataIs own metadata ∧ metadata.symbol = symbol ∧
    ∀ (other : Nat) (value : Value), kernels[other]? = some value → Has value ".symbol" (.text symbol) →
      other = index

/-! ### The kernel -/

/-- `k` is the kernel `name` of the file, by all three of its descriptions. -/
def KernelIs (file : File) (name : String) (k : Kernel) : Prop :=
  ∃ (text rodata table names note : Extent) (rodataFlags descriptor start : Nat) (top : Value),
    -- the sections
    SectionIs file ".text" 1 6 text ∧ SectionIs file ".rodata" 1 rodataFlags rodata ∧
    SectionIs file ".dynsym" 11 2 table ∧ SectionIs file ".dynstr" 3 2 names ∧
    SectionIs file ".note" 7 2 note ∧
    -- the code
    k.name = name ∧ TargetIs file k.id ∧ DefinedAt file table names text name 2 k.address ∧
    k.address % 256 = 0 ∧ CodeEnds file table text k.address (k.address + 4 * k.words.length) ∧
    k.offset = text.offset + (k.address - text.address) ∧
    Mapped file k.address k.offset (4 * k.words.length) 5 ∧
    k.offset + 4 * k.words.length ≤ file.size ∧
    (∀ i < k.words.length, k.words[i]? = some (file.field (k.offset + 4 * i) 4)) ∧
    -- the descriptor
    DefinedAt file table names rodata (name ++ ".kd") 1 descriptor ∧ descriptor % 64 = 0 ∧
    start = rodata.offset + (descriptor - rodata.address) ∧ Mapped file descriptor start 64 4 ∧
    start + 64 ≤ file.size ∧ k.descriptor = descriptorOf (file.field start 64) ∧
    k.descriptorWords = (List.range 16).map (fun i => file.field (start + 4 * i) 4) ∧
    descriptor + k.descriptor.entryOffset = k.address ∧
    -- the metadata
    MetadataNote file note top ∧ TargetNamed top k.id ∧ DescribedBy top (name ++ ".kd") k.metadata ∧
    k.metadata.name = name ∧ k.descriptor.groupBytes = k.metadata.groupBytes ∧
    k.descriptor.privateBytes = k.metadata.privateBytes ∧
    (k.descriptor.kernargBytes = 0 ∨ k.descriptor.kernargBytes = k.metadata.kernargBytes) ∧
    k.metadata.waveSize = 64 ∧
    k.descriptor.dynamicStack = k.metadata.dynamicStack ∧
    k.metadata.sgprs ≤ k.descriptor.registers.sgprs ∧
    k.metadata.vgprs ≤ k.descriptor.registers.vgprs ∧
    -- what a launch relies on
    DescriptorCovered (file.field start 64) k.descriptor ∧
    (k.descriptor.preloadWords = 0 ∨ 64 < k.words.length)

end Bytes

/-- A reader that does what a certificate relies on: what it returns is in the bytes. -/
def ReadsKernels (read : File → String → Result Kernel) : Prop :=
  ∀ (file : File) (name : String) (k : Kernel), read file name = .ok k → Bytes.KernelIs file name k

/-- What a certificate about `file.kernel name` is about. -/
def KernelExpected : Prop :=
  ReadsKernels File.kernel

/-- The bytes leave no choice: at most one kernel meets the statement. -/
def KernelUniqueExpected : Prop :=
  ∀ (file : File) (name : String) (k other : Kernel),
    Bytes.KernelIs file name k → Bytes.KernelIs file name other → other = k

/-- So a changed reader either meets the statement and returns what `File.kernel` returns, or contradicts
the statement. -/
def ReadersAgreeExpected : Prop :=
  ∀ read, ReadsKernels read → ∀ (file : File) (name : String) (k other : Kernel),
    file.kernel name = .ok k → read file name = .ok other → other = k

end AMDGPU.Frontend
