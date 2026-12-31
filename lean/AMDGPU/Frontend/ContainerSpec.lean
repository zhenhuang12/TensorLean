import AMDGPU.Frontend.Captures
import AMDGPU.Frontend.Kernel
import AMDGPU.Frontend.Memory

/-!
A code object with two kernels and a variable, and what is said of wrong containers. The positions and the
values are those `llvm-readelf -S -l -d --dyn-syms -s --hash-table --notes` prints. No proofs are
imported.
-/

namespace AMDGPU.Frontend

/-- A file with two kernels. -/
structure TwoKernels where
  file : File
  target : Target
  /-- the second kernel. The first one is `flushCache` in both. -/
  second : String
  /-- the variable that HIP adds to every code object -/
  variable_ : String
  /-- number of words of the second kernel. The first one has the 64 words up to it. -/
  words : Nat
  /-- file offset of the section headers, and address of `.bss` -/
  headers : Nat
  bss : Nat

def flushCache : String := "_ZN7ck_tileL11flush_cacheEv"

def convertQGrad942 : String :=
  "_ZN7ck_tile6kentryINS_6gfx9_tELi2ENS_25FmhaBwdConvertQGradKernelINS_24BlockFmhaBwdConver\
    tQGradINS_39BlockFmhaBwdConvertQGradPipelineProblemIfDF16bLi256ELi64ELi128ELb1ELb1ENS_29\
    TileFmhaBwdConvertQGradTraitsILb1ELb0ELi2EEEEENS_33BlockFmhaBwdPipelineDefaultPolicyEEEL\
    b0EEEJNSA_33FmhaBwdConvertQGradGroupModeKargsEEEENSt9enable_ifIXnt26kattr_no_packed_fp32\
    _ops_vIT_EEvE4typeEDpT2_"

def convertQGrad950 : String :=
  "_ZN7ck_tile6kentryINS_8gfx950_tELi2ENS_25FmhaBwdConvertQGradKernelINS_24BlockFmhaBwdConv\
    ertQGradINS_39BlockFmhaBwdConvertQGradPipelineProblemIfDF16bLi256ELi64ELi128ELb1ELb1ENS_\
    29TileFmhaBwdConvertQGradTraitsILb1ELb0ELi2EEEEENS_33BlockFmhaBwdPipelineDefaultPolicyEE\
    ELb0EEEJNSA_33FmhaBwdConvertQGradGroupModeKargsEEEENSt9enable_ifIXnt26kattr_no_packed_fp\
    32_ops_vIT_EEvE4typeEDpT2_"

def twoKernels : List TwoKernels :=
  [⟨Captures.convertQGrad942, .gfx942, convertQGrad942, "__hip_cuid_53e2fb0a8718b42f", 1302, 0x2940,
      0x53c8⟩,
    ⟨Captures.convertQGrad950, .gfx950, convertQGrad950, "__hip_cuid_1f28f9490afa5f71", 977, 0x2430,
      0x4eb8⟩]

/-! ### Kernels and variables -/

/-- The symbols that the loader resolves, with their section, address and size. The variable is one zero
byte. The first byte of the code is in the file at 0xe00. What lies between the segments has no contents.
All this is one statement, so that the file is read once. -/
def TwoKernelContainersExpected : Prop :=
  ∀ p ∈ twoKernels, p.file.container.map (fun c =>
      (c.symbols.map (fun s => (s.name, s.sectionIndex, s.address, s.size)), c.variables,
        [p.bss, 0x1e00, 0x1dff, 0x1f00 + 4 * p.words].map (p.file.initialByte c.segments))) =
    .ok ([(flushCache, 8, 0x1e00, 72), (flushCache ++ ".kd", 6, 0xd00, 64),
        (p.second, 8, 0x1f00, 4 * p.words), (p.second ++ ".kd", 6, 0xd40, 64),
        (p.variable_, 11, p.bss, 1)],
      [⟨p.variable_, p.bss, 1⟩], [some 0, some (p.file.field 0xe00 1), none, none])

/-- Name, descriptor, kernarg bytes and number of arguments of both kernels, from the metadata. -/
def TwoKernelMetadataExpected : Prop :=
  ∀ p ∈ twoKernels, (do
      let sections ← p.file.sections
      let id ← p.file.target
      let all ← p.file.metadata sections id
      return all.map fun m : Metadata => (m.name, m.symbol, m.kernargBytes, m.params.length)) =
    .ok [(flushCache, flushCache ++ ".kd", 0, 0), (p.second, p.second ++ ".kd", 128, 1)]

/-- Each kernel is read with its own code and descriptor. Both start in the mode that flushes binary32
denormals. The code of the first one ends where the second one begins, 256 bytes further on. -/
def TwoKernelReadsExpected : Prop :=
  ∀ p ∈ twoKernels, ∀ entry ∈ [(flushCache, 0x1e00, 64), (p.second, 0x1f00, p.words)],
    (p.file.kernel entry.1).map (fun k => (k.name, k.address, k.words.length, k.descriptor.mode)) =
      .ok (entry.1, entry.2.1, entry.2.2, 0x3c0)

/-! ### Wrong edits -/

/-- What is said of the container with `count` bytes at `offset` replaced. -/
def containerMessage (file : File) (offset count value : Nat) : Option String :=
  errorOf (file.patch offset count value).container

/-- A captured file with the kernel `_bwd_preprocess`, and the file offsets of its dynamic table, of
`.symtab` and of the section headers. The address of `.dynamic` is 0x2000 behind the offset. -/
structure OneKernel where
  file : File
  dynamic : Nat
  symtab : Nat
  headers : Nat

def oneKernels : List OneKernel :=
  [⟨Captures.bwdPreprocess950, 0x1080, 0x1500, 0x1728⟩, ⟨Captures.bwdPreprocess942, 0x1040, 0x1588, 0x17b0⟩]

/-- Byte of a section header. The sections are 2 `.dynsym`, 5 `.dynstr`, 6 `.rodata`, 7 `.text`, 12 `.debug_abbrev`,
13 `.debug_info`, 18 `.comment`, 19 `.symtab`, 20 `.shstrtab`. -/
def OneKernel.header (p : OneKernel) (index : Nat) : Nat := p.headers + 64 * index

/-- Byte of a program header: 2 maps the code, 4 is the dynamic table, 7 the note. -/
def programHeader (index : Nat) : Nat := 64 + 56 * index

/-- Type, flags, name and place of a section. -/
def WrongSectionsExpected : Prop :=
  ∀ p ∈ oneKernels,
    containerMessage p.file (p.header 7 + 4) 4 7 =
      some s!"byte {p.header 7}: section .text of type 7 with flags 6" ∧
    containerMessage p.file (p.header 7 + 8) 8 7 =
      some s!"byte {p.header 7}: section .text of type 1 with flags 7" ∧
    containerMessage p.file (p.header 6 + 8) 8 3 =
      some s!"byte {p.header 6}: section .rodata of type 1 with flags 3" ∧
    containerMessage p.file (p.header 13) 4 (p.file.field (p.header 12) 4) =
      some s!"byte {p.header 13}: repeated section .debug_abbrev" ∧
    containerMessage p.file (p.header 7 + 16) 8 0x1900 =
      some s!"byte {p.header 7}: section .text: no segment holds address 6400" ∧
    containerMessage p.file (p.header 7 + 24) 8 0x804 =
      some s!"byte {p.header 7}: section and segment of .text differ" ∧
    -- `.dynstr` reaches into `.rodata`, and `.comment` has an address
    containerMessage p.file (p.header 5 + 32) 8 0x40 =
      some s!"byte {p.header 6}: section .rodata overlaps or is out of order" ∧
    containerMessage p.file (p.header 18 + 16) 8 1 =
      some s!"byte {p.header 18}: section .comment has an address and is not loaded"

/-- The name of `.comment`, in the file at `.shstrtab` plus 189, becomes that of a section for relocations
or for variables with initial values. -/
def UnsupportedSectionsExpected : Prop :=
  ∀ p ∈ oneKernels, ∀ entry ∈ [(".rel.dyn", 0x6e79642e6c65722e), (".data", 0x617461642e)],
    containerMessage p.file (p.file.field (p.header 20 + 24) 8 + 189) 8 entry.2 =
      some s!"byte {p.header 18}: section {entry.1} is not supported"

def WrongSegmentsExpected : Prop :=
  ∀ p ∈ oneKernels,
    containerMessage p.file (programHeader 2 + 4) 4 4 = some s!"byte {p.header 7}: section .text: byte {
      programHeader 2}: segment of address 6144 has flags 4" ∧
    containerMessage p.file (programHeader 2 + 4) 4 7 =
      some s!"byte {programHeader 2}: segment of type 1 with flags 7" ∧
    containerMessage p.file (programHeader 2) 4 3 =
      some s!"byte {programHeader 2}: segment of type 3 with flags 5" ∧
    containerMessage p.file (programHeader 2 + 16) 8 0 =
      some s!"byte {programHeader 2}: loaded segments overlap or are out of order" ∧
    containerMessage p.file (programHeader 4 + 16) 8 (p.dynamic + 0x2010) =
      some s!"byte {programHeader 4}: segment differs from section .dynamic" ∧
    containerMessage p.file (programHeader 7 + 32) 8 16 =
      some s!"byte {programHeader 7}: segment differs from section .note"

/-- The dynamic table starts with `DT_SYMTAB`. Type 7 is `DT_RELA`, type 1 `DT_NEEDED`. The symbol count is
the second word of `.hash`, at 0x6b4. -/
def WrongDynamicExpected : Prop :=
  ∀ p ∈ oneKernels,
    containerMessage p.file p.dynamic 8 7 = some s!"byte {p.dynamic}: dynamic entry of type 7" ∧
    containerMessage p.file p.dynamic 8 1 = some s!"byte {p.dynamic}: dynamic entry of type 1" ∧
    containerMessage p.file (p.dynamic + 8) 8 0x660 = some
      s!"byte {p.dynamic + 8}: dynamic entry of type 6 is 1632, expected 1608" ∧
    containerMessage p.file (p.dynamic + 16) 16 (p.file.field p.dynamic 16) =
      some s!"byte {p.dynamic}: a dynamic entry is missing or repeated" ∧
    containerMessage p.file (p.dynamic + 96) 8 1 = some
      s!"byte {p.dynamic + 96}: end of the dynamic table is 1, expected 0" ∧
    containerMessage p.file 0x6b8 4 2 = some "byte 1720: symbol count of .hash is 2, expected 3"

/-- Type, binding, visibility, section and place of a symbol, and a second one of the same name. In
`.dynsym` the kernel is at 1632 and its descriptor at 1656. -/
def WrongSymbolsExpected : Prop :=
  ∀ p ∈ oneKernels,
    containerMessage p.file 1636 1 0x11 = some
      "byte 1632: symbol _bwd_preprocess of type 1, binding 1 and visibility 3 in .text" ∧
    containerMessage p.file 1636 1 0x22 = some
      "byte 1632: symbol _bwd_preprocess of type 2, binding 2 and visibility 3 in .text" ∧
    containerMessage p.file 1636 1 0x02 = some
      s!"byte {p.header 2}: sh_info of .dynsym does not count its local symbols" ∧
    containerMessage p.file 1637 1 2 = some
      "byte 1632: symbol _bwd_preprocess of type 2, binding 1 and visibility 2 in .text" ∧
    containerMessage p.file 1638 2 6 = some
      "byte 1632: symbol _bwd_preprocess of type 2, binding 1 and visibility 3 in .rodata" ∧
    containerMessage p.file 1638 2 0xfff1 = some "byte 1632: symbol _bwd_preprocess is undefined" ∧
    containerMessage p.file 1640 8 0x1700 =
      some "byte 1632: symbol _bwd_preprocess is outside its section" ∧
    containerMessage p.file 1648 8 0x1000 =
      some "byte 1632: symbol _bwd_preprocess is outside its section" ∧
    containerMessage p.file 1672 8 32 = some
      "byte 1656: symbol _bwd_preprocess.kd of type 1, binding 1 and visibility 0 in .rodata" ∧
    containerMessage p.file 1660 1 0x12 = some
      "byte 1656: symbol _bwd_preprocess.kd of type 2, binding 1 and visibility 0 in .rodata" ∧
    containerMessage p.file 1656 4 (p.file.field 1632 4) =
      some "byte 1656: repeated symbol _bwd_preprocess" ∧
    containerMessage p.file 1662 2 7 = some
      "byte 1656: symbol _bwd_preprocess.kd of type 1, binding 1 and visibility 0 in .text" ∧
    -- the names from another section, a first entry that is not empty, and a name without its first letter
    containerMessage p.file (p.header 2 + 40) 4 1 =
      some s!"byte {p.header 2}: the names of .dynsym are not in .dynstr" ∧
    containerMessage p.file 1608 8 1 = some "byte 1608: first entry of .dynsym is 1, expected 0" ∧
    containerMessage p.file 1632 4 (p.file.field 1632 4 + 1) =
      some "byte 1632: symbol bwd_preprocess without bwd_preprocess.kd"

/-- `.symtab` has the kernel as its symbol 6 and the descriptor as 7. A size, an address and a name that
differ from `.dynsym`, and the local symbol 5 made global. -/
def WrongStaticExpected : Prop :=
  ∀ p ∈ oneKernels,
    let entry := p.symtab + 24 * 6
    containerMessage p.file (entry + 16) 8 64 = some
      s!"byte {entry}: symbol _bwd_preprocess differs from its entry at byte 1632" ∧
    containerMessage p.file (entry + 8) 8 0x1900 = some
      s!"byte {entry}: symbol _bwd_preprocess differs from its entry at byte 1632" ∧
    containerMessage p.file entry 4 (p.file.field (entry + 24) 4) =
      some "byte 1632: 0 symbols _bwd_preprocess in .symtab" ∧
    containerMessage (p.file.patch (p.header 19 + 44) 4 5) (entry - 24 + 4) 1 0x10 =
      some s!"byte {entry - 24}: symbol _DYNAMIC is not in .dynsym"

/-- The variable's section 11 with bytes in the file, or elsewhere, the variable's symbol 5 hidden or in
`.rodata`, and the first kernel, symbol 1, with 4 bytes of the second. `.dynsym` is at 0x890. -/
def WrongGlobalsExpected : Prop :=
  ∀ p ∈ twoKernels,
    let bss := p.headers + 64 * 11
    containerMessage p.file (bss + 4) 4 1 =
      some s!"byte {bss}: section .bss of type 1 with flags 3" ∧
    containerMessage p.file (bss + 16) 8 (p.bss + 1) =
      some s!"byte {bss}: no segment has the zero bytes of .bss" ∧
    containerMessage p.file (0x890 + 24 * 5 + 5) 1 2 = some s!"byte 2312: symbol {
      p.variable_} of type 1, binding 1 and visibility 2 in .bss" ∧
    containerMessage p.file (0x890 + 24 * 5 + 6) 2 6 = some s!"byte 2312: symbol {
      p.variable_} of type 1, binding 1 and visibility 0 in .rodata" ∧
    containerMessage p.file (0x890 + 24 + 16) 8 0x104 =
      some s!"byte 2264: symbols {flushCache} and {p.second} overlap"

/-- A kernel `name` of `size` bytes and its descriptor, as the entries of a symbol table from byte `entry` on. -/
def pairOf (name : String) (address size descriptor entry : Nat) : List Symbol :=
  [⟨name, 2, 1, 3, 7, address, size, entry⟩, ⟨name ++ ".kd", 1, 1, 0, 6, descriptor, 64, entry + 24⟩]

/-- What is said of the symbols of two kernels `f` and `g`: they may not overlap, also if one has no size, and
each has a descriptor and each descriptor a kernel. The code of `f` ends where `g` begins, that of `g` with
the section. -/
def WrongPairsExpected : Prop :=
  let f := pairOf "f" 0x1000 0x100 0x700 24
  let g := pairOf "g" 0x1100 0 0x740 72
  File.requireSymbolsApart (f ++ g) = .ok () ∧ File.checkPairs (f ++ g) = .ok () ∧
  File.codeEnd (f ++ g) 7 0x1000 0x2000 = 0x1100 ∧ File.codeEnd (f ++ g) 7 0x1100 0x2000 = 0x2000 ∧
  errorOf (File.requireSymbolsApart (pairOf "f" 0x1000 0x104 0x700 24 ++ g)) =
    some "byte 72: symbols f and g overlap" ∧
  errorOf (File.requireSymbolsApart (pairOf "f" 0x1100 0 0x700 24 ++ g)) =
    some "byte 72: symbols f and g overlap" ∧
  errorOf (File.requireSymbolsApart (f ++ pairOf "g" 0x1100 0 0x720 72)) =
    some "byte 96: symbols f.kd and g.kd overlap" ∧
  errorOf (File.checkPairs (f ++ g.take 1)) = some "byte 72: symbol g without g.kd" ∧
  errorOf (File.checkPairs (f ++ g.drop 1)) = some "byte 96: symbol g.kd without g"

end AMDGPU.Frontend
