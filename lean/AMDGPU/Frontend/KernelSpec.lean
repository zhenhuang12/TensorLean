import AMDGPU.Frontend.DescriptorSpec
import AMDGPU.Frontend.KernelBytesSpec

/-!
The kernels of the captures and what is said of wrong files, next to `KernelExpected`, which is about
every file. This is the counterpart of `Frontend/Kernel.lean`, which reads a PTX entry with its
parameters and directives. The values of the captured kernels are those
`llvm-readelf --notes` and `--dyn-syms` print. No proofs are imported.
-/

namespace AMDGPU.Frontend

/-! ### The captured kernels -/

/-- `count` arguments of `size` bytes one after the other, the first one at `offset`. -/
def pointers (offset count : Nat) : List Param :=
  (List.range count).map fun i => ⟨none, offset + 8 * i, 8, "global_buffer", some "global"⟩

def scalars (offset count : Nat) : List Param :=
  (List.range count).map fun i => ⟨none, offset + 4 * i, 4, "by_value", none⟩

def attnFwdParams : List Param := pointers 0 5 ++ scalars 40 27 ++ pointers 152 2
def bwdPreprocessParams : List Param := pointers 0 3 ++ scalars 24 9 ++ pointers 64 2
def bwdNoncausalParams : List Param :=
  pointers 0 3 ++ scalars 24 1 ++ pointers 32 6 ++ scalars 80 34 ++ pointers 216 2

/-- What a launch uses of a kernel, without its code. -/
structure Launched where
  name : String
  target : Target
  params : List Param
  kernargBytes : Nat
  kernargAlign : Nat
  groupBytes : Nat
  privateBytes : Nat
  maxWorkgroup : Nat
  uniform : Bool
  dynamicStack : Bool
  /-- address of the symbol, and number of words from it -/
  address : Nat
  words : Nat
  entryPoints : List Nat
  /-- user SGPRs, those of them that hold preloaded arguments, and the first preloaded word -/
  userSgprs : Nat × Nat × Nat
  /-- workgroup ids x, y and z in SGPRs, and the last work-item dimension in `v0` -/
  ids : Bool × Bool × Bool × Nat
  deriving DecidableEq

def Kernel.launched (k : Kernel) : Launched where
  name := k.name
  target := k.target
  params := k.params
  kernargBytes := k.descriptor.kernargBytes
  kernargAlign := k.metadata.kernargAlign
  groupBytes := k.descriptor.groupBytes
  privateBytes := k.descriptor.privateBytes
  maxWorkgroup := k.metadata.maxWorkgroup
  uniform := k.metadata.uniform
  dynamicStack := k.descriptor.dynamicStack
  address := k.address
  words := k.words.length
  entryPoints := k.entryPoints
  userSgprs := (k.descriptor.userSgprs, k.descriptor.preloadWords, k.descriptor.preloadOffset)
  ids := (k.descriptor.groupIdX, k.descriptor.groupIdY, k.descriptor.groupIdZ,
    k.descriptor.workItemDims)

/-- The three kernels, with what differs between the targets. The 14 preloaded words follow the
kernarg pointer in `s0` and `s1`. -/
def attnFwd (target : Target) (privateBytes words : Nat) : Launched :=
  { name := "attn_fwd", target, params := attnFwdParams, kernargBytes := 168, kernargAlign := 8
    groupBytes := 0, privateBytes, maxWorkgroup := 256, uniform := true, dynamicStack := false
    address := 0x1b00, words, entryPoints := [0, 64], userSgprs := (16, 14, 0)
    ids := (true, true, true, 0) }

def bwdPreprocess (target : Target) (words : Nat) : Launched :=
  { name := "_bwd_preprocess", target, params := bwdPreprocessParams, kernargBytes := 80
    kernargAlign := 8, groupBytes := 0, privateBytes := 0, maxWorkgroup := 512, uniform := true
    dynamicStack := false, address := 0x1800, words, entryPoints := [0, 64]
    userSgprs := (16, 14, 0), ids := (true, true, true, 0) }

def bwdNoncausal (target : Target) (words : Nat) : Launched :=
  { name := "bwd_kernel_fused_noncausal", target, params := bwdNoncausalParams, kernargBytes := 232
    kernargAlign := 8, groupBytes := 0, privateBytes := 0, maxWorkgroup := 256, uniform := true
    dynamicStack := false, address := 0x1d00, words, entryPoints := [0, 64]
    userSgprs := (16, 14, 0), ids := (true, true, true, 0) }

def CapturedKernelsExpected : Prop :=
  Captures.attnFwd950.onlyKernel.map (·.launched) = .ok (attnFwd .gfx950 0 2160) ∧
  Captures.bwdPreprocess950.onlyKernel.map (·.launched) = .ok (bwdPreprocess .gfx950 544) ∧
  Captures.bwdNoncausal950.onlyKernel.map (·.launched) = .ok (bwdNoncausal .gfx950 3888) ∧
  Captures.attnFwd942.onlyKernel.map (·.launched) = .ok (attnFwd .gfx942 180 2960) ∧
  Captures.bwdPreprocess942.onlyKernel.map (·.launched) = .ok (bwdPreprocess .gfx942 528) ∧
  Captures.bwdNoncausal942.onlyKernel.map (·.launched) = .ok (bwdNoncausal .gfx942 5392)

/-! ### Wrong edits -/

/-- Offsets in a file of what the edits change: in the metadata the key `.args`, the first `by_value`,
the digit after `gfx9`, the value of `.wavefront_size`, the minor version, and offset and size of the
first argument. Then the descriptor, and the entry of the kernel's symbol in `.dynsym`. Last
the first characters of `.name` and `.symbol`. -/
structure Places where
  file : File
  args : Nat
  byValue : Nat
  target : Nat
  waveSize : Nat
  version : Nat
  firstOffset : Nat
  firstSize : Nat
  descriptor : Nat
  symbol : Nat
  name : Nat
  descriptorName : Nat

def capturedPlaces : List Places :=
  [⟨Captures.attnFwd950, 566, 929, 2396, 2357, 2415, 605, 612, 2624, 2440, 2172, 2250⟩,
    ⟨Captures.bwdPreprocess950, 566, 797, 1585, 1546, 1604, 603, 610, 1792, 1632, 1348, 1433⟩,
    ⟨Captures.bwdNoncausal950, 566, 799, 3014, 2975, 3033, 605, 612, 3264, 3064, 2753, 2849⟩,
    ⟨Captures.attnFwd942, 566, 929, 2398, 2359, 2417, 605, 612, 2624, 2448, 2172, 2251⟩,
    ⟨Captures.bwdPreprocess942, 566, 797, 1585, 1546, 1604, 603, 610, 1792, 1632, 1348, 1433⟩,
    ⟨Captures.bwdNoncausal942, 567, 800, 3015, 2976, 3034, 606, 613, 3264, 3064, 2754, 2850⟩]

/-- What is said of the file with the byte at `offset` replaced. -/
def editMessage (file : File) (offset value : Nat) : Option String :=
  errorOf (file.patch offset 1 value).onlyKernel

/-- One changed byte is rejected with its place: an unknown metadata key and argument kind, another
target, wave size or version, arguments that overlap or have a wrong size, a descriptor whose kernarg
size or entry differs, and a symbol that is no function. The metadata map starts at byte 532. -/
def WrongKernelsExpected : Prop :=
  ∀ p ∈ capturedPlaces,
    editMessage p.file (p.args + 4) 0x7a = some s!"byte {p.args - 1}: unknown metadata key .argz" ∧
    editMessage p.file (p.byValue + 7) 0x66 =
      some s!"byte {p.byValue - 29}: unknown argument kind by_valuf" ∧
    editMessage p.file p.waveSize 0x20 = some
      s!"byte {p.descriptor + 57}: wavefront size is 64 in the descriptor and 32 in the metadata" ∧
    editMessage p.file p.version 1 = some "byte 532: metadata version 1.1" ∧
    editMessage p.file p.firstOffset 1 = some
      s!"byte {p.args - 1}: arguments overlap, are empty or leave the kernarg segment" ∧
    editMessage p.file p.firstSize 4 =
      some s!"byte {p.firstOffset - 30}: global_buffer of 4 bytes" ∧
    -- the `g` of the address space `global`
    editMessage p.file (p.firstOffset - 14) 0x58 =
      some s!"byte {p.firstOffset - 30}: global_buffer in address space Xlobal" ∧
    editMessage p.file (p.descriptor + 8) 0x60 = some
      s!"byte {p.descriptor + 8}: kernarg segment size is 96 in the descriptor and {
        p.file.field (p.descriptor + 8) 1} in the metadata" ∧
    errorOf (p.file.kernel "other") = some "no symbol other"

/-- A name with another first character. -/
def changedName (name : String) : String := String.ofList ('X' :: name.toList.tail)

/-- The same for edits whose message names the kernel or the target. -/
def WrongNamesExpected : Prop :=
  ∀ p ∈ capturedPlaces, ∀ name ∈ (p.file.kernelNames.toOption.getD []),
    editMessage p.file (p.descriptor + 17) 0 =
      some s!"byte {p.descriptor + 16}: the descriptor does not enter at symbol {name}" ∧
    errorOf ((p.file.patch (p.symbol + 4) 1 0x11).kernel name) =
      some s!"byte {p.symbol}: symbol {name} of type 1, binding 1 and visibility 3 in .text" ∧
    editMessage p.file p.name 0x58 = some s!"byte {p.descriptorName - 9}: kernel {
      changedName name} with the descriptor {name}.kd" ∧
    editMessage p.file p.descriptorName 0x58 = some s!"byte {p.descriptorName - 9}: kernel {
      name} with the descriptor {changedName name}.kd" ∧
    -- both changed alike. The note starts at 512.
    editMessage (p.file.patch p.name 1 0x58) p.descriptorName 0x58 =
      some s!"byte 512: metadata of {changedName name}, which is no kernel of the file" ∧
    editMessage p.file p.target 0x30 = some (if p.file.field 48 1 = 0x4f then
      "byte 532: amdhsa.target is amdgcn-amd-amdhsa--gfx900, e_flags say amdgcn-amd-amdhsa--gfx950"
    else
      "byte 532: amdhsa.target is amdgcn-amd-amdhsa--gfx902, e_flags say amdgcn-amd-amdhsa--gfx942")

/-! ### Wrong readers -/

/-- Each field of a kernel with another value. A reader that returns one of these made a mistake there. -/
def wrongKernels : List (Kernel → Kernel) :=
  let descriptor (change : Descriptor → Descriptor) (k : Kernel) : Kernel :=
    { k with descriptor := change k.descriptor }
  let metadata (change : Metadata → Metadata) (k : Kernel) : Kernel :=
    { k with metadata := change k.metadata }
  let param (change : Param → Param) : Kernel → Kernel :=
    metadata fun m => { m with params := m.params.modify 1 change }
  [fun k => { k with name := k.name ++ "_" },
    fun k => { k with id.target := match k.id.target with | .gfx950 => .gfx942 | .gfx942 => .gfx950 },
    fun k => { k with id.xnack := some true }, fun k => { k with id.sramecc := some true },
    fun k => { k with address := k.address + 256 }, fun k => { k with offset := k.offset + 4 },
    fun k => { k with words := k.words.modify 100 (· + 1) }, fun k => { k with words := k.words.dropLast },
    fun k => { k with words := k.words ++ [0] },
    fun k => { k with descriptorWords := k.descriptorWords.modify 12 (· + 1) },
    descriptor fun d => { d with groupBytes := d.groupBytes + 1 },
    descriptor fun d => { d with privateBytes := d.privateBytes + 1 },
    descriptor fun d => { d with kernargBytes := d.kernargBytes + 1 },
    descriptor fun d => { d with entryOffset := d.entryOffset + 256 },
    descriptor fun d => { d with registers.sgprs := d.registers.sgprs + 8 },
    descriptor fun d => { d with registers.vgprs := d.registers.vgprs + 8 },
    descriptor fun d => { d with registers.accumOffset := d.registers.accumOffset + 4 },
    descriptor fun d => { d with usesScratch := !d.usesScratch },
    descriptor fun d => { d with userSgprs := d.userSgprs + 1 },
    descriptor fun d => { d with groupIdX := !d.groupIdX },
    descriptor fun d => { d with groupIdY := !d.groupIdY },
    descriptor fun d => { d with groupIdZ := !d.groupIdZ },
    descriptor fun d => { d with workItemDims := d.workItemDims + 1 },
    descriptor fun d => { d with dispatchPtr := !d.dispatchPtr },
    descriptor fun d => { d with queuePtr := !d.queuePtr },
    descriptor fun d => { d with kernargPtr := !d.kernargPtr },
    descriptor fun d => { d with dispatchId := !d.dispatchId },
    descriptor fun d => { d with privateSizeSgpr := !d.privateSizeSgpr },
    descriptor fun d => { d with dynamicStack := !d.dynamicStack },
    descriptor fun d => { d with preloadWords := d.preloadWords + 1 },
    descriptor fun d => { d with preloadOffset := d.preloadOffset + 1 },
    metadata fun m => { m with name := m.name ++ "_" }, metadata fun m => { m with symbol := m.name },
    param fun p => { p with name := some "K" }, param fun p => { p with offset := p.offset + 4 },
    param fun p => { p with size := p.size + 4 }, param fun p => { p with kind := "by_value" },
    param fun p => { p with addressSpace := none },
    metadata fun m => { m with params := m.params.dropLast },
    metadata fun m => { m with kernargBytes := m.kernargBytes + 1 },
    metadata fun m => { m with kernargAlign := 2 * m.kernargAlign },
    metadata fun m => { m with groupBytes := m.groupBytes + 1 },
    metadata fun m => { m with privateBytes := m.privateBytes + 1 },
    metadata fun m => { m with waveSize := 32 }, metadata fun m => { m with sgprs := m.sgprs + 1 },
    metadata fun m => { m with vgprs := m.vgprs + 1 }, metadata fun m => { m with agprs := none },
    metadata fun m => { m with maxWorkgroup := m.maxWorkgroup + 1 },
    metadata fun m => { m with workgroup := some (1, 1, 1) },
    metadata fun m => { m with dynamicStack := !m.dynamicStack },
    metadata fun m => { m with uniform := !m.uniform }]

/-- No reader with one of these mistakes meets the statement. -/
def WrongReadersExpected : Prop :=
  ∀ change ∈ wrongKernels, ¬ReadsKernels fun file name => (file.kernel name).map change

/-- Each file has one kernel, so `WrongNamesExpected` speaks about all of them. -/
def KernelNamesExpected : Prop :=
  capturedPlaces.map (·.file.kernelNames) = [.ok ["attn_fwd"], .ok ["_bwd_preprocess"],
    .ok ["bwd_kernel_fused_noncausal"], .ok ["attn_fwd"], .ok ["_bwd_preprocess"],
    .ok ["bwd_kernel_fused_noncausal"]]

end AMDGPU.Frontend
