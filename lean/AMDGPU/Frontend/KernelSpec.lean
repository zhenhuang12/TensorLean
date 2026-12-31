import AMDGPU.Frontend.DescriptorSpec

/-!
Expected contents of `file.kernel name`, the counterpart of `Frontend/Kernel.lean`, which reads a PTX
entry with its parameters and directives. Everything a launch needs comes from the bytes of the file,
and symbols, descriptor and metadata agree. The values of the captured kernels are those
`llvm-readelf --notes` and `--dyn-syms` print. No proofs are imported.
-/

namespace AMDGPU.Frontend

/-- What a certificate about `file.kernel name` is about: the words are bytes of the file, the
descriptor is decoded from its 64 bytes, and the metadata is that of the same kernel. -/
def KernelExpected : Prop :=
  ∀ (file : File) (name : String) (k : Kernel), file.kernel name = .ok k →
    k.name = name ∧ file.target = .ok k.id ∧ k.address % 256 = 0 ∧
    k.offset + 4 * k.words.length ≤ file.size ∧
    (∀ i < k.words.length, k.words[i]? = some (file.field (k.offset + 4 * i) 4)) ∧
    (∃ start, start + 64 ≤ file.size ∧
      Descriptor.decode start (file.field start 64) = .ok k.descriptor) ∧
    k.metadata.symbol = name ++ ".kd" ∧
    k.descriptor.groupBytes = k.metadata.groupBytes ∧
    k.descriptor.privateBytes = k.metadata.privateBytes ∧
    k.descriptor.kernargBytes = k.metadata.kernargBytes ∧ k.metadata.waveSize = 64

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
first argument. Then the descriptor, and the entry of the kernel's symbol in `.dynsym`. -/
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

def capturedPlaces : List Places :=
  [⟨Captures.attnFwd950, 566, 929, 2396, 2357, 2415, 605, 612, 2624, 2440⟩,
    ⟨Captures.bwdPreprocess950, 566, 797, 1585, 1546, 1604, 603, 610, 1792, 1632⟩,
    ⟨Captures.bwdNoncausal950, 566, 799, 3014, 2975, 3033, 605, 612, 3264, 3064⟩,
    ⟨Captures.attnFwd942, 566, 929, 2398, 2359, 2417, 605, 612, 2624, 2448⟩,
    ⟨Captures.bwdPreprocess942, 566, 797, 1585, 1546, 1604, 603, 610, 1792, 1632⟩,
    ⟨Captures.bwdNoncausal942, 567, 800, 3015, 2976, 3034, 606, 613, 3264, 3064⟩]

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
    editMessage p.file (p.descriptor + 8) 0x60 = some
      s!"byte {p.descriptor + 8}: kernarg segment size is 96 in the descriptor and {
        p.file.field (p.descriptor + 8) 1} in the metadata" ∧
    errorOf (p.file.kernel "other") = some "no symbol other"

/-- The same for edits whose message names the kernel or the target. -/
def WrongNamesExpected : Prop :=
  ∀ p ∈ capturedPlaces, ∀ name ∈ (p.file.kernelNames.toOption.getD []),
    editMessage p.file (p.descriptor + 17) 0 =
      some s!"byte {p.descriptor + 16}: the descriptor does not enter at symbol {name}" ∧
    errorOf ((p.file.patch (p.symbol + 4) 1 0x11).kernel name) =
      some s!"symbol {name}: kind or binding" ∧
    editMessage p.file p.target 0x30 = some (if p.file.field 48 1 = 0x4f then
      "byte 532: amdhsa.target is amdgcn-amd-amdhsa--gfx900, e_flags say amdgcn-amd-amdhsa--gfx950"
    else
      "byte 532: amdhsa.target is amdgcn-amd-amdhsa--gfx902, e_flags say amdgcn-amd-amdhsa--gfx942")

/-- Each file has one kernel, so `WrongNamesExpected` speaks about all of them. -/
def KernelNamesExpected : Prop :=
  capturedPlaces.map (·.file.kernelNames) = [.ok ["attn_fwd"], .ok ["_bwd_preprocess"],
    .ok ["bwd_kernel_fused_noncausal"], .ok ["attn_fwd"], .ok ["_bwd_preprocess"],
    .ok ["bwd_kernel_fused_noncausal"]]

end AMDGPU.Frontend
