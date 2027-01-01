import AMDGPU.Frontend.Mode
import AMDGPU.Lowering.Binding
import AMDGPU.Semantics.Machine

/-!
An AMDGPU dispatch and the machine state it starts from: the kernarg segment, the registers the
hardware initializes, and global memory. The register order is the "SGPR Register Set Up Order" and
the "Packed Work-Item ID Method" of LLVM's AMDGPUUsage, which apply to gfx942 and gfx950. Both have
architected flat scratch, so no private segment buffer or flat scratch init is passed. If the descriptor
sets `ENABLE_PRIVATE_SEGMENT`, `FLAT_SCRATCH` starts as "the 64-bit address of the base of scratch backing
memory [...] plus the value of the wave's Scratch Wavefront Offset" (AMDGPUUsage, "Flat Scratch"). The
instructions address the words of a lane relative to it, and the wave has them as vector registers from
`scratchReg` on. They start with any value.

`Dispatch.Starts` defines the launch states. Specifications and certificates use it, and the state
that `AMDGPU.Dispatch.start` builds in `Semantics/MachineLaunch` is one of them (`MachineStartShared`).
Every register the ABI does not initialize is unconstrained, as is LDS.

Trusted assumption, `Dispatch.workItem`: lane `lane` of wave `wave` runs the work-item with flattened
id `64 * wave + lane`, x fastest. AMDGPUUsage ("work-item id in X dimension of work-group for
wavefront lane") and the CDNA manuals (section 3.13) say that `v0` holds the ids of a lane's
work-item. Neither says which work-item a lane runs, and no other source is cited here.

Trusted assumption, the private segment: the backing memory of a wave belongs to no other wave and to no
buffer of the program while it runs. The runtime allocates it. So global stores do not change private words.
-/

namespace AMDGPU.Lowering

structure Extent where
  x : Nat
  y : Nat
  z : Nat
  deriving DecidableEq, Repr

def Extent.size (extent : Extent) : Nat := extent.x * extent.y * extent.z

def Extent.along (extent : Extent) : Axis → Nat
  | .x => extent.x
  | .y => extent.y
  | .z => extent.z

structure Dispatch where
  /-- the number of workgroups -/
  groups : Extent
  /-- the work-items of each workgroup. Partial workgroups are not modelled. -/
  groupSize : Extent
  kernargBase : Nat
  /-- the bytes of the kernarg segment, by offset -/
  kernarg : Memory
  dispatchPtr : BitVec 64 := 0
  queuePtr : BitVec 64 := 0
  dispatchId : BitVec 64 := 0
  /-- `FLAT_SCRATCH` of each wave of the workgroup at `(x, y, z)`, which the runtime and the hardware choose -/
  scratchBase : Nat → Nat → Nat → Nat → BitVec 64 := fun _ _ _ _ => 0

/-- Implicit arguments the runtime writes to the kernarg segment, by `.value_kind`. -/
inductive HiddenArg where
  | blockCount (axis : Axis)
  | groupSize (axis : Axis)
  | remainder (axis : Axis)

/-- Whether the packet processor's firmware preloads kernel arguments into user SGPRs. -/
inductive Firmware
  /-- Enters at the kernel symbol, where the first 256 bytes of code load the arguments. -/
  | plain
  /-- Preloads the arguments and skips those 256 bytes. -/
  | preloading
  deriving DecidableEq, Repr

/-- The kernel descriptor's fields that decide the initial registers, and the segments' sizes and
alignment. -/
structure Abi where
  userSgprCount : Nat
  dispatchPtr : Bool := false
  queuePtr : Bool := false
  kernargPtr : Bool := true
  dispatchId : Bool := false
  privateSegmentSize : Option Word := none
  /-- `PRIVATE_SEGMENT_FIXED_SIZE`: the bytes of scratch memory of each lane. The file reader checks that the
  program stays inside them (`Frontend.Allocated`). -/
  privateBytes : Nat := 0
  /-- in 32-bit words -/
  preloadLength : Nat := 0
  preloadOffset : Nat := 0
  groupIdX : Bool := true
  groupIdY : Bool := true
  groupIdZ : Bool := true
  /-- `enable_vgpr_workitem_id`: 0 passes x, 1 also y, 2 also z -/
  workItemId : Fin 3 := 0
  kernargBytes : Nat
  /-- `.kernarg_segment_align` of the metadata, "the maximum byte alignment of arguments in the
  kernarg segment". A host that follows `hsa.h` aligns to "the maximum of 16 and the maximum alignment
  of any of the kernel arguments", which is a multiple of it. -/
  kernargAlign : Nat
  /-- `group_segment_size` of the dispatch packet: the descriptor's fixed size and what the host adds -/
  ldsBytes : Nat := 0
  hidden : List (HiddenArg × Nat) := []
  /-- the `MODE` register at the start of a wave, in which `Decode.codeInMode` has to decode the program.
  It has no default, so that an interface cannot leave out the mode of its descriptor. -/
  mode : Decode.Mode

/-- The low half of `FLAT_SCRATCH` (CDNA3 and CDNA4 ISA, table of the scalar operands). -/
def flatScratchReg : SReg := 102

def halves (value : BitVec 64) : List Word := [value.extractLsb' 0 32, value.extractLsb' 32 32]

namespace Abi

variable (abi : Abi) (L : Dispatch)

/-- The user SGPRs that every firmware sets, from SGPR 0. -/
def pointerWords : List Word :=
  (if abi.dispatchPtr then halves L.dispatchPtr else []) ++
  (if abi.queuePtr then halves L.queuePtr else []) ++
  (if abi.kernargPtr then halves (BitVec.ofNat 64 L.kernargBase) else []) ++
  (if abi.dispatchId then halves L.dispatchId else []) ++
  abi.privateSegmentSize.toList

/-- The words of the kernarg segment that preloading firmware puts in the next user SGPRs. -/
def preloadWords : List Word :=
  (List.range abi.preloadLength).map fun k => L.kernarg.read (4 * (abi.preloadOffset + k))

/-- The user SGPRs with a known value. Without preloading, those reserved for arguments have none. -/
def userWords : Firmware → List Word
  | .plain => abi.pointerWords L
  | .preloading => abi.pointerWords L ++ abi.preloadWords L

/-- The workgroup id SGPRs, which follow the user SGPRs. -/
def groupWords (x y z : Nat) : List Word :=
  (if abi.groupIdX then [BitVec.ofNat 32 x] else []) ++
  (if abi.groupIdY then [BitVec.ofNat 32 y] else []) ++
  (if abi.groupIdZ then [BitVec.ofNat 32 z] else [])

/-- VGPR 0 of the work-item at `(x, y, z)` in its workgroup. -/
def workItemWord (x y z : Nat) : Word :=
  BitVec.ofNat 32 (x + (if 0 < abi.workItemId.val then 2 ^ 10 * y else 0) +
    if 1 < abi.workItemId.val then 2 ^ 20 * z else 0)

/-- The first instruction, in 32-bit words, of a kernel whose symbol is at `entry`. "If the
kernarg_preload_spec_length is non-zero, the CP firmware will append an additional 256 bytes". -/
def firstPc (entry : Nat) : Firmware → Nat
  | .plain => entry
  | .preloading => if abi.preloadLength = 0 then entry else entry + 64

end Abi

namespace Dispatch

variable (L : Dispatch)

abbrev Group := Fin L.groups.x × Fin L.groups.y × Fin L.groups.z

/-- Waves of 64 lanes per workgroup. The last one may be partial. -/
def waves : Nat := (L.groupSize.size + 63) / 64

/-- The flattened id of the work-item in lane `lane` of wave `wave`: the trusted lane numbering. -/
def workItem (wave : Nat) (lane : Fin 64) : Nat := 64 * wave + lane.val

def itemX (item : Nat) : Nat := item % L.groupSize.x
def itemY (item : Nat) : Nat := item / L.groupSize.x % L.groupSize.y
def itemZ (item : Nat) : Nat := item / (L.groupSize.x * L.groupSize.y)

def hiddenValue : HiddenArg → Nat
  | .blockCount axis => L.groups.along axis
  | .groupSize axis => L.groupSize.along axis
  | .remainder _ => 0

/-- The value of `count` bytes of the kernarg segment, little-endian. -/
def kernargNat (offset count : Nat) : Nat :=
  (List.range count).foldr (fun k value => (L.kernarg (offset + k)).toNat + 256 * value) 0

/-- A dispatch the ABI allows: ids fit their registers, the user SGPRs are as many as the
descriptor says, and the kernarg segment is aligned and in the address space. -/
structure Legal (abi : Abi) : Prop where
  groups : ∀ axis, 0 < L.groups.along axis ∧ L.groups.along axis < 2 ^ 32
  groupSize : ∀ axis, 0 < L.groupSize.along axis ∧ L.groupSize.along axis ≤ 1024
  userSgprs : (abi.userWords L .preloading).length = abi.userSgprCount ∧ abi.userSgprCount ≤ 16
  aligned : L.kernargBase % abi.kernargAlign = 0
  addressable : L.kernargBase + abi.kernargBytes ≤ 2 ^ 64
  preload : 4 * (abi.preloadOffset + abi.preloadLength) ≤ abi.kernargBytes
  hidden : ∀ entry ∈ abi.hidden,
    let size := match entry.1 with | .blockCount _ => 4 | _ => 2
    entry.2 + size ≤ abi.kernargBytes ∧ L.kernargNat entry.2 size = L.hiddenValue entry.1

/-- Global memory holds the kernarg segment. -/
def KernargIn (abi : Abi) (memory : Memory) : Prop :=
  ∀ k < abi.kernargBytes, memory (L.kernargBase + k) = L.kernarg k

/-- A wave as the hardware launches it. -/
structure WaveStarts (abi : Abi) (firmware : Firmware) (entry : Nat) (group : L.Group)
    (index : Nat) (wave : Wave) : Prop where
  fresh : wave.pc = abi.firstPc entry firmware ∧ wave.status = .running ∧ wave.vm = [] ∧ wave.lgkm = [] ∧
    wave.flat = []
  user : ∀ k word, (abi.userWords L firmware)[k]? = some word → wave.regs.sgpr k = word
  scratch : 0 < abi.privateBytes →
    wave.regs.pair flatScratchReg = L.scratchBase group.1 group.2.1 group.2.2 index
  group : ∀ k word, (abi.groupWords group.1 group.2.1 group.2.2)[k]? = some word →
    wave.regs.sgpr (abi.userSgprCount + k) = word
  exec : ∀ lane : Fin 64, wave.regs.exec[lane] = decide (workItem index lane < L.groupSize.size)
  item : ∀ lane : Fin 64, workItem index lane < L.groupSize.size →
    (wave.regs.vgpr 0)[lane] =
      let item := workItem index lane
      abi.workItemWord (L.itemX item) (L.itemY item) (L.itemZ item)

/-- The machine at launch, from global memory `memory`. Caches hold no earlier values: "the scalar
and vector caches are invalidated between kernel dispatches by CP" (AMDGPUUsage, memory model
GFX942). -/
structure Starts (abi : Abi) (firmware : Firmware) (entry : Nat) (memory : Memory)
    {waves : Nat} (start : Machine L.Group waves) : Prop where
  count : waves = L.waves
  global : start.global = memory
  coherent : ∀ cache group byte value, ¬start.stale cache group byte value
  wave : ∀ group (index : Fin waves), L.WaveStarts abi firmware entry group index (start.wave group index)

end Dispatch

end AMDGPU.Lowering
