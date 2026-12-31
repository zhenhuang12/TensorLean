import AMDGPU.Lowering.Binding
import AMDGPU.Semantics.Machine

/-!
An AMDGPU dispatch and the machine state it starts from: the kernarg segment, the registers the
hardware initializes, and global memory. The register order is the "SGPR Register Set Up Order" and
the "Packed Work-Item ID Method" of LLVM's AMDGPUUsage, which apply to gfx942 and gfx950. Both have
architected flat scratch, so no private segment buffer or flat scratch init is passed.

Every register the ABI does not initialize is unconstrained, as is LDS.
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

/-- Implicit arguments the runtime writes to the kernarg segment, by `.value_kind`. -/
inductive HiddenArg where
  | blockCount (axis : Axis)
  | groupSize (axis : Axis)
  | remainder (axis : Axis)

/-- The kernel descriptor's fields that decide the initial registers, and the segment sizes. -/
structure Abi where
  userSgprCount : Nat
  dispatchPtr : Bool := false
  queuePtr : Bool := false
  kernargPtr : Bool := true
  dispatchId : Bool := false
  privateSegmentSize : Option Word := none
  /-- in 32-bit words -/
  preloadLength : Nat := 0
  preloadOffset : Nat := 0
  groupIdX : Bool := true
  groupIdY : Bool := true
  groupIdZ : Bool := true
  /-- `enable_vgpr_workitem_id`: 0 passes x, 1 also y, 2 also z -/
  workItemId : Fin 3 := 0
  kernargBytes : Nat
  ldsBytes : Nat := 0
  hidden : List (HiddenArg × Nat) := []

def halves (value : BitVec 64) : List Word := [value.extractLsb' 0 32, value.extractLsb' 32 32]

namespace Abi

variable (abi : Abi) (L : Dispatch)

/-- The user SGPRs, from SGPR 0. -/
def userWords : List Word :=
  (if abi.dispatchPtr then halves L.dispatchPtr else []) ++
  (if abi.queuePtr then halves L.queuePtr else []) ++
  (if abi.kernargPtr then halves (BitVec.ofNat 64 L.kernargBase) else []) ++
  (if abi.dispatchId then halves L.dispatchId else []) ++
  abi.privateSegmentSize.toList ++
  (List.range abi.preloadLength).map fun k => L.kernarg.read (4 * (abi.preloadOffset + k))

/-- The workgroup id SGPRs, which follow the user SGPRs. -/
def groupWords (x y z : Nat) : List Word :=
  (if abi.groupIdX then [BitVec.ofNat 32 x] else []) ++
  (if abi.groupIdY then [BitVec.ofNat 32 y] else []) ++
  (if abi.groupIdZ then [BitVec.ofNat 32 z] else [])

/-- VGPR 0 of the work-item at `(x, y, z)` in its workgroup. -/
def workItemWord (x y z : Nat) : Word :=
  BitVec.ofNat 32 (x + (if 0 < abi.workItemId.val then 2 ^ 10 * y else 0) +
    if 1 < abi.workItemId.val then 2 ^ 20 * z else 0)

/-- The first instruction, in 32-bit words, of a kernel whose entry is at `entry`. Firmware that
preloads kernel arguments skips the 256 bytes that load them for other firmware. -/
def firstPc (entry : Nat) : Nat := if abi.preloadLength = 0 then entry else entry + 64

end Abi

namespace Dispatch

variable (L : Dispatch)

abbrev Group := Fin L.groups.x × Fin L.groups.y × Fin L.groups.z

/-- Waves of 64 lanes per workgroup. The last one may be partial. -/
def waves : Nat := (L.groupSize.size + 63) / 64

/-- The work-item in lane `lane` of wave `wave`, x fastest. The LLVM ABI gives each lane its id but
not this numbering, which the SPI hardware applies and cross-lane operations depend on. -/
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
  userSgprs : (abi.userWords L).length = abi.userSgprCount ∧ abi.userSgprCount ≤ 16
  aligned : L.kernargBase % 16 = 0
  addressable : L.kernargBase + abi.kernargBytes ≤ 2 ^ 64
  preload : 4 * (abi.preloadOffset + abi.preloadLength) ≤ abi.kernargBytes
  hidden : ∀ entry ∈ abi.hidden,
    let size := match entry.1 with | .blockCount _ => 4 | _ => 2
    entry.2 + size ≤ abi.kernargBytes ∧ L.kernargNat entry.2 size = L.hiddenValue entry.1

/-- Global memory holds the kernarg segment. -/
def KernargIn (abi : Abi) (memory : Memory) : Prop :=
  ∀ k < abi.kernargBytes, memory (L.kernargBase + k) = L.kernarg k

/-- A wave as the hardware launches it. -/
structure WaveStarts (abi : Abi) (entry : Nat) (group : L.Group) (index : Nat) (wave : Wave) :
    Prop where
  fresh : wave.pc = abi.firstPc entry ∧ wave.status = .running ∧ wave.vm = [] ∧ wave.lgkm = []
  user : ∀ k word, (abi.userWords L)[k]? = some word → wave.regs.sgpr k = word
  group : ∀ k word, (abi.groupWords group.1 group.2.1 group.2.2)[k]? = some word →
    wave.regs.sgpr (abi.userSgprCount + k) = word
  exec : ∀ lane : Fin 64, wave.regs.exec[lane] = decide (workItem index lane < L.groupSize.size)
  item : ∀ lane : Fin 64, workItem index lane < L.groupSize.size →
    (wave.regs.vgpr 0)[lane] =
      let item := workItem index lane
      abi.workItemWord (L.itemX item) (L.itemY item) (L.itemZ item)

/-- The machine at launch, from global memory `memory`. -/
structure Starts (abi : Abi) (entry : Nat) (memory : Memory) (start : Machine L.Group L.waves) :
    Prop where
  global : start.global = memory
  wave : ∀ group (index : Fin L.waves), L.WaveStarts abi entry group index (start.wave group index)

end Dispatch

end AMDGPU.Lowering
