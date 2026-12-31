import AMDGPU.Semantics.MachineRun

/-!
The state in which a dispatch starts, from the LLVM AMDGPU usage guide, "Initial Kernel Execution
State" and "Preloaded Kernel Arguments", for targets with packed work-item IDs. The user SGPRs are
the kernarg segment pointer, the dispatch ID if the descriptor enables it, and preloaded arguments, in
this order. Kernels that enable others, workgroup info or a private segment are outside this definition.
`AMDGPU.Lowering.Launch` covers a private segment.
-/

namespace AMDGPU

/-- A position or an extent in three dimensions. -/
structure Dim3 where
  x : Nat
  y : Nat
  z : Nat
  deriving DecidableEq, Repr

namespace Dim3

def size (extent : Dim3) : Nat := extent.x * extent.y * extent.z

/-- The position with a flat index, `x` fastest. -/
def position (extent : Dim3) (index : Nat) : Dim3 :=
  ⟨index % extent.x, index / extent.x % extent.y, index / (extent.x * extent.y)⟩

def Inside (extent position : Dim3) : Prop :=
  position.x < extent.x ∧ position.y < extent.y ∧ position.z < extent.z

def index (extent position : Dim3) : Nat :=
  position.x + extent.x * (position.y + extent.y * position.z)

end Dim3

structure Dispatch where
  /-- Workgroups in each dimension. HIP launches only whole workgroups. -/
  grid : Dim3
  /-- Work-items of a workgroup in each dimension. -/
  workgroup : Dim3
  /-- Address of the kernarg segment. -/
  kernarg : BitVec 64
  /-- The dispatch ID, if the descriptor enables its two user SGPRs. -/
  dispatchId : Option (BitVec 64) := none
  /-- User SGPRs the descriptor reserves for preloaded arguments, and their first word. -/
  preloadWords : Nat
  preloadOffset : Nat
  /-- Whether the firmware preloads. It then skips the 256 bytes of code that load the same words. -/
  preloads : Bool
  /-- Dimensions beyond `x` whose work-item IDs are initialized. -/
  itemDims : Nat
  memory : Memory

namespace Dispatch

variable (d : Dispatch)

abbrev Group := Fin d.grid.size

def waves : Nat := (d.workgroup.size + 63) / 64

/-- The flat index of a lane's work-item in its workgroup. -/
def item (i : Fin d.waves) (lane : Fin 64) : Nat := 64 * i + lane

def Active (i : Fin d.waves) (lane : Fin 64) : Prop := d.item i lane < d.workgroup.size

instance (i : Fin d.waves) (lane : Fin 64) : Decidable (d.Active i lane) := Nat.decLt _ _

/-- `VGPR0` of a work-item. -/
def packedId (position : Dim3) : Word :=
  BitVec.ofNat 32 (position.x + (if 0 < d.itemDims then position.y else 0) * 2 ^ 10 +
    (if 1 < d.itemDims then position.z else 0) * 2 ^ 20)

def execMask (i : Fin d.waves) : BitVec 64 := BitVec.ofFnLE fun lane => decide (d.Active i lane)

/-- The first user SGPR for preloaded arguments. -/
def preloadStart : Nat := if d.dispatchId.isSome then 4 else 2

/-- The number of user SGPRs. The workgroup IDs follow them. -/
def userCount : Nat := d.preloadStart + d.preloadWords

/-- `rest` holds what the dispatch leaves unspecified. -/
def regs (rest : Regs) (g : d.Group) (i : Fin d.waves) : Regs where
  sgpr := fun (index : Nat) =>
    let position := d.grid.position g
    let ids := d.userCount
    if index = 0 then d.kernarg.extractLsb' 0 32
    else if index = 1 then d.kernarg.extractLsb' 32 32
    else if index < d.preloadStart then
      (d.dispatchId.getD 0).extractLsb' (32 * (index - 2)) 32
    else if index < ids then
      if d.preloads then
        d.memory.read (d.kernarg.toNat + 4 * (d.preloadOffset + (index - d.preloadStart)))
      else rest.sgpr index
    else if index = ids then BitVec.ofNat 32 position.x
    else if index = ids + 1 then BitVec.ofNat 32 position.y
    else if index = ids + 2 then BitVec.ofNat 32 position.z
    else if index = execReg then (d.execMask i).extractLsb' 0 32
    else if index = execReg + 1 then (d.execMask i).extractLsb' 32 32
    else rest.sgpr index
  vgpr := fun (index : Nat) =>
    if index = 0 then Vector.ofFn fun lane =>
      if d.Active i lane then d.packedId (d.workgroup.position (d.item i lane))
      else (rest.vgpr 0)[lane]
    else rest.vgpr index
  scc := rest.scc

/-- The machine as launched. LDS and the other registers hold arbitrary values. -/
def start (rest : d.Group → Fin d.waves → Regs) (lds : d.Group → Memory) :
    Machine d.Group d.waves where
  global := d.memory
  lds := lds
  wave g i := { regs := d.regs (rest g i) g i, pc := if d.preloads then 64 else 0 }

/-- Limits of the ABI. User SGPRs number at most 16, and IDs have ten bits. -/
structure Supported : Prop where
  user : d.userCount ≤ 16
  preload : d.preloads = true → 0 < d.preloadWords
  grid : d.grid.x ≤ 2 ^ 32 ∧ d.grid.y ≤ 2 ^ 32 ∧ d.grid.z ≤ 2 ^ 32
  workgroup : d.workgroup.x ≤ 1024 ∧ d.workgroup.y ≤ 1024 ∧ d.workgroup.z ≤ 1024

end Dispatch

end AMDGPU
