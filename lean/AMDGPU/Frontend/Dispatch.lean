import AMDGPU.Semantics.Machine

/-!
The state every wave starts in, from the kernel descriptor and the AMDHSA ABI (LLVM AMDGPU usage,
"Kernel Descriptor", "Initial Kernel Execution State" and "Preloaded Kernel Arguments"). Registers
the ABI leaves unspecified stay arbitrary.
-/

namespace AMDGPU.Dispatch

/-- Where the packet processor puts the launch values. -/
structure Layout where
  /-- First SGPR of the kernarg segment pointer. -/
  kernarg : SReg
  /-- First SGPR that receives preloaded kernarg dwords. -/
  preload : SReg
  preloadCount : Nat
  /-- First preloaded dword of the kernarg segment. -/
  preloadOffset : Nat
  /-- SGPR of the workgroup id in dimension x. The ids of y and z follow. -/
  group : SReg
  deriving DecidableEq, Repr

def require (condition : Bool) (message : String) : Except String Unit :=
  if condition then .ok () else .error message

/-- Bits `low` to `low + width - 1`. -/
def field (word low width : Nat) : Nat := word >>> low % 2 ^ width

/-- Read a kernel descriptor given as sixteen little-endian words. Only descriptors are accepted
that enable the kernarg pointer as the first user SGPR, all three workgroup ids and one work-item
id, and that select the float mode of `AMDGPU.Semantics.Float32`. -/
def layout (descriptor : List Nat) : Except String Layout :=
  match descriptor with
  | [_, private_, _, 0, _, _, 0, 0, 0, 0, 0, rsrc3, rsrc1, rsrc2, properties, 0] => do
    require (private_ == 0) "private segment"
    require (field rsrc3 16 1 == 0) "TG_SPLIT forbids LDS and barriers"
    require (field rsrc1 12 2 == 0) "FLOAT_ROUND_MODE_32"
    require (field rsrc1 16 2 == 3) "FLOAT_DENORM_MODE_32"
    require (field properties 0 16 == 8) "user SGPRs other than the kernarg pointer"
    let count := field properties 16 7
    require (field rsrc2 1 5 == 2 + count) "USER_SGPR_COUNT"
    require (field rsrc2 0 1 == 0) "ENABLE_PRIVATE_SEGMENT"
    require (field rsrc2 7 3 == 7) "workgroup ids"
    require (field rsrc2 11 2 == 0) "ENABLE_VGPR_WORKITEM_ID"
    return { kernarg := 0, preload := 2, preloadCount := count
             preloadOffset := field properties 23 9, group := 2 + count }
  | _ => .error "reserved descriptor words"

/-- Whether the packet processor supports kernarg preloading. -/
inductive Firmware
  /-- Enters at the kernel symbol, where a prologue loads the arguments. -/
  | plain
  /-- Preloads the arguments and skips the 256-byte prologue. -/
  | preloading
  deriving DecidableEq, Repr

/-- Program counter of the first instruction, in words from the kernel symbol. -/
def Firmware.entry : Firmware → Nat
  | .plain => 0
  | .preloading => 64

/-- Number of workgroups in each dimension. -/
structure Grid where
  x : Nat
  y : Nat
  z : Nat

abbrev Grid.Group (grid : Grid) := Fin grid.x × Fin grid.y × Fin grid.z

/-- Wave `i` of workgroup `g` before its first instruction. Workgroups have size
`(64 * waves, 1, 1)`, so `v0` holds the x id alone and wave `i` runs work-items `64 * i` to
`64 * i + 63`. -/
structure WaveStart (layout : Layout) (firmware : Firmware) (kernarg : BitVec 64)
    (memory : Memory) {grid : Grid} {waves : Nat} (g : grid.Group) (i : Fin waves) (w : Wave) :
    Prop where
  pc : w.pc = firmware.entry
  running : w.status = .running
  idle : w.vm = [] ∧ w.lgkm = []
  exec : w.regs.pair execReg = BitVec.allOnes 64
  kernarg_pointer : w.regs.pair layout.kernarg = kernarg
  /-- Without preloading these registers are unspecified. -/
  preloaded : firmware = .preloading → ∀ k < layout.preloadCount,
    w.regs.sgpr (layout.preload + k) =
      memory.read (kernarg.toNat + 4 * (layout.preloadOffset + k))
  group_x : w.regs.sgpr layout.group = BitVec.ofNat 32 g.1
  group_y : w.regs.sgpr (layout.group + 1) = BitVec.ofNat 32 g.2.1
  group_z : w.regs.sgpr (layout.group + 2) = BitVec.ofNat 32 g.2.2
  workitem : ∀ lane : Fin 64, (w.regs.vgpr 0)[lane] = BitVec.ofNat 32 (64 * i + lane)

/-- A machine right after the dispatch. Global memory and LDS are arbitrary. -/
def Starts (layout : Layout) (firmware : Firmware) (kernarg : BitVec 64) {grid : Grid}
    {waves : Nat} (start : Machine grid.Group waves) : Prop :=
  ∀ g i, WaveStart layout firmware kernarg start.global g i (start.wave g i)

end AMDGPU.Dispatch
