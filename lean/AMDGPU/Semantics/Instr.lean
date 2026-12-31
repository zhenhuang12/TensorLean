import AMDGPU.Semantics.Float32

/-!
Decoded instructions of the CDNA wave64 targets. Scalar registers use the operand numbering of
the ISA, so `VCC` is 106 and 107 and `EXEC` is 126 and 127. Encoded modifiers that an instruction
here does not carry are rejected by the decoder.
-/

namespace AMDGPU

abbrev SReg := Nat
abbrev VReg := Nat

def vccReg : SReg := 106
def execReg : SReg := 126

inductive SSrc where
  | reg (index : SReg)
  | lit (value : Word)
  deriving DecidableEq, Repr

/-- A 64-bit scalar operand. A literal is extended as the instruction specifies. -/
inductive SSrc64 where
  | reg (low : SReg)
  | lit (value : BitVec 64)
  deriving DecidableEq, Repr

inductive VSrc where
  | vgpr (index : VReg)
  | scalar (source : SSrc)
  deriving DecidableEq, Repr

inductive SOp2 | addI32 | mulI32 | andB32 | lshlB32 | lshrB32
  deriving DecidableEq, Repr

inductive VOp1 | mov | bfrev
  deriving DecidableEq, Repr

inductive VOp2 | and | or | lshlrev | lshrrev | addU32 | mulLoU32
  deriving DecidableEq, Repr

inductive VOp3 | addLshl | add3
  deriving DecidableEq, Repr

inductive PkOp2 | add | mul
  deriving DecidableEq, Repr

/-- DPP lane selections. Rows have 16 lanes. -/
inductive Dpp where
  | quadPerm (s0 s1 s2 s3 : Fin 4)
  | rowRor (count : Fin 16)
  | rowHalfMirror
  deriving DecidableEq, Repr

inductive Instr where
  /-- Idle for `states` wait states. -/
  | nop (states : Nat)
  | branch (offset : Int)
  | endpgm
  | barrier
  /-- Wait until at most `vm` vector-memory operations are outstanding, and with `lgkm` until every
  LDS and scalar-memory operation is complete. Partial `lgkm` waits are not decoded, because a
  scalar load may count twice. -/
  | waitcnt (vm : Option Nat) (lgkm : Bool)
  | smov (dst : SReg) (src : SSrc)
  | smov64 (dst : SReg) (src : SSrc64)
  | sop2 (op : SOp2) (dst : SReg) (a b : SSrc)
  | sand64 (dst : SReg) (a b : SSrc64)
  | scselect64 (dst : SReg) (a b : SSrc64)
  | scmpEqU32 (a b : SSrc)
  | sload (count : Nat) (dst base : SReg) (offset : Nat)
  | readfirstlane (dst : SReg) (src : VReg)
  | vop1 (op : VOp1) (dst : VReg) (a : VSrc)
  | vop2 (op : VOp2) (dst : VReg) (a b : VSrc)
  | vop3 (op : VOp3) (dst : VReg) (a b c : VSrc)
  | vcmpGtI32 (dst : SReg) (a b : VSrc)
  | vcndmask (dst : VReg) (a b : VSrc) (mask : SReg)
  | movDpp (dst src : VReg) (select : Dpp)
  /-- Packed operations take consecutive registers. -/
  | pk2 (op : PkOp2) (dst a b : VReg)
  | pkFma (dst a b c : VReg)
  | bufferLoad (count : Nat) (dst addr : VReg) (resource : SReg) (offset : Nat)
  | bufferStore (src addr : VReg) (resource : SReg) (offset : Nat)
  | dsWrite64 (addr data : VReg) (offset : Nat)
  | dsRead32 (dst addr : VReg) (offset : Nat)
  deriving DecidableEq, Repr

namespace Instr

def srcRegs : VSrc → List VReg
  | .vgpr index => [index]
  | .scalar _ => []

def scalarRegs : VSrc → List SReg
  | .scalar (.reg index) => [index]
  | _ => []

def ssrcRegs : SSrc → List SReg
  | .reg index => [index]
  | .lit _ => []

def ssrc64Regs : SSrc64 → List SReg
  | .reg low => [low, low + 1]
  | .lit _ => []

/-- Vector registers an instruction reads or writes. -/
def vregs : Instr → List VReg
  | .readfirstlane _ src => [src]
  | .vop1 _ dst a => dst :: srcRegs a
  | .vop2 _ dst a b => dst :: (srcRegs a ++ srcRegs b)
  | .vop3 _ dst a b c => dst :: (srcRegs a ++ srcRegs b ++ srcRegs c)
  | .vcmpGtI32 _ a b => srcRegs a ++ srcRegs b
  | .vcndmask dst a b _ => dst :: (srcRegs a ++ srcRegs b)
  | .movDpp dst src _ => [dst, src]
  | .pk2 _ dst a b => [dst, dst + 1, a, a + 1, b, b + 1]
  | .pkFma dst a b c => [dst, dst + 1, a, a + 1, b, b + 1, c, c + 1]
  | .bufferLoad count dst addr _ _ => addr :: (List.range count).map (dst + ·)
  | .bufferStore src addr _ _ => [src, addr]
  | .dsWrite64 addr data _ => [addr, data, data + 1]
  | .dsRead32 dst addr _ => [dst, addr]
  | _ => []

/-- Scalar registers an instruction reads or writes, including `EXEC` of vector instructions. -/
def sregs : Instr → List SReg
  | .smov dst src => dst :: ssrcRegs src
  | .smov64 dst src => dst :: (dst + 1) :: ssrc64Regs src
  | .sop2 _ dst a b => dst :: (ssrcRegs a ++ ssrcRegs b)
  | .sand64 dst a b | .scselect64 dst a b => dst :: (dst + 1) :: (ssrc64Regs a ++ ssrc64Regs b)
  | .scmpEqU32 a b => ssrcRegs a ++ ssrcRegs b
  | .sload count dst base _ => base :: (base + 1) :: (List.range count).map (dst + ·)
  | .readfirstlane dst _ => [dst, execReg, execReg + 1]
  | .vop1 _ _ a => execReg :: (execReg + 1) :: scalarRegs a
  | .vop2 _ _ a b => execReg :: (execReg + 1) :: (scalarRegs a ++ scalarRegs b)
  | .vop3 _ _ a b c => execReg :: (execReg + 1) :: (scalarRegs a ++ scalarRegs b ++ scalarRegs c)
  | .vcmpGtI32 dst a b =>
    dst :: (dst + 1) :: execReg :: (execReg + 1) :: (scalarRegs a ++ scalarRegs b)
  | .vcndmask _ a b mask =>
    mask :: (mask + 1) :: execReg :: (execReg + 1) :: (scalarRegs a ++ scalarRegs b)
  | .movDpp .. | .pk2 .. | .pkFma .. | .dsWrite64 .. | .dsRead32 .. => [execReg, execReg + 1]
  | .bufferLoad _ _ _ resource _ | .bufferStore _ _ resource _ =>
    [resource, resource + 1, resource + 2, resource + 3, execReg, execReg + 1]
  | .nop _ | .branch _ | .endpgm | .barrier | .waitcnt .. => []

end Instr

end AMDGPU
