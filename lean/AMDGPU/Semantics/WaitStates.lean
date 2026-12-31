import AMDGPU.Semantics.Instr

/-!
Dependencies the hardware does not check (CDNA3 and CDNA4 ISA, section 4.5, table 11), for the
instructions modeled here. A program that breaks one may read a stale register, so its execution
is outside the machine model and the check must hold before the model applies.
-/

namespace AMDGPU.Instr

/-- VGPRs written by a vector ALU instruction. -/
def valuWrites : Instr → List VReg
  | .vop1 _ dst _ | .vop2 _ dst _ _ | .vop3 _ dst _ _ _ | .vcndmask dst _ _ _ | .movDpp dst _ _ =>
    [dst]
  | .pk2 _ dst _ _ | .pkFma dst _ _ _ => [dst, dst + 1]
  | _ => []

/-- Scalar registers written by a vector ALU instruction. -/
def valuScalarWrites : Instr → List SReg
  | .readfirstlane dst _ => [dst]
  | .vcmpGtI32 dst _ _ => [dst, dst + 1]
  | _ => []

/-- Scalar registers a vector ALU instruction reads as an operand, excluding a mask. -/
def valuConstants : Instr → List SReg
  | .vop1 _ _ a => scalarRegs a
  | .vop2 _ _ a b | .vcmpGtI32 _ a b | .vcndmask _ a b _ => scalarRegs a ++ scalarRegs b
  | .vop3 _ _ a b c => scalarRegs a ++ scalarRegs b ++ scalarRegs c
  | _ => []

def vmemScalars : Instr → List SReg
  | .bufferLoad _ _ _ resource _ | .bufferStore _ _ resource _ =>
    [resource, resource + 1, resource + 2, resource + 3]
  | _ => []

def meets (a b : List Nat) : Bool := a.any (b.contains ·)

/-- Wait states required between two instructions. -/
def requiredStates (first second : Instr) : Nat :=
  let dpp := match second with
    | .movDpp _ src _ =>
      max (if first.valuWrites.contains src then 2 else 0)
        (if meets first.valuScalarWrites [execReg, execReg + 1] then 5 else 0)
    | _ => 0
  let lane := match second with
    | .readfirstlane _ src => if first.valuWrites.contains src then 1 else 0
    | _ => 0
  let vmem := if meets first.valuScalarWrites second.vmemScalars then 5 else 0
  let constant := if meets first.valuScalarWrites second.valuConstants then 2 else 0
  max (max dpp lane) (max vmem constant)

/-- Wait states an instruction provides to a later one. -/
def providedStates : Instr → Nat
  | .nop states => states
  | _ => 1

/-- No later instruction comes too early after `first`, once `elapsed` wait states have passed. -/
def spacedAfter (first : Instr) : (elapsed : Nat) → List Instr → Bool
  | _, [] => true
  | elapsed, second :: rest =>
    decide (first.requiredStates second ≤ elapsed) &&
      (decide (5 ≤ elapsed) || spacedAfter first (elapsed + second.providedStates) rest)

/-- Every required wait state is present along an executed sequence. -/
def wellSpaced : List Instr → Bool
  | [] => true
  | first :: rest => spacedAfter first 0 rest && wellSpaced rest

/-- A missing `s_nop` before a DPP read is reported. -/
example : wellSpaced [.pk2 .add 2 2 4, .movDpp 4 2 .rowHalfMirror] = false := rfl
example : wellSpaced [.pk2 .add 2 2 4, .nop 2, .movDpp 4 2 .rowHalfMirror] = true := rfl

end AMDGPU.Instr
