import AMDGPU.Frontend.CodeObject
import AMDGPU.Frontend.Decode
import AMDGPU.Frontend.Launch

/-!
Every register a program names is allocated. The hardware replaces a register outside the allocation
by register 0 or drops the write (CDNA3 and CDNA4 ISA, section 3.6.1), and the semantics have no such
rule, so a program that names one is rejected with its word.
-/

namespace AMDGPU.Frontend

open Launch (Allocation)

/-- A decoded program: one entry for each word, as `Decode.codeInMode` returns it. -/
abbrev Table := List (Option (Instr × Nat))

/-- `VCC`, `M0` and `EXEC`, which every wave has. -/
def isSpecial (r : SReg) : Bool := [vccReg, vccReg + 1, m0Reg, execReg, execReg + 1].contains r

def hasScalar (a : Allocation) (r : SReg) : Bool := isSpecial r || a.hasSgpr r

/-- `Instr` numbers accumulation registers from `accReg` and words of the private segment from
`scratchReg`. -/
def hasVector (a : Allocation) (privateBytes : Nat) (r : VReg) : Bool :=
  if r < accReg then a.hasVgpr r
  else if r < scratchReg then a.hasAgpr (r - accReg)
  else decide (4 * (r - scratchReg + 1) ≤ privateBytes)

def vectorName (r : VReg) : String :=
  if r < accReg then s!"v{r}" else if r < scratchReg then s!"a{r - accReg}"
  else s!"private word {r - scratchReg}"

/-- Check the registers of each instruction. The table has `size` words, so the words that are left
give the word of a problem. -/
def checkRegisters (a : Allocation) (privateBytes size : Nat) : Table → Result Unit
  | [] => .ok ()
  | none :: rest => checkRegisters a privateBytes size rest
  | some (instr, _) :: rest =>
    match instr.sregs.find? (!hasScalar a ·), instr.vregs.find? (!hasVector a privateBytes ·) with
    | some r, _ => .error s!"word {size - (rest.length + 1)}: s{r} is not among the {a.sgprs} \
        allocated SGPRs, {Launch.specialSgprs} of them special"
    | none, some r => .error s!"word {size - (rest.length + 1)}: {vectorName r} is not allocated \
        ({a.vgprs} VGPRs, ACCUM_OFFSET {a.accumOffset}, {privateBytes} private bytes)"
    | none, none => checkRegisters a privateBytes size rest

/-- The registers an instruction names exist. -/
def Allocated (a : Allocation) (privateBytes : Nat) (instr : Instr) : Prop :=
  (∀ r ∈ instr.sregs, hasScalar a r = true) ∧ ∀ r ∈ instr.vregs, hasVector a privateBytes r = true

theorem allocated_of_checkRegisters {a : Allocation} {privateBytes size : Nat} :
    ∀ {table : Table}, checkRegisters a privateBytes size table = .ok () →
      ∀ instr size, some (instr, size) ∈ table → Allocated a privateBytes instr := by
  intro table
  induction table with
  | nil => simp
  | cons entry rest ih =>
    intro checked instr size member
    match entry with
    | none => exact ih checked instr size (by simpa using member)
    | some (first, _) =>
      simp only [checkRegisters] at checked
      split at checked
      · cases checked
      · cases checked
      · rename_i scalar vector
        rcases List.mem_cons.1 member with same | member
        · cases same
          simp only [List.find?_eq_none, Bool.not_eq_true', Bool.not_eq_false] at scalar vector
          exact ⟨scalar, vector⟩
        · exact ih checked instr size member

end AMDGPU.Frontend
