import AMDGPU.Semantics.Machine

/-!
Decoder from the 32-bit words of a code object to instructions, for the encodings that gfx942 and
gfx950 share. Every field is checked. An unknown opcode, operand or modifier is an error that
names the word offset, so no instruction is skipped or approximated.
-/

namespace AMDGPU.Decode

/-- Bits `low` to `low + width - 1`. -/
def field (word : Nat) (low width : Nat) : Nat := word >>> low % 2 ^ width

abbrev Result := Except String

def require (condition : Bool) (message : String) : Result Unit :=
  if condition then .ok () else .error message

/-- A scalar register that instructions here may name: SGPRs, `VCC` and `EXEC`. -/
def isSReg (code : Nat) : Bool := code < 102 || code == 106 || code == 107 || code == 126 || code == 127

/-- Inline integers 0 to 64 and -1 to -16. -/
def inline? (code : Nat) : Option Int :=
  if 128 ≤ code ∧ code ≤ 192 then some (code - 128)
  else if 193 ≤ code ∧ code ≤ 208 then some (192 - code)
  else none

/-- A 32-bit scalar source and whether it takes the literal word. -/
def ssrc (code : Nat) (literal : Option Nat) : Result SSrc :=
  if isSReg code then .ok (.reg code)
  else match inline? code with
    | some value => .ok (.lit (BitVec.ofInt 32 value))
    | none => match code, literal with
      | 255, some value => .ok (.lit (BitVec.ofNat 32 value))
      | _, _ => .error s!"scalar operand {code}"

def ssrc64 (code : Nat) : Result SSrc64 :=
  if isSReg code && isSReg (code + 1) && code % 2 == 0 then .ok (.reg code)
  else match inline? code with
    | some value => .ok (.lit (BitVec.ofInt 64 value))
    | none => .error s!"64-bit scalar operand {code}"

def vsrc (code : Nat) (literal : Option Nat) : Result VSrc :=
  if 256 ≤ code then .ok (.vgpr (code - 256)) else return .scalar (← ssrc code literal)

def vgprOnly (code : Nat) : Result VReg :=
  if 256 ≤ code then .ok (code - 256) else .error s!"operand {code} is not a VGPR"

/-- Vector pairs start at an even register on these targets. -/
def vgprPair (code : Nat) : Result VReg := do
  let index ← vgprOnly code
  require (index % 2 == 0) s!"unaligned VGPR pair v{index}"
  return index

def sdst (code : Nat) : Result SReg := do
  require (isSReg code) s!"scalar destination {code}"
  return code

def sdst64 (code : Nat) : Result SReg := do
  require (isSReg code && isSReg (code + 1) && code % 2 == 0) s!"64-bit scalar destination {code}"
  return code

def sopp (word : Nat) : Result Instr :=
  let imm := field word 0 16
  match field word 16 7 with
  | 0 => do
    require (imm < 16) s!"s_nop {imm}"
    return .nop (imm + 1)
  | 1 => do
    require (imm == 0) s!"s_endpgm {imm}"
    return .endpgm
  | 2 => .ok (.branch (if imm < 2 ^ 15 then imm else imm - 2 ^ 16))
  | 10 => do
    require (imm == 0) s!"s_barrier {imm}"
    return .barrier
  | 12 => do
    let vm := field imm 0 4 + 16 * field imm 14 2
    let lgkm := field imm 8 4
    require (field imm 4 3 == 7) "s_waitcnt with an export count"
    require (field imm 12 2 == 0) "s_waitcnt with reserved bits"
    require (lgkm == 0 || lgkm == 15) s!"s_waitcnt lgkmcnt({lgkm})"
    return .waitcnt (if vm = 63 then none else some vm) (lgkm == 0)
  | op => .error s!"SOPP opcode {op}"

def sop1 (word : Nat) (literal : Option Nat) : Result Instr :=
  let dst := field word 16 7
  let src := field word 0 8
  match field word 8 8 with
  | 0 => return .smov (← sdst dst) (← ssrc src literal)
  | 1 => return .smov64 (← sdst64 dst) (← ssrc64 src)
  | op => .error s!"SOP1 opcode {op}"

def sopc (word : Nat) (literal : Option Nat) : Result Instr :=
  match field word 16 7 with
  | 6 => return .scmpEqU32 (← ssrc (field word 0 8) literal) (← ssrc (field word 8 8) literal)
  | op => .error s!"SOPC opcode {op}"

def sop2 (word : Nat) (literal : Option Nat) : Result Instr :=
  let dst := field word 16 7
  let a := field word 0 8
  let b := field word 8 8
  let word32 (op : SOp2) : Result Instr :=
    return .sop2 op (← sdst dst) (← ssrc a literal) (← ssrc b literal)
  match field word 23 7 with
  | 2 => word32 .addI32
  | 11 => return .scselect64 (← sdst64 dst) (← ssrc64 a) (← ssrc64 b)
  | 12 => word32 .andB32
  | 13 => return .sand64 (← sdst64 dst) (← ssrc64 a) (← ssrc64 b)
  | 28 => word32 .lshlB32
  | 30 => word32 .lshrB32
  | 36 => word32 .mulI32
  | op => .error s!"SOP2 opcode {op}"

/-- `quad_perm`, `row_ror` and `row_half_mirror`. -/
def dppControl (control : Nat) : Result Dpp :=
  if control < 256 then
    .ok (.quadPerm (Fin.ofNat 4 (field control 0 2)) (Fin.ofNat 4 (field control 2 2))
      (Fin.ofNat 4 (field control 4 2)) (Fin.ofNat 4 (field control 6 2)))
  else if 0x121 ≤ control ∧ control ≤ 0x12f then .ok (.rowRor (Fin.ofNat 16 (control - 0x120)))
  else if control = 0x141 then .ok .rowHalfMirror
  else .error s!"DPP control {control}"

def vop1 (word : Nat) (extra : Option Nat) : Result Instr :=
  let dst := field word 17 8
  let src := field word 0 9
  match field word 9 8, src, extra with
  | 1, 250, some control => do
    require (field control 17 7 == 4) "DPP bound control, modifiers or reserved bits"
    require (field control 24 8 == 255) "DPP bank or row mask"
    return .movDpp dst (field control 0 8) (← dppControl (field control 8 9))
  | 1, _, _ => return .vop1 .mov dst (← vsrc src extra)
  | 44, _, _ => return .vop1 .bfrev dst (← vsrc src extra)
  | 2, _, _ => return .readfirstlane (← sdst dst) (← vgprOnly src)
  | op, _, _ => .error s!"VOP1 opcode {op}"

def vopc (word : Nat) (literal : Option Nat) : Result Instr :=
  match field word 17 8 with
  | 196 => return .vcmpGtI32 vccReg (← vsrc (field word 0 9) literal) (.vgpr (field word 9 8))
  | op => .error s!"VOPC opcode {op}"

def vop2 (word : Nat) (literal : Option Nat) : Result Instr :=
  let dst := field word 17 8
  let b : VSrc := .vgpr (field word 9 8)
  let plain (op : VOp2) : Result Instr := return .vop2 op dst (← vsrc (field word 0 9) literal) b
  match field word 25 6 with
  | 0 => return .vcndmask dst (← vsrc (field word 0 9) literal) b vccReg
  | 16 => plain .lshrrev
  | 18 => plain .lshlrev
  | 19 => plain .and
  | 20 => plain .or
  | 52 => plain .addU32
  | op => .error s!"VOP2 opcode {op}"

def vop3 (word high : Nat) : Result Instr := do
  require (field word 8 8 == 0 && field high 27 5 == 0) "VOP3 modifiers"
  let dst := field word 0 8
  let a ← vsrc (field high 0 9) none
  let b ← vsrc (field high 9 9) none
  match field word 16 10 with
  | 510 => return .vop3 .addLshl dst a b (← vsrc (field high 18 9) none)
  | 511 => return .vop3 .add3 dst a b (← vsrc (field high 18 9) none)
  | 645 => do
    require (field high 18 9 == 0) "third operand of v_mul_lo_u32"
    return .vop2 .mulLoU32 dst a b
  | op => .error s!"VOP3 opcode {op}"

/-- Packed operations on register pairs, with the default operand selection. -/
def vop3p (word high : Nat) : Result Instr := do
  require (field word 8 8 == 0x40 && field high 27 5 == 3) "VOP3P modifiers"
  let dst ← vgprPair (256 + field word 0 8)
  let a ← vgprPair (field high 0 9)
  let b ← vgprPair (field high 9 9)
  let c := field high 18 9
  match field word 16 7 with
  | 48 => return .pkFma dst a b (← vgprPair c)
  | 49 => do
    require (c == 0) "third operand of v_pk_mul_f32"
    return .pk2 .mul dst a b
  | 50 => do
    require (c == 0) "third operand of v_pk_add_f32"
    return .pk2 .add dst a b
  | op => .error s!"VOP3P opcode {op}"

def smem (word high : Nat) : Result Instr := do
  require (field word 13 5 == 16) "SMEM flags"
  require (high < 2 ^ 20) "SMEM offset"
  let base ← sdst64 (2 * field word 0 6)
  let dst := field word 6 7
  let load (count align : Nat) : Result Instr := do
    require (dst % align == 0 && dst + count ≤ 102) s!"SMEM destination {dst}"
    return .sload count dst base high
  match field word 18 8 with
  | 0 => load 1 1
  | 1 => load 2 2
  | 2 => load 4 4
  | 3 => load 8 4
  | op => .error s!"SMEM opcode {op}"

def mubuf (word high : Nat) : Result Instr := do
  require (field word 12 6 == 1) "MUBUF flags"
  require (field word 25 1 == 0) "MUBUF reserved bit"
  require (field high 21 3 == 0) "MUBUF flags"
  require (field high 24 8 == 128) "MUBUF scalar offset"
  let offset := field word 0 12
  let address := field high 0 8
  let data := field high 8 8
  let resource := 4 * field high 16 5
  require (resource + 4 ≤ 102) s!"buffer resource s{resource}"
  match field word 18 7 with
  | 23 => do
    require (data % 2 == 0) s!"unaligned VGPR tuple v{data}"
    return .bufferLoad 4 data address resource offset
  | 28 => return .bufferStore data address resource offset
  | op => .error s!"MUBUF opcode {op}"

def ds (word high : Nat) : Result Instr := do
  require (field word 16 1 == 0 && field word 25 1 == 0) "DS flags"
  let offset := field word 0 16
  let address := field high 0 8
  let data := field high 8 8
  match field word 17 8 with
  | 54 => do
    require (field high 8 16 == 0) "data operands of ds_read_b32"
    return .dsRead32 (field high 24 8) address offset
  | 77 => do
    require (field high 16 16 == 0) "unused operands of ds_write_b64"
    require (data % 2 == 0) s!"unaligned VGPR pair v{data}"
    return .dsWrite64 address data offset
  | op => .error s!"DS opcode {op}"

/-- One instruction and its size in words. `rest` holds the words after `word`. -/
def instruction (word : Nat) (rest : List Nat) : Result (Instr × Nat) := do
  let second := rest.head?
  let long (decode : Nat → Nat → Result Instr) : Result (Instr × Nat) :=
    match second with
    | some high => return (← decode word high, 2)
    | none => .error "truncated instruction"
  /- Encodings with a possible extra word after a source `code`. -/
  let short (extra : Bool) (decode : Nat → Option Nat → Result Instr) : Result (Instr × Nat) :=
    if extra then long fun word high => decode word (some high)
    else return (← decode word none, 1)
  let scalarLiteral := field word 0 8 == 255 || field word 8 8 == 255
  let vectorLiteral := field word 0 9 == 255
  if field word 23 9 = 0b101111111 then return (← sopp word, 1)
  else if field word 23 9 = 0b101111110 then short scalarLiteral sopc
  else if field word 23 9 = 0b101111101 then short (field word 0 8 == 255) sop1
  else if field word 28 4 = 0b1011 then .error "SOPK encoding"
  else if field word 30 2 = 0b10 then short scalarLiteral sop2
  else if field word 25 7 = 0b0111111 then short (vectorLiteral || field word 0 9 == 250) vop1
  else if field word 25 7 = 0b0111110 then short vectorLiteral vopc
  else if field word 31 1 = 0 then short vectorLiteral vop2
  else if field word 23 9 = 0b110100111 then long vop3p
  else if field word 26 6 = 0b110100 then long vop3
  else if field word 26 6 = 0b110000 then long smem
  else if field word 26 6 = 0b111000 then long mubuf
  else if field word 26 6 = 0b110110 then long ds
  else .error s!"encoding of {word}"

/-- Decode a straight sequence of words. `skip` counts words that belong to the previous
instruction. The result has one entry per word, empty inside an instruction. -/
def table : (offset skip : Nat) → List Nat → Result (List (Option (Instr × Nat)))
  | _, 0, [] => .ok []
  | offset, _ + 1, [] => .error s!"word {offset}: truncated instruction"
  | offset, skip + 1, _ :: rest => return none :: (← table (offset + 1) skip rest)
  | offset, 0, word :: rest =>
    match instruction word rest with
    | .error message => .error s!"word {offset}: {message}"
    | .ok entry => return some entry :: (← table (offset + 1) (entry.2 - 1) rest)

def code (words : List Nat) : Result (List (Option (Instr × Nat))) := table 0 0 words

/-- The program of a decoded table. Entering the middle of an instruction has no meaning. -/
def program (entries : List (Option (Instr × Nat))) : Program := fun pc => entries[pc]?.join

end AMDGPU.Decode
