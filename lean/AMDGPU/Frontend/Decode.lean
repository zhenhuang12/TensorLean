import AMDGPU.Semantics.Machine

/-!
Decoder from the 32-bit words of a code object to instructions. Every field is checked. An unknown
opcode, operand or modifier is an error that names the word offset, so no instruction is skipped or
approximated. Opcodes that only gfx950 has are rejected for gfx942.
-/

namespace AMDGPU.Decode

/-- Bits `low` to `low + width - 1`. -/
def field (word : Nat) (low width : Nat) : Nat := word >>> low % 2 ^ width

abbrev Result := Except String

def require (condition : Bool) (message : String) : Result Unit :=
  if condition then .ok () else .error message

def requireGfx950 (target : Target) (name : String) : Result Unit :=
  require (target == .gfx950) s!"{name} does not exist on gfx942"

/-- A scalar register that instructions here may name: SGPRs, `VCC`, `M0` and `EXEC`. -/
def isSReg (code : Nat) : Bool :=
  code < 102 || code == 106 || code == 107 || code == m0Reg || code == 126 || code == 127

/-- Inline integers 0 to 64 and -1 to -16. -/
def inline? (code : Nat) : Option Int :=
  if 128 ≤ code ∧ code ≤ 192 then some (code - 128)
  else if 193 ≤ code ∧ code ≤ 208 then some (192 - code)
  else none

/-- The inline constants 0.5, 1, 2, 4 of both signs, and 1/(2π). -/
def inlineFloat? : Nat → Option Word
  | 240 => some 0x3f000000
  | 241 => some 0xbf000000
  | 242 => some 0x3f800000
  | 243 => some 0xbf800000
  | 244 => some 0x40000000
  | 245 => some 0xc0000000
  | 246 => some 0x40800000
  | 247 => some 0xc0800000
  | 248 => some 0x3e22f983
  | _ => none

/-- The value of a 32-bit inline constant. -/
def inline32? (code : Nat) : Option Word :=
  match inline? code with
  | some value => some (BitVec.ofInt 32 value)
  | none => inlineFloat? code

/-- A 32-bit scalar source and whether it takes the literal word. -/
def ssrc (code : Nat) (literal : Option Nat) : Result SSrc :=
  if isSReg code then .ok (.reg code)
  else match inline32? code with
    | some value => .ok (.lit value)
    | none => match code, literal with
      | 255, some value => .ok (.lit (BitVec.ofNat 32 value))
      | _, _ => .error s!"scalar operand {code}"

def ssrc64 (code : Nat) : Result SSrc64 :=
  if isSReg code && isSReg (code + 1) && code % 2 == 0 then .ok (.reg code)
  else match inline? code with
    | some value => .ok (.lit (BitVec.ofInt 64 value))
    | none => .error s!"64-bit scalar operand {code}"

/-- A binary64 source. Inline float constants stand for their binary64 codes. -/
def fsrc64 (code : Nat) (negative : Bool := false) : Result FSrc64 := do
  if 256 ≤ code then
    require (code % 2 == 0) s!"unaligned VGPR pair v{code - 256}"
    return ⟨.vgpr (code - 256), negative⟩
  if 240 ≤ code then if let some value := [0x3fe0000000000000, 0xbfe0000000000000, 0x3ff0000000000000, 0xbff0000000000000,
      0x4000000000000000, 0xc000000000000000, 0x4010000000000000, 0xc010000000000000][code - 240]? then
    return ⟨.scalar (.lit value), negative⟩
  return ⟨.scalar (← ssrc64 code), negative⟩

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

/-- A register or register tuple from `index`. Tuples start at an even register on these targets. -/
def tuple (count index : Nat) (accumulator : Bool := false) : Result VReg := do
  require (count == 1 || index % 2 == 0) s!"unaligned VGPR tuple v{index}"
  require (index + count ≤ 256) s!"VGPR tuple v{index} of {count}"
  return if accumulator then accReg + index else index

def disjoint (first firstCount second secondCount : Nat) : Bool :=
  decide (first + firstCount ≤ second ∨ second + secondCount ≤ first)

/-- The operand table (section 6.2) gives an inline float constant one value per precision, and does not say
which one a 16-bit integer operand takes. LLVM does not allow these constants there. -/
def requireHalfInteger (code : Nat) : Result Unit :=
  require (code < 240 || 248 < code) "float constant as a 16-bit integer operand"

/-- A 16-bit integer operand. A literal has no use for an upper half. -/
def requireShort (code : Nat) (literal : Option Nat) : Result Unit := do
  requireHalfInteger code
  require (code != 255 || literal.getD 0 < 2 ^ 16) "literal wider than its 16-bit operand"

def signed16 (value : Nat) : Int := if value < 2 ^ 15 then value else value - 2 ^ 16

def sopp (word : Nat) : Result Instr :=
  let imm := field word 0 16
  match field word 16 7 with
  | 0 => do
    require (imm < 16) s!"s_nop {imm}"
    return .nop (imm + 1)
  | 1 => do
    require (imm == 0) s!"s_endpgm {imm}"
    return .endpgm
  | 2 => .ok (.branch (signed16 imm))
  | 4 => .ok (.cbranch .scc0 (signed16 imm))
  | 5 => .ok (.cbranch .scc1 (signed16 imm))
  | 6 => .ok (.cbranch .vccz (signed16 imm))
  | 7 => .ok (.cbranch .vccnz (signed16 imm))
  | 8 => .ok (.cbranch .execz (signed16 imm))
  | 9 => .ok (.cbranch .execnz (signed16 imm))
  | 10 => do
    require (imm == 0) s!"s_barrier {imm}"
    return .barrier
  | 12 => do
    let vm := field imm 0 4 + 16 * field imm 14 2
    let lgkm := field imm 8 4
    -- `EXP_CNT` in bits 4 to 6 counts GDS instructions on gfx942 (CDNA3 sections 3.1 and 4.4) and is unused on
    -- gfx950 (CDNA4 section 4.4). `ds` rejects GDS, so the counter is always 0 and no value of the field waits.
    require (field imm 7 1 == 0 && field imm 12 2 == 0) "s_waitcnt with reserved bits"
    if lgkm == 0 || lgkm == 15 then
      return .waitcnt (if vm = 63 then none else some vm) (lgkm == 0)
    return if vm = 63 then .waitLgkm lgkm else .waitBoth vm lgkm
  -- A delay has no effect on registers or memory. Neither have the priority of the wave and an empty
  -- instruction cache: nothing writes to the code, so the cache holds what memory holds.
  | 14 => return .nop 1
  | 15 => do
    require (imm < 4) s!"s_setprio {imm}"
    return .nop 1
  | 19 => do
    require (imm == 0) "operand of s_icache_inv"
    return .nop 1
  | 28 => do
    require (imm == 0) s!"s_set_gpr_idx_off {imm}"
    -- `GPR_IDX_EN` of `MODE`.
    return .setMode 27 1 0 false
  | 18 => do
    -- Trap 0 is reserved for the hardware.
    require (0 < imm && imm < 256) s!"s_trap {imm}"
    return .trap imm
  | op => .error s!"SOPP opcode {op}"

def sop1 (target : Target) (word : Nat) (literal : Option Nat) : Result Instr :=
  let dst := field word 16 7
  let src := field word 0 8
  match field word 8 8 with
  | 0 => return .smov (← sdst dst) (← ssrc src literal)
  -- As a 32-bit operand `src_shared_base` is rejected. The manual does not say which half it gives.
  | 1 => do
    if src == 235 then return .smovSharedBase target (← sdst64 dst)
    if src == 255 then
      -- Section 6.2.1.1 extends unsigned operands with zeros and signed ones with the sign. This operand is
      -- neither. gfx942 extends it with zeros.
      return .smov64 (← sdst64 dst) (.lit (BitVec.ofNat 64 (literal.getD 0)))
    return .smov64 (← sdst64 dst) (← ssrc64 src)
  | 4 => return .sop1 .not (← sdst dst) (← ssrc src literal)
  | 5 => return .snot64 (← sdst64 dst) (← ssrc64 src)
  | 17 => return .sff1 (← sdst dst) (← ssrc64 src)
  | 26 => do
    let dst ← sdst dst
    return .sop2 .bitset1B32 dst (.reg dst) (← ssrc src literal)
  | 32 => return .saveexec .and (← sdst64 dst) (← ssrc64 src)
  | 33 => return .saveexec .or (← sdst64 dst) (← ssrc64 src)
  | 35 => return .saveexec .andn2 (← sdst64 dst) (← ssrc64 src)
  | 48 => return .sop1 .abs (← sdst dst) (← ssrc src literal)
  | op => .error s!"SOP1 opcode {op}"

def sopk (word : Nat) : Result Instr := do
  let dst ← sdst (field word 16 7)
  let value : SSrc := .lit (BitVec.ofInt 32 (signed16 (field word 0 16)))
  -- Unsigned comparisons extend the constant with zeros.
  let unsigned : SSrc := .lit (BitVec.ofNat 32 (field word 0 16))
  match field word 23 5 with
  | 0 => return .smov dst value
  | 14 => return .sop2 .addI32 dst (.reg dst) value
  | 2 => return .scmpEqU32 (.reg dst) value
  | 3 => return .scmp .lgU32 (.reg dst) value
  | 4 => return .scmp .gtI32 (.reg dst) value
  | 5 => return .scmp .geI32 (.reg dst) value
  | 6 => return .scmp .ltI32 (.reg dst) value
  | 7 => return .scmp .leI32 (.reg dst) value
  | 8 => return .scmpEqU32 (.reg dst) unsigned
  | 9 => return .scmp .lgU32 (.reg dst) unsigned
  | 10 => return .scmp .gtU32 (.reg dst) unsigned
  | 11 => return .scmp .geU32 (.reg dst) unsigned
  | 12 => return .scmp .ltU32 (.reg dst) unsigned
  | 13 => return .scmp .leU32 (.reg dst) unsigned
  | 15 => return .sop2 .mulI32 dst (.reg dst) value
  | op => .error s!"SOPK opcode {op}"

/-- `S_SETREG_IMM32_B32` on the round, denormal and overflow modes of the `MODE` register. The immediate has
the register in bits 0 to 5, the first bit in 6 to 10 and the width minus one in 11 to 15. -/
def setreg (word value : Nat) : Result Instr := do
  require (field word 16 7 == 0) "destination of a register write"
  require (field word 0 6 == 1) s!"hardware register {field word 0 6}"
  let offset := field word 6 5
  let width := field word 11 5 + 1
  require (offset + width ≤ 8 || offset == 23 && width == 1) s!"MODE bits {offset} to {offset + width - 1}"
  require (value < 2 ^ width) "value of a register write"
  return .setMode offset width value false

def sopc (word : Nat) (literal : Option Nat) : Result Instr :=
  let compare (op : SCmp) : Result Instr :=
    return .scmp op (← ssrc (field word 0 8) literal) (← ssrc (field word 8 8) literal)
  match field word 16 7 with
  | 0 => return .scmpEqU32 (← ssrc (field word 0 8) literal) (← ssrc (field word 8 8) literal)
  | 1 => compare .lgU32
  | 2 => compare .gtI32
  | 3 => compare .geI32
  | 4 => compare .ltI32
  | 5 => compare .leI32
  | 6 => return .scmpEqU32 (← ssrc (field word 0 8) literal) (← ssrc (field word 8 8) literal)
  | 7 => compare .lgU32
  | 8 => compare .gtU32
  | 9 => compare .geU32
  | 10 => compare .ltU32
  | 11 => compare .leU32
  | 12 => compare .bitcmp0
  | 13 => compare .bitcmp1
  | 17 => do
    -- The second operand is the mask of the indexed operands itself.
    require (field word 8 8 == 1) "VGPR indexing of other operands than the first"
    require (literal.isNone) "literal VGPR index"
    return .indexOn (← ssrc (field word 0 8) none)
  | 18 => return .scmp64 true (← ssrc64 (field word 0 8)) (← ssrc64 (field word 8 8))
  | 19 => return .scmp64 false (← ssrc64 (field word 0 8)) (← ssrc64 (field word 8 8))
  | op => .error s!"SOPC opcode {op}"

def sop2 (target : Target) (word : Nat) (literal : Option Nat) : Result Instr :=
  let dst := field word 16 7
  let a := field word 0 8
  let b := field word 8 8
  let word32 (op : SOp2) : Result Instr :=
    return .sop2 op (← sdst dst) (← ssrc a literal) (← ssrc b literal)
  let shift (op : VShift64) : Result Instr :=
    return .sshift64 op (← sdst64 dst) (← ssrc64 a) (← ssrc b literal)
  /- The pseudocode shifts by the width, whose meaning from 32 on is unclear. -/
  let bits (op : SOp2) : Result Instr := do
    let .lit range ← ssrc b literal | .error "bit field from a register"
    require (range.toNat / 2 ^ 16 % 2 ^ 7 < 32) s!"bit field {range.toNat}"
    return .sop2 op (← sdst dst) (← ssrc a literal) (.lit range)
  match field word 23 7 with
  | 0 => word32 .addU32
  | 1 => word32 .subU32
  | 4 => return .saddCarry false (← sdst dst) (← ssrc a literal) (← ssrc b literal)
  | 5 => return .saddCarry true (← sdst dst) (← ssrc a literal) (← ssrc b literal)
  | 6 => word32 .minI32
  | 7 => word32 .minU32
  | 8 => word32 (.maxI32 target)
  | 9 => word32 (.maxU32 target)
  | 2 => word32 .addI32
  | 3 => word32 .subI32
  | 10 => return .scselect32 (← sdst dst) (← ssrc a literal) (← ssrc b literal)
  | 11 => return .scselect64 (← sdst64 dst) (← ssrc64 a) (← ssrc64 b)
  | 12 => word32 .andB32
  | 13 => return .sand64 (← sdst64 dst) (← ssrc64 a) (← ssrc64 b)
  | 14 => word32 .orB32
  | 15 => return .sop64 .or (← sdst64 dst) (← ssrc64 a) (← ssrc64 b)
  | 16 => word32 .xorB32
  | 17 => return .sop64 .xor (← sdst64 dst) (← ssrc64 a) (← ssrc64 b)
  | 18 => word32 .andn2B32
  | 19 => return .sop64 .andn2 (← sdst64 dst) (← ssrc64 a) (← ssrc64 b)
  | 21 => return .sop64 .orn2 (← sdst64 dst) (← ssrc64 a) (← ssrc64 b)
  | 25 => return .sop64 .nor (← sdst64 dst) (← ssrc64 a) (← ssrc64 b)
  | 28 => word32 .lshlB32
  | 29 => shift .lshl
  | 30 => word32 .lshrB32
  | 31 => shift .lshr
  | 32 => word32 .ashrI32
  | 33 => shift .ashr
  | 36 => word32 .mulI32
  | 37 => bits .bfeU32
  | 38 => bits .bfeI32
  | 44 => word32 .mulHiU32
  | 45 => word32 .mulHiI32
  | 46 => word32 (.lshlAddU32 1)
  | 47 => word32 (.lshlAddU32 2)
  | 48 => word32 (.lshlAddU32 3)
  | 49 => word32 (.lshlAddU32 4)
  | op => .error s!"SOP2 opcode {op}"

/-- A 64-bit operand of a vector instruction. -/
def vsrc64 (code : Nat) : Result VSrc64 := do
  if 256 ≤ code then .vgpr <$> vgprPair code else .scalar <$> ssrc64 code

/-- `quad_perm`, `row_ror`, `row_mirror`, `row_half_mirror`, `row_shr`, `row_bcast:15` and `row_bcast:31`. -/
def dppControl (control : Nat) : Result Dpp :=
  if control < 256 then
    .ok (.quadPerm (Fin.ofNat 4 (field control 0 2)) (Fin.ofNat 4 (field control 2 2))
      (Fin.ofNat 4 (field control 4 2)) (Fin.ofNat 4 (field control 6 2)))
  else if 0x121 ≤ control ∧ control ≤ 0x12f then .ok (.rowRor (Fin.ofNat 16 (control - 0x120)))
  else if control = 0x140 then .ok .rowMirror
  else if control = 0x141 then .ok .rowHalfMirror
  else if 0x111 ≤ control ∧ control ≤ 0x11f then .ok (.rowShr (Fin.ofNat 16 (control - 0x110)))
  else if control = 0x142 then .ok .rowBcast15
  else if control = 0x143 then .ok .rowBcast31
  else .error s!"DPP control {control}"

/-- The second word of a DPP instruction: first source register, lane selection, row mask and bound control. -/
def dppWord (control : Nat) : Result (VReg × Dpp × Nat × Bool) := do
  require (field control 17 2 == 0 && field control 20 4 == 0) "DPP modifiers or reserved bits"
  require (field control 24 4 == 15) "DPP bank or row mask"
  return (field control 0 8, ← dppControl (field control 8 9), field control 28 4, field control 19 1 == 1)

/-- What SDWA selects. The manual lists the byte codes as reserved, but its conversions use them. -/
def select (code : Nat) : Result Select :=
  if code < 4 then .ok (.byte (Fin.ofNat 4 code))
  else if code < 6 then .ok (.half (code == 5))
  else if code = 6 then .ok .word
  else .error s!"SDWA selection {code}"

/-- The SDWA operand `code`, whose modifiers start at bit `low` of the control word. -/
def sdwaOperand (control code low : Nat) : Result SubSrc := do
  -- Negation, absolute value and the reserved bit.
  require (field control (low + 4) 3 == 0) "SDWA operand modifiers"
  let scalar := field control (low + 7) 1 == 1
  if scalar then require (isSReg code) s!"SDWA scalar operand {code}"
  let signed := field control (low + 3) 1 == 1
  let part ← select (field control low 3)
  require (!signed || part != .word) "SDWA sign extension of a whole register"
  return ⟨if scalar then .scalar (.reg code) else .vgpr code, part, signed⟩

/-- The operands and the result selection of an integer operation with SDWA (section 13.3.7). -/
def sdwaWord (control second : Nat) : Result (SubSrc × SubSrc × Select) := do
  require (field control 11 5 == 0) "SDWA padding or output modifiers"
  return (← sdwaOperand control (field control 0 8) 16, ← sdwaOperand control second 24,
    ← select (field control 8 3))

/-- Integer operations of VOP1. VOP3 encodes them as well, 320 higher. -/
def vop1Int? : Nat → Option VOp1
  | 1 => some .mov
  | 43 => some .not
  | 44 => some .bfrev
  | 45 => some .ffbhU32
  | 47 => some .ffbhI32
  | _ => none

/-- Integer operations of VOP2. VOP3 encodes them as well, 256 higher. -/
def vop2Int? : Nat → Option VOp2
  | 6 => some .mulI24
  | 8 => some .mulU24
  | 12 => some .minI32
  | 13 => some .maxI32
  | 14 => some .minU32
  | 15 => some .maxU32
  | 16 => some .lshrrev
  | 17 => some .ashrrev
  | 18 => some .lshlrev
  | 19 => some .and
  | 20 => some .or
  | 21 => some .xor
  | 38 => some .addU16
  | 39 => some .subU16
  | 41 => some .mulLoU16
  | 42 => some .lshlrevB16
  | 43 => some .lshrrevB16
  | 52 => some .addU32
  | 53 => some .subU32
  | _ => none

/-- The 16-bit integer operations of `vop2Int?`. -/
def halfInteger (op : Nat) : Bool := 38 ≤ op && op ≤ 43

/-- What an operation with a carry out does. -/
structure CarryOp where
  subtract : Bool := false
  carryIn : Bool := false
  /-- The first operand is subtracted from the second. -/
  reversed : Bool := false

/-- The operations with a carry out. VOP3 encodes them as well, 256 higher. -/
def vop2Carry? : Nat → Option CarryOp
  | 25 => some {}
  | 26 => some { subtract := true }
  | 27 => some { subtract := true, reversed := true }
  | 28 => some { carryIn := true }
  | 29 => some { subtract := true, carryIn := true }
  | 30 => some { subtract := true, carryIn := true, reversed := true }
  | _ => none

def CarryOp.instr (op : CarryOp) (dst : VReg) (carryOut : SReg) (a b : VSrc) (carryIn : Option SReg) :
    Instr :=
  if op.reversed then .addCarry op.subtract dst carryOut b a carryIn
  else .addCarry op.subtract dst carryOut a b carryIn

/-- One-operand float operations, which VOP3 encodes 320 higher, and whether they allow `NEG`. -/
def vop1Float? : Nat → Option (FOp1 × Bool)
  | 5 => some (.cvtF32I32, false)
  | 6 => some (.cvtF32U32, false)
  | 7 => some (.cvtU32F32, true)
  | 8 => some (.cvtI32F32, true)
  | 10 => some (.cvtF16F32, true)
  | 11 => some (.cvtF32F16, false)
  | 91 => some (.cvtF32Bf16, false)
  | 28 => some (.trunc, true)
  | 29 => some (.ceil, true)
  | 30 => some (.rndne, true)
  | 31 => some (.floor, true)
  | _ => none

/-- Constants of a 16-bit float operand have 16-bit encodings, which the model does not have. -/
def requireF16Register (op : FOp1) (source : VSrc) : Result Unit :=
  match op, source with
  | .cvtF32F16, .scalar (.lit _) | .cvtF32Bf16, .scalar (.lit _) => .error "constant as a binary16 operand"
  | _, _ => .ok ()

def requireFOp1 (target : Target) (op : FOp1) : Result Unit :=
  if op = .cvtF32Bf16 then requireGfx950 target "v_cvt_f32_bf16" else .ok ()

/-- Approximate operations. VOP3 encodes them 320 higher. -/
def vop1Approx? : Nat → Option ApproxOp
  | 32 => some .exp
  | 33 => some .log
  | 34 => some .rcp
  | 35 => some .rcpIflag
  | 36 => some .rsq
  | 39 => some .sqrt
  | _ => none

/-- Operations with a binary64 operand and result. VOP3 encodes them 320 higher. -/
def vop1Double? : Nat → Option F64Op
  | 23 => some .trunc
  | 24 => some .ceil
  | 25 => some .rndne
  | 26 => some .floor
  | 37 => some .rcp
  | 38 => some .rsq
  | 40 => some .sqrt
  | _ => none

/-- The binary64 operations of VOP1 and VOP3 with one operand. `literal` is the word that follows. -/
def oneDouble? (target : Target) (op dst source : Nat) (negative : Bool) (literal : Option Nat) :
    Option (Result Instr) :=
  let integer (signed : Bool) : Result Instr := do
    require (!negative) "negated integer operand"
    return .cvtF64Int signed (← vgprPair (256 + dst)) (← vsrc source literal)
  match op with
  | 3 | 21 => some do return .cvtIntF64 (op == 3) dst (← fsrc64 source negative)
  | 4 | 22 => some (integer (op == 4))
  | _ => (vop1Double? op).map fun operation => do
    -- An operand that the instruction does not have is 0.
    return .f64 target operation (← vgprPair (256 + dst)) (← fsrc64 source negative) ⟨.scalar (.lit 0), false⟩
      ⟨.scalar (.lit 0), false⟩

def vop1 (target : Target) (word : Nat) (extra : Option Nat) : Result Instr :=
  let dst := field word 17 8
  let src := field word 0 9
  let sdwa (op : FOp1) (control : Nat) : Result Instr := do
    require (field control 8 8 == 6 && field control 24 8 == 0) "SDWA result selection or second operand"
    let source ← sdwaOperand control (field control 0 8) 16
    require (!source.signed) "SDWA sign extension"
    return .cvtSdwa target op dst source
  match field word 9 8, src, extra with
  | 0, 0, none => do
    require (dst == 0) "operands of v_nop"
    return .nop 1
  | 1, 250, some control => do
    let (register, select, rows, bound) ← dppWord control
    if !bound then
      require (rows == 15) "DPP row mask without bound control"
      return .movDppKeep dst register select
    return if rows = 15 then .movDpp dst register select
      else .movDppRows (BitVec.ofNat 4 rows) dst register select
  | 6, 249, some control => sdwa .cvtF32U32 control
  | 11, 249, some control => sdwa .cvtF32F16 control
  | 56, _, _ => do
    let dst ← vgprPair (256 + dst)
    if src == 255 then
      let value := extra.getD 0
      require (value < 2 ^ 31) s!"64-bit literal {value}"
      return .vmov64 dst (.scalar (.lit (BitVec.ofNat 64 value)))
    return .vmov64 dst (← vsrc64 src)
  | 15, _, _ => return .cvtF32F64 target false dst (← fsrc64 src)
  | 16, _, _ => return .cvtF64F32 target false (← vgprPair (256 + dst)) (← vsrc src extra)
  -- The other fields of the SDWA word are fixed (table 31).
  | 86, 249, some control => do
    let upper := field control 16 8 == 5
    require (field control 8 8 == 6 && field control 24 8 == 0 && (upper || field control 16 8 == 4)) "SDWA fields of v_cvt_pk_f32_fp8"
    return .unpackFp8 target upper (← vgprPair (256 + dst)) (field control 0 8) none
  | 86, _, _ => return .unpackFp8 target false (← vgprPair (256 + dst)) (← vgprOnly src) none
  | 82, _, _ => return .vop1 .mov (accReg + dst) (.vgpr (accReg + (← vgprOnly src)))
  | 89, _, _ => do
    requireGfx950 target "v_permlane16_swap_b32"
    return .permlane16Swap (← vgprOnly src) dst
  | 2, _, _ => return .readfirstlane (← sdst dst) (← vgprOnly src)
  | 90, _, _ => do
    requireGfx950 target "v_permlane32_swap_b32"
    return .permlane32Swap (← vgprOnly src) dst
  | op, _, _ => do
    if let some operation := vop1Int? op then return .vop1 operation dst (← vsrc src extra)
    if let some result := oneDouble? target op dst src false extra then return (← result)
    if let some operation := vop1Approx? op then
      return .approx target operation dst (← vsrc src extra)
    if let some (operation, _) := vop1Float? op then
      requireFOp1 target operation
      let source ← vsrc src extra
      requireF16Register operation source
      return .fop1 target operation dst ⟨source, false⟩
    .error s!"VOP1 opcode {op}"

/-- The float comparisons in the order of their opcodes, from 65 on. -/
def floatCompare? (op : Nat) : Option VCmp :=
  if op < 65 then none
  else [.ltF32, .eqF32, .leF32, .gtF32, .lgF32, .geF32, .ordF32, .unordF32, .ngeF32, .nlgF32, .ngtF32,
    .nleF32, .neqF32, .nltF32][op - 65]?

/-- The binary64 comparisons, with opcodes from 96 on. -/
def compareDouble (op : Nat) (dst : SReg) (a b : FSrc64) : Instr :=
  if op = 97 then .vcmpLtF64 dst a b else .vcmpF64 (BitVec.ofNat 4 op) dst a b

/-- The vector comparisons, whose opcodes VOPC and VOP3 share. `a` and `b` are operand codes. -/
def compare (op : Nat) (dst : SReg) (a b : Nat) (literal : Option Nat) : Result Instr := do
  let integer (index : Nat) : Lowering.Ops.Compare :=
    match index with | 0 => .lt | 1 => .eq | 2 => .le | 3 => .gt | 4 => .ne | _ => .ge
  if 96 ≤ op ∧ op ≤ 111 then
    require (literal.isNone) "literal of a binary64 comparison"
    return compareDouble op dst (← fsrc64 a) (← fsrc64 b)
  if op = 196 then return .vcmpGtI32 dst (← vsrc a literal) (← vsrc b literal)
  if let some operation := floatCompare? op then
    return .vcmp operation dst (← vsrc a literal) (← vsrc b literal)
  if 193 ≤ op ∧ op ≤ 198 then
    return .vcmp (.i32 (integer (op - 193))) dst (← vsrc a literal) (← vsrc b literal)
  if 169 ≤ op ∧ op ≤ 174 then
    requireShort a literal
    requireShort b literal
    return .vcmp (.u16 (integer (op - 169))) dst (← vsrc a literal) (← vsrc b literal)
  if 201 ≤ op ∧ op ≤ 206 then
    return .vcmp (.u32 (integer (op - 201))) dst (← vsrc a literal) (← vsrc b literal)
  if 225 ≤ op ∧ op ≤ 230 then return .vcmp64 true (integer (op - 225)) dst (← vsrc64 a) (← vsrc64 b)
  if 233 ≤ op ∧ op ≤ 238 then return .vcmp64 false (integer (op - 233)) dst (← vsrc64 a) (← vsrc64 b)
  .error s!"comparison opcode {op}"

/-- An unsigned 16-bit comparison with SDWA. Bits 8 to 14 name the mask if bit 15 is set (section 13.3.8). -/
def vopcSdwa (op second control : Nat) : Result Instr := do
  let integer : Lowering.Ops.Compare :=
    match op - 169 with | 0 => .lt | 1 => .eq | 2 => .le | 3 => .gt | 4 => .ne | _ => .ge
  require (169 ≤ op && op ≤ 174) s!"SDWA on comparison opcode {op}"
  let named := field control 15 1 == 1
  require (named || field control 8 7 == 0) "SDWA mask without its bit"
  let a ← sdwaOperand control (field control 0 8) 16
  let b ← sdwaOperand control second 24
  require (!a.signed && !b.signed) "SDWA sign extension of an unsigned operand"
  return .vcmpSdwa (.u16 integer) (← if named then sdst64 (field control 8 7) else pure vccReg) a b

def vopc (word : Nat) (literal : Option Nat) : Result Instr :=
  if field word 0 9 = 249 then vopcSdwa (field word 17 8) (field word 9 8) (literal.getD 0)
  else compare (field word 17 8) vccReg (field word 0 9) (256 + field word 9 8) literal

/-- An operand of a binary16 operation. Constants have binary16 codes. A constant or literal only has a lower
half. -/
def halfSource (code : Nat) (literal : Option Nat) (upper negative : Bool) : Result HalfSrc := do
  if 256 ≤ code then return ⟨.vgpr (code - 256), upper, negative⟩
  if isSReg code then return ⟨.scalar (.reg code), upper, negative⟩
  require (!upper) "upper half of a constant"
  if let some value := inline? code then return ⟨.scalar (.lit (BitVec.ofInt 32 value)), false, negative⟩
  if 240 ≤ code then
    if let some value := [0x3800, 0xb800, 0x3c00, 0xbc00, 0x4000, 0xc000, 0x4400, 0xc400][code - 240]? then
      return ⟨.scalar (.lit value), false, negative⟩
  match code, literal with
  | 255, some value => do
    require (value < 2 ^ 16) "literal wider than its 16-bit operand"
    return ⟨.scalar (.lit (BitVec.ofNat 32 value)), false, negative⟩
  | _, _ => .error s!"binary16 operand {code}"

/-- In place of an operand that a binary16 operation does not have. -/
def noHalf : HalfSrc := { source := .scalar (.lit 0) }

/-- The binary16 operations with two operands, and which operand is negated. VOP3 encodes them 256 higher. -/
def vop2Half? : Nat → Option (F16Op × Bool × Bool)
  | 31 => some (.add, false, false)
  | 32 => some (.add, false, true)
  | 33 => some (.add, true, false)
  | 34 => some (.mul, false, false)
  | 45 => some (.max, false, false)
  | 46 => some (.min, false, false)
  | _ => none

/-- VOP2 with SDWA. The upper half of a VGPR and a whole VGPR have their own form of `V_AND_B32`. -/
def vop2Sdwa (op dst second control : Nat) : Result Instr := do
  let (a, b, place) ← sdwaWord control second
  if op = 0 then
    require (place == .word) "SDWA destination selection"
    -- The sources of `V_CNDMASK_B32` are untyped, so there is nothing to sign-extend.
    require (!a.signed && !b.signed) "SDWA sign extension"
    return .cndmaskSdwa dst a b vccReg
  match op, a, b, place with
  | 19, ⟨.vgpr first, .half true, false⟩, ⟨.vgpr second, .word, false⟩, .word =>
    return .vop2 .andWord1 dst (.vgpr first) (.vgpr second)
  | _, _, _, _ =>
    if op = 54 then return .sdwa .subU32 dst b a place
    -- The 16-bit operations would need the rule for the rest of the register.
    match vop2Int? op with
    | some operation =>
      require (op < 38 || op == 41 && place == .word || 43 < op) s!"SDWA on VOP2 opcode {op}"
      return .sdwa operation dst a b place
    | none => .error s!"SDWA on VOP2 opcode {op}"

def vop2 (target : Target) (word : Nat) (extra : Option Nat) : Result Instr :=
  let dst := field word 17 8
  let source := field word 0 9
  let second := field word 9 8
  let b : VSrc := .vgpr second
  let float (op : FOp2) (negative : Bool := false) : Result Instr :=
    return .fop2 target op dst ⟨← vsrc source extra, false⟩ ⟨b, negative⟩
  match field word 25 6, source, extra with
  | 1, 250, some control => do
    let (register, select, rows, bound) ← dppWord control
    require (rows == 15) "DPP row mask"
    return if bound then .addDpp target dst register second select
      else .fop2Dpp target false true .add dst register second select
  | 3, 250, some control => do
    let (register, select, rows, bound) ← dppWord control
    require (rows == 15 && !bound) "DPP row mask or bound control"
    return .fop2Dpp target false true .subrev dst register second select
  | op, 249, some control => vop2Sdwa op dst second control
  | op, 249, _ | op, 250, _ => .error s!"SDWA or DPP on VOP2 opcode {op}"
  | 0, _, _ => return .vcndmask dst (← vsrc source extra) b vccReg
  | 4, _, _ => do
    let dst ← vgprPair (256 + dst)
    return .f64 target .fma dst (← fsrc64 source) (← fsrc64 (256 + second)) ⟨.vgpr dst, false⟩
  | 1, _, _ => float .add
  | 2, _, _ => float .add (negative := true)
  | 3, _, _ => float .subrev
  | 54, _, _ => return .vop2 .subU32 dst b (← vsrc source extra)
  | 5, _, _ => float .mul
  | 10, _, _ => float .min
  | 11, _, _ => float .max
  | 23, _, some factor => do
    require (source != 255) "v_fmamk_f32 with a second literal"
    return .fop3 target .fma dst ⟨← vsrc source none, false⟩
      ⟨.scalar (.lit (BitVec.ofNat 32 factor)), false⟩ ⟨b, false⟩
  | 59, _, _ =>
    return .fop3 target .fma dst ⟨← vsrc source extra, false⟩ ⟨b, false⟩ ⟨.vgpr dst, false⟩
  | op, _, _ => do
    if let some (operation, negateA, negateB) := vop2Half? op then
      return .f16 target operation false dst (← halfSource source extra false negateA)
        (← halfSource (256 + second) none false negateB) noHalf
    match vop2Int? op, vop2Carry? op with
    | some operation, _ => do
      -- LLVM accepts a literal whose upper half a 16-bit operation ignores. It has no use, so reject it.
      if halfInteger op then
        require (extra.getD 0 < 2 ^ 16) "literal wider than its 16-bit operand"
        requireHalfInteger source
      return .vop2 operation dst (← vsrc source extra) b
    | _, some operation =>
      return operation.instr dst vccReg (← vsrc source extra) b
        (if operation.carryIn then some vccReg else none)
    | _, _ => .error s!"VOP2 opcode {op}"

/-- The scale of an FP8 conversion: a VGPR or a float constant (section 7.3 of the CDNA4 manual). -/
def scaleSource (code : Nat) : Result VSrc := do
  require (256 ≤ code || 240 ≤ code && code ≤ 247) s!"scale {code}"
  vsrc code none

def vop3 (target : Target) (word high : Nat) : Result Instr := do
  let dst := field word 0 8
  let sourceA := field high 0 9
  let sourceB := field high 9 9
  let sourceC := field high 18 9
  let negated := field high 29 3
  let plain := require (field word 8 8 == 0 && field high 27 5 == 0) "VOP3 modifiers"
  let unused := require (sourceC == 0) "third operand"
  let int2 (op : VOp2) : Result Instr := do
    plain
    unused
    return .vop2 op dst (← vsrc sourceA none) (← vsrc sourceB none)
  let int3 (op : VOp3) : Result Instr := do
    plain
    return .vop3 op dst (← vsrc sourceA none) (← vsrc sourceB none) (← vsrc sourceC none)
  /- Float operations may negate operands. Absolute values and scaling are rejected. -/
  let operand (code index : Nat) : Result FSrc :=
    return ⟨← vsrc code none, field negated index 1 == 1⟩
  let float := require (field word 8 7 == 0 && field high 27 2 == 0) "VOP3 modifiers"
  let clamped := field word 15 1 == 1
  -- Code 128 is the constant 0, for an operand that the instruction does not have.
  let double (op : F64Op) (third : Nat) : Result Instr := do
    float
    require (!clamped) "clamp of a binary64 operation"
    let wide (code index : Nat) : Result FSrc64 := fsrc64 code (field negated index 1 == 1)
    return .f64 target op (← vgprPair (256 + dst)) (← wide sourceA 0) (← wide sourceB 1) (← wide third 2)
  let double2 (op : F64Op) : Result Instr := do
    unused
    require (field negated 2 1 == 0) "negated third operand"
    double op 128
  let float2 (op : FOp2) : Result Instr := do
    float
    unused
    require (field negated 2 1 == 0) "negated third operand"
    let (a, b) := (← operand sourceA 0, ← operand sourceB 1)
    return if clamped then .fclamp2 target op dst a b else .fop2 target op dst a b
  let float3 (op : FOp3) : Result Instr := do
    float
    let (a, b, c) := (← operand sourceA 0, ← operand sourceB 1, ← operand sourceC 2)
    return if clamped then .fclamp3 target op dst a b c else .fop3 target op dst a b c
  let withCarry := do
    require (field word 15 1 == 0 && field high 27 5 == 0) "VOP3 modifiers"
    sdst64 (field word 8 7)
  let shift (op : VShift64) : Result Instr := do
    plain
    unused
    return .shift64 op (← vgprPair (256 + dst)) (← vsrc sourceA none) (← vsrc64 sourceB)
  let wide (signed : Bool) : Result Instr := do
    let carry ← withCarry
    let dst ← vgprPair (256 + dst)
    let (a, b) := (← vsrc sourceA none, ← vsrc sourceB none)
    if let some value := inline? sourceC then
      return .madConst signed dst carry a b (BitVec.ofInt 64 value)
    let c ← vgprPair sourceC
    return if signed then .madI64 dst carry a b c else .madU64 dst carry a b c
  match field word 16 10 with
  | 256 => do
    require (field word 10 6 == 0 && field high 27 2 == 0 && negated < 4) "VOP3 modifiers"
    if negated != 0 || field word 8 2 != 0 then
      let sign (code index : Nat) : Result SignSrc :=
        return ⟨← vsrc code none, field word (8 + index) 1 == 1, field negated index 1 == 1⟩
      return .cndmaskSign dst (← sign sourceA 0) (← sign sourceB 1) (← sdst64 sourceC)
    return .vcndmask dst (← vsrc sourceA none) (← vsrc sourceB none) (← sdst64 sourceC)
  | 257 => float2 .add
  | 258 => do
    -- A difference is a sum with the second operand negated.
    float
    unused
    require (field negated 2 1 == 0) "negated third operand"
    require (!clamped) "clamp"
    let b ← operand sourceB 1
    return .fop2 target .add dst (← operand sourceA 0) { b with negative := !b.negative }
  | 259 => float2 .subrev
  | 309 => do
    require (field word 8 7 == 0 && field high 27 5 == 0) "VOP3 modifiers"
    unused
    return .vop2 (if clamped then .subClampU32 else .subU32) dst (← vsrc sourceA none) (← vsrc sourceB none)
  | 310 => do
    plain
    unused
    return .vop2 .subU32 dst (← vsrc sourceB none) (← vsrc sourceA none)
  | 451 => int3 .madU24
  | 261 => float2 .mul
  | 266 => float2 .min
  | 267 => float2 .max
  | 456 => int3 .bfeU32
  | 457 => int3 .bfeI32
  | 458 => int3 .bfi
  | 459 => float3 .fma
  | 462 => int3 .alignbit
  | 465 => int3 .min3I32
  | 467 => float3 .max3
  | 471 => int3 .med3I32
  | 478 => do
    plain
    return .divFixup target dst (← vsrc sourceA none) (← vsrc sourceB none) (← vsrc sourceC none)
  | 480 => do
    let mask ← withCarry
    return .divScale target dst mask (← vsrc sourceA none) (← vsrc sourceB none)
      (← vsrc sourceC none)
  | 460 => double .fma sourceC
  | 479 => double .divFixup sourceC
  | 640 => double2 .add
  | 641 => double2 .mul
  | 481 => do
    let mask ← withCarry
    return .f64Scale target (← vgprPair (256 + dst)) mask (← fsrc64 sourceA) (← fsrc64 sourceB) (← fsrc64 sourceC)
  | 483 => do
    plain
    return .f64Fmas target (← vgprPair (256 + dst)) (← fsrc64 sourceA) (← fsrc64 sourceB) (← fsrc64 sourceC)
  | 482 => do
    plain
    return .divFmas target dst (← vsrc sourceA none) (← vsrc sourceB none) (← vsrc sourceC none)
  | 488 => wide false
  | 489 => wide true
  | 493 => int3 .perm
  | 499 => int3 .xad
  | 509 => int3 .lshlAdd
  | 510 => int3 .addLshl
  | 511 => int3 .add3
  | 512 => int3 .lshlOr
  | 513 => int3 .andOr
  | 514 => int3 .or3
  | 520 => do
    plain
    -- The amount must be at most 4 (section 12.11).
    let some shift := inline? sourceB | .error "shift of v_lshl_add_u64"
    require (0 ≤ shift && shift ≤ 4) s!"shift {shift} of v_lshl_add_u64"
    return .lshlAdd64 (← vgprPair (256 + dst)) (← vsrc64 sourceA) shift.toNat (← vsrc64 sourceC)
  | 681 => do
    requireGfx950 target "v_maximum3_f32"
    float3 .maximum3
  | 563 | 564 => do
    requireGfx950 target "v_bitop3"
    require (field word 11 5 == 0) "VOP3 modifiers"
    -- The truth table is stored in OMOD, ABS and NEG.
    let table := 64 * field high 27 2 + 8 * field word 8 3 + negated
    let table := BitVec.ofNat 8 table
    let halves := field word 16 10 == 563
    if halves then
      for source in [sourceA, sourceB, sourceC] do requireHalfInteger source
    let operation := if halves then .bitop3Half target table else .bitop3 table
    return .vop3 operation dst (← vsrc sourceA none) (← vsrc sourceB none)
      (← vsrc sourceC none)
  | 616 => do
    requireGfx950 target "v_cvt_pk_bf16_f32"
    int2 (.cvtPkBf16 target)
  | 674 | 565 => do
    -- `OP_SEL[3]` selects the half of the result. The operands are VGPRs (section 7.3).
    require (field word 8 6 == 0 && field word 15 1 == 0 && field high 27 5 == 0) "VOP3 modifiers"
    let scaled := field word 16 10 == 565
    if scaled then requireGfx950 target "v_cvt_scalef32_pk_fp8_f32" else unused
    let scale ← if scaled then some <$> scaleSource sourceC else pure none
    return .packFp8 target false (field word 14 1 == 1) dst (← vgprOnly sourceA) (← vgprOnly sourceB) scale
  | 569 => do
    requireGfx950 target "v_cvt_scalef32_pk_f32_fp8"
    require (field word 8 3 == 0 && field word 12 4 == 0 && field high 27 5 == 0) "VOP3 modifiers"
    unused
    return .unpackFp8 target (field word 11 1 == 1) (← vgprPair (256 + dst)) (← vgprOnly sourceA)
      (some (← scaleSource sourceB))
  | 475 => do
    -- The manual does not say what the halves of a constant are.
    require ((256 ≤ sourceA || isSReg sourceA) && (256 ≤ sourceB || isSReg sourceB)) "constant as a packed operand"
    int3 .sadU16
  | 615 => do
    requireGfx950 target "v_cvt_pk_f16_f32"
    int2 (.cvtPkF16F32 target)
  | 672 => do
    requireShort sourceA none
    requireShort sourceB none
    int2 (.packB32F16 target)
  | 675 => do
    require (field word 8 6 == 0 && field word 15 1 == 0 && field high 27 5 == 0) "VOP3 modifiers"
    unused
    return .packBf8 target false (field word 14 1 == 1) dst (← vgprOnly sourceA) (← vgprOnly sourceB)
  | 518 => do
    -- `OP_SEL` selects the halves of the operands and of the result.
    require (field word 8 3 == 0 && !clamped && field high 27 2 == 0) "VOP3 modifiers"
    let part (code index : Nat) : Result HalfSrc :=
      halfSource code none (field word (11 + index) 1 == 1) (field negated index 1 == 1)
    return .f16 target .fma (field word 14 1 == 1) dst (← part sourceA 0) (← part sourceB 1) (← part sourceC 2)
  | 642 => double2 .min
  | 643 => double2 .max
  | 644 => do
    float
    unused
    require (!clamped && negated < 2) "modifiers of v_ldexp_f64"
    return .f64Ldexp target (← vgprPair (256 + dst)) (← fsrc64 sourceA (negated == 1)) (← vsrc sourceB none)
  | 645 => int2 .mulLoU32
  | 646 => int2 .mulHiU32
  | 647 => int2 .mulHiI32
  | 648 => do
    plain
    float2 .ldexp
  | 649 => do
    plain
    unused
    return .readlane (← sdst dst) (← vgprOnly sourceA) (← ssrc sourceB none)
  | 650 => do
    plain
    unused
    return .writelane dst (← ssrc sourceA none) (← ssrc sourceB none)
  | 651 => int2 .bcnt
  | 652 | 653 => do
    plain
    unused
    return .mbcnt (field word 16 10 == 653) dst (← vsrc sourceA none) (← vsrc sourceB none)
  | 655 => shift .lshl
  | 656 => shift .lshr
  | 657 => shift .ashr
  | 659 => int2 .bfm
  -- The signed operations differ from the unsigned ones only when they saturate, which `int2` rejects.
  | 668 => int2 .addU32
  | 669 => int2 .subU32
  | op => do
    if let some operation := vop2Int? (op - 256) then
      if halfInteger (op - 256) then
        requireHalfInteger sourceA
        requireHalfInteger sourceB
      return (← int2 operation)
    if let some operation := vop1Int? (op - 320) then
      plain
      unused
      require (sourceB == 0) "second operand"
      return .vop1 operation dst (← vsrc sourceA none)
    if let some (operation, negateA, negateB) := vop2Half? (op - 256) then
      if 256 ≤ op then
        -- Their entries in section 12.11 do not use `OP_SEL`, unlike that of `V_FMA_F16`.
        require (field word 8 8 == 0 && field high 27 2 == 0 && negated < 4) "VOP3 modifiers"
        unused
        let part (code index : Nat) (negate : Bool) : Result HalfSrc :=
          halfSource code none false ((field negated index 1 == 1) != negate)
        return .f16 target operation false dst (← part sourceA 0 negateA) (← part sourceB 1 negateB) noHalf
    if 320 ≤ op then
      if let some result := oneDouble? target (op - 320) dst sourceA (negated == 1) none then
        float
        unused
        require (sourceB == 0 && !clamped && negated < 2) "second operand or modifiers"
        return (← result)
    if let some operation := vop1Approx? (op - 320) then
      plain
      unused
      require (sourceB == 0) "second operand"
      return .approx target operation dst (← vsrc sourceA none)
    if let some (operation, signed) := vop1Float? (op - 320) then
      requireFOp1 target operation
      float
      unused
      require (sourceB == 0 && !clamped) "second operand or clamp"
      require (negated == 0 || signed && negated == 1) "negated operand"
      let source ← operand sourceA 0
      requireF16Register operation source.source
      return .fop1 target operation dst source
    if let some operation := vop2Carry? (op - 256) then
      let carry ← withCarry
      unless operation.carryIn do unused
      return operation.instr dst carry (← vsrc sourceA none) (← vsrc sourceB none)
        (← if operation.carryIn then some <$> sdst64 sourceC else pure none)
    require (64 ≤ op && op < 256) s!"VOP3 opcode {op}"
    unused
    let absolute := field word 8 3
    if 96 ≤ op ∧ op ≤ 111 then
      require (field word 8 8 == 0 && field high 27 2 == 0 && negated < 4) "VOP3 modifiers"
      return compareDouble op (← sdst64 dst) (← fsrc64 sourceA (field negated 0 1 == 1))
        (← fsrc64 sourceB (field negated 1 1 == 1))
    if let some operation := floatCompare? op then
      if absolute != 0 || negated != 0 then
        require (field word 11 5 == 0 && field high 27 2 == 0 && absolute < 4 && negated < 4) "VOP3 modifiers"
        let signed (code index : Nat) : Result SignSrc :=
          return ⟨← vsrc code none, field absolute index 1 == 1, field negated index 1 == 1⟩
        return .vcmpSign operation (← sdst64 dst) (← signed sourceA 0) (← signed sourceB 1)
    plain
    compare op (← sdst64 dst) sourceA sourceB none

/-- One half of a packed operand: a register of an aligned pair. The low half of a 64-bit constant is the
32-bit constant, so constants need `OP_SEL` and `OP_SEL_HI` clear. -/
def half (code : Nat) (upper negative : Bool) : Result FSrc := do
  if let some value := inline32? code then
    require (!upper) "upper half of a constant"
    return ⟨.scalar (.lit value), negative⟩
  if 256 ≤ code then return ⟨.vgpr ((← vgprPair code) + upper.toNat), negative⟩
  return ⟨.scalar (.reg ((← sdst64 code) + upper.toNat)), negative⟩

/-- Packed operations on register pairs. -/
def packed (target : Target) (word high : Nat) : Result Instr := do
  let op := field word 16 7
  let dst ← vgprPair (256 + field word 0 8)
  let sourceA := field high 0 9
  let sourceB := field high 9 9
  let sourceC := field high 18 9
  let selectLow := field word 11 3
  let selectHigh := field high 27 2 + 4 * field word 14 1
  let negateLow := field high 29 3
  let negateHigh := field word 8 3
  let bit (bits index : Nat) : Bool := field bits index 1 == 1
  require (field word 15 1 == 0) "VOP3P clamp"
  if op != 48 then
    require (sourceC == 0 && bit selectHigh 2 && !bit selectLow 2 && !bit negateLow 2
      && !bit negateHigh 2) "third operand of a packed operation"
  let operand (code index : Nat) : Result PkSrc :=
    return ⟨← half code (bit selectLow index) (bit negateLow index),
      ← half code (bit selectHigh index) (bit negateHigh index)⟩
  let default := selectLow == 0 && selectHigh == 7 && negateLow == 0 && negateHigh == 0
    && 256 ≤ sourceA && 256 ≤ sourceB
  match op with
  | 48 =>
    if default && 256 ≤ sourceC then
      return .pkFma target dst (← vgprPair sourceA) (← vgprPair sourceB) (← vgprPair sourceC)
    return .pkSelFma target dst (← operand sourceA 0) (← operand sourceB 1) (← operand sourceC 2)
  | 51 => do
    require (selectHigh == 7 && negateLow == 0 && negateHigh == 0) "VOP3P modifiers"
    return .pkMov dst (← half sourceA (bit selectLow 0) false).source
      (← half sourceB (bit selectLow 1) false).source
  | 49 | 50 =>
    let operation : PkOp2 := if op = 49 then .mul else .add
    if default then return .pk2 target operation dst (← vgprPair sourceA) (← vgprPair sourceB)
    return .pkSel2 target operation dst (← operand sourceA 0) (← operand sourceB 1)
  | op => .error s!"VOP3P opcode {op}"

/-- Packed binary16 operations. `OP_SEL` and `OP_SEL_HI` select the operands of the two results. -/
def packedHalf (target : Target) (operation : F16Op) (word high : Nat) : Result Instr := do
  let selectLow := field word 11 3
  let selectHigh := field high 27 2 + 4 * field word 14 1
  let negateLow := field high 29 3
  let negateHigh := field word 8 3
  let bit (bits index : Nat) : Bool := field bits index 1 == 1
  require (field word 15 1 == 0) "VOP3P clamp"
  let operand (code index : Nat) : Result (HalfSrc × HalfSrc) := do
    -- The manual does not define the upper half of an inline constant.
    require (256 ≤ code || isSReg code) s!"packed binary16 operand {code}"
    return (← halfSource code none (bit selectLow index) (bit negateLow index),
      ← halfSource code none (bit selectHigh index) (bit negateHigh index))
  let c ← if operation = .fma then operand (field high 18 9) 2 else do
    require (field high 18 9 == 0 && bit selectHigh 2 && !bit selectLow 2 && !bit negateLow 2 && !bit negateHigh 2)
      "third operand of a packed operation"
    pure (noHalf, noHalf)
  return .pkF16 target operation (field word 0 8) (← operand (field high 0 9) 0) (← operand (field high 9 9) 1) c

/-- Matrix products without broadcast. The manual does not say what happens when the destination
overlaps an operand other than the addend itself. The compiler emits that for the 4-register result
only, so a 16-register result with such an overlap is rejected. -/
def matrix (inputRegs outputRegs : Nat) (build : (dst a b : VReg) → VReg ⊕ Word → Instr)
    (word high : Nat) (overlap : Bool := false) : Result Instr := do
  require (field word 8 7 == 0 && field high 29 3 == 0) "MFMA broadcast controls"
  let accumulator := field word 15 1 == 1
  let input (code : Nat) (accumulator : Bool) : Result VReg := do
    tuple inputRegs (← vgprOnly code) accumulator
  let dst ← tuple outputRegs (field word 0 8) accumulator
  let a ← input (field high 0 9) (field high 27 1 == 1)
  let b ← input (field high 9 9) (field high 28 1 == 1)
  let overlapAllowed := outputRegs == 4
  require (overlap || overlapAllowed || disjoint dst outputRegs a inputRegs && disjoint dst outputRegs b inputRegs)
    "MFMA destination overlaps a factor"
  let source := field high 18 9
  if 256 ≤ source then
    let c ← tuple outputRegs (source - 256) accumulator
    require (overlapAllowed || c == dst || disjoint dst outputRegs c outputRegs)
      "MFMA destination overlaps the addend"
    return build dst a b (.inl c)
  match inline32? source with
  | some value => return build dst a b (.inr value)
  | none => .error s!"MFMA addend {source}"

def mfma (target : Target) (shape : MfmaShape) : (word high : Nat) → Result Instr :=
  matrix shape.inputRegs shape.outputRegs (.mfma target shape)

/-- The products of `Instr.matrix`. Those marked `deep` exist on gfx950 only. -/
def matrixForm? : Nat → Option MatrixForm
  | 53 => some { format := .bf16, large := false, deep := true }
  | 54 => some { format := .i8, large := false, deep := true }
  | 56 => some { format := .i8, large := true, deep := true }
  | 68 => some { format := .f32, large := true }
  | 69 => some { format := .f32, large := false }
  | 76 => some { format := .f16, large := true }
  | 77 => some { format := .f16, large := false }
  | 84 => some { format := .f16, large := false, deep := true }
  | 85 => some { format := .f16, large := true, deep := true }
  | 86 => some { format := .i8, large := true }
  | 87 => some { format := .i8, large := false }
  | 112 => some { format := .fp8 .bf8 .bf8, large := false }
  | 113 => some { format := .fp8 .bf8 .fp8, large := false }
  | 114 => some { format := .fp8 .fp8 .bf8, large := false }
  | 115 => some { format := .fp8 .fp8 .fp8, large := false }
  | 116 => some { format := .fp8 .bf8 .bf8, large := true }
  | 117 => some { format := .fp8 .bf8 .fp8, large := true }
  | 118 => some { format := .fp8 .fp8 .bf8, large := true }
  | 119 => some { format := .fp8 .fp8 .fp8, large := true }
  | _ => none

/-- `V_MFMA_F32_*_F8F6F4` and its form with scales, which sets `ABID[0]`. `CBSZ` and `BLGP` name the formats of the
factors. The manual does not forbid a result that overlaps a factor. A captured kernel has one with 32 rows, and
gfx950 then returns what it returns for separate registers. -/
def smallMatrix (target : Target) (scaled : Bool)
    (build : MatrixForm → (dst a b : VReg) → VReg ⊕ Word → Instr) (word high : Nat) : Result Instr := do
  let op := field word 16 7
  requireGfx950 target s!"v_mfma with VOP3P opcode {op}"
  require (op == 45 || op == 46) s!"VOP3P opcode {op} after scales"
  require (field word 11 4 == scaled.toNat) "MFMA scale control"
  let kind (code : Nat) : Result Fp8Kind :=
    match code with
    | 0 => return .fp8
    | 1 => return .bf8
    | _ => .error s!"matrix format {code}"
  let a ← kind (field word 8 3)
  let b ← kind (field high 29 3)
  let form : MatrixForm := { format := .fp8 a b, large := op == 46, deep := true }
  matrix form.inputRegs form.outputRegs (build form) (word - 2 ^ 8 * field word 8 7) (high % 2 ^ 29)
    (overlap := true)

/-- `V_MFMA_SCALE_F32_*` (section 7.2.1 of the CDNA4 manual). The first two words hold the scales, the others are
those of a product. -/
def scaledMatrix (target : Target) (word high second secondHigh : Nat) : Result Instr := do
  require (field word 0 11 == 0 && field word 13 3 == 0 && field high 18 9 == 0 && field high 29 3 == 0) "fields of matrix scales"
  require (field second 23 9 == 0b110100111) "encoding after matrix scales"
  let scale (index : Nat) : Result (VReg × Fin 4) :=
    return (← vgprOnly (field high (9 * index) 9),
      Fin.ofNat 4 (field word (11 + index) 1 + 2 * field high (27 + index) 1))
  let scaleA ← scale 0
  let scaleB ← scale 1
  smallMatrix target true (fun form dst a b c => .matrixScaled target form dst a b c scaleA scaleB) second secondHigh

/-- `V_FMA_MIX_F32`. `OP_SEL_HI` marks the binary16 operands and `OP_SEL` those in an upper half. -/
def fmaMix (target : Target) (word high : Nat) : Result Instr := do
  -- `NEG_HI` takes the absolute value.
  require (field word 15 1 == 0 && field word 8 3 == 0) "clamp or absolute value of v_fma_mix_f32"
  let halves := field high 27 2 + 4 * field word 14 1
  let operand (code index : Nat) : Result MixSrc := do
    let half := field halves index 1 == 1
    let upper := field word (11 + index) 1 == 1
    require (half || !upper) "upper half of a binary32 operand"
    require (!half || 256 ≤ code || isSReg code) "constant as a binary16 operand"
    return ⟨← vsrc code none, if half then some upper else none, field high (29 + index) 1 == 1⟩
  return .fmaMix target false (field word 0 8) (← operand (field high 0 9) 0) (← operand (field high 9 9) 1)
    (← operand (field high 18 9) 2)

def vop3p (target : Target) (word high : Nat) : Result Instr :=
  let accMove := do
    require (field word 8 8 == 0x40 && field high 9 23 == 3 <<< 18) "VOP3P modifiers"
  /- Packed 16-bit operations on registers, with the halves in place. -/
  let halves (op : VOp2) : Result Instr := do
    require (field word 8 8 == 0x40 && field high 18 14 == 3 <<< 9) "VOP3P modifiers"
    let register (code : Nat) : Result VSrc := do
      require (256 ≤ code || isSReg code) s!"packed operand {code}"
      vsrc code none
    return .vop2 op (field word 0 8) (← register (field high 0 9)) (← register (field high 9 9))
  match field word 16 7 with
  | 10 => halves .pkAddU16
  | 11 => halves .pkSubU16
  | 32 => fmaMix target word high
  | 55 => do
    requireGfx950 target "v_mfma_f32_32x32x16_bf16"
    mfma target .m32x32x16 word high
  | 88 => do
    accMove
    return .vop1 .mov (field word 0 8) (.vgpr (accReg + (← vgprOnly (field high 0 9))))
  | 89 => do
    accMove
    return .vop1 .mov (accReg + field word 0 8) (← vsrc (field high 0 9) none)
  | 14 => packedHalf target .fma word high
  | 15 => packedHalf target .add word high
  | 16 => packedHalf target .mul word high
  | 17 => packedHalf target .min word high
  | 18 => packedHalf target .max word high
  | 45 | 46 => smallMatrix target false (.matrix target) word high
  | 96 => mfma target .m32x32x8 word high
  | 97 => mfma target .m16x16x16 word high
  | op =>
    match matrixForm? op with
    | none => packed target word high
    | some form => do
      if form.deep then requireGfx950 target s!"v_mfma with VOP3P opcode {op}"
      matrix form.inputRegs form.outputRegs (.matrix target form) word high

def smem (word high : Nat) : Result Instr := do
  -- Bit 17 makes the offset a constant. Otherwise bits 0 to 6 of the second word name its register. With both,
  -- bit 14 is set and bits 25 to 31 name the register.
  let constant := field word 17 1 == 1
  let both := constant && field word 14 1 == 1
  require (field word 13 4 == if both then 2 else 0) "SMEM flags"
  let register := if both then field high 25 7 else high
  let offset := if both then field high 0 25 else high
  if constant then require (offset < 2 ^ 20) "SMEM offset"
  if both || !constant then require (register < 102 || register == m0Reg) "SMEM offset register"
  if both then require (offset % 4 == 0) "unaligned SMEM offset"
  let base ← sdst64 (2 * field word 0 6)
  let dst := field word 6 7
  let load (count align : Nat) : Result Instr := do
    require (dst % align == 0 && dst + count ≤ 102) s!"SMEM destination {dst}"
    -- A replayed load would read an overwritten base (section 8.2.1.1). Loads are only replayed with XNACK
    -- on. The compiler emits an overlapping pair for the captured kernels, which ran with XNACK off.
    require (count ≤ 2 || disjoint dst count base 2) s!"SMEM destination {dst} overlaps its base"
    if both || !constant then
      -- A replayed load would also read an overwritten offset.
      require (count == 1 || disjoint dst count register 1) s!"SMEM destination {dst} overlaps its offset"
      return .sloadOffset count dst base register (if both then offset else 0)
    return .sload count dst base high
  match field word 18 8 with
  | 0 => load 1 1
  | 1 => load 2 2
  | 2 => load 4 4
  | 3 => load 8 4
  | 4 => load 16 4
  | op => .error s!"SMEM opcode {op}"

/-- Operations with the same opcodes in MUBUF, FLAT and GLOBAL: 8- and 16-bit loads and stores. -/
def narrowLoad? (target : Target) : Nat → Option NarrowLoad
  | 16 => some ⟨false, false, .word⟩
  | 17 => some ⟨false, true, .word⟩
  | 18 => some ⟨true, false, .word⟩
  | 19 => some ⟨true, true, .word⟩
  | 32 => some ⟨false, false, .half target false⟩
  | 33 => some ⟨false, false, .half target true⟩
  | 34 => some ⟨false, true, .half target false⟩
  | 35 => some ⟨false, true, .half target true⟩
  | 36 => some ⟨true, false, .half target false⟩
  | 37 => some ⟨true, false, .half target true⟩
  | _ => none

/-- Whether an 8- or 16-bit store takes 16 bits, and whether from the upper half. -/
def narrowStore? : Nat → Option (Bool × Bool)
  | 24 => some (false, false)
  | 25 => some (false, true)
  | 26 => some (true, false)
  | 27 => some (true, true)
  | _ => none

/-- The 32-bit atomic operations of MUBUF, FLAT and GLOBAL. -/
def atomicOp? (target : Target) : Nat → Option AtomicOp
  | 64 => some .swap
  | 65 => some .cmpswap
  | 66 => some .add
  | 67 => some .sub
  | 68 => some .smin
  | 69 => some .umin
  | 70 => some .smax
  | 71 => some .umax
  | 72 => some .and
  | 73 => some .or
  | 74 => some .xor
  | 75 => some .inc
  | 76 => some .dec
  | 77 => some (.addF32Global target)
  | 82 => some (.pkAddBf16 target)
  | _ => none

/-- The 64-bit atomic operations of FLAT and GLOBAL. -/
def wideAtomicOp? (target : Target) : Nat → Option WideAtomicOp
  | 79 => some (.addF64 target)
  | 96 => some .swap
  | 97 => some .cmpswap
  | 98 => some .add
  | 99 => some .sub
  | 100 => some .smin
  | 101 => some .umin
  | 102 => some .smax
  | 103 => some .umax
  | 104 => some .and
  | 105 => some .or
  | 106 => some .xor
  | 107 => some .inc
  | 108 => some .dec
  | _ => none

/-- An atomic operation whose data starts at the register `tuple` gives. A comparison value follows the
data. Section 10.3.1 allows no result for float operations. -/
def atomic (op : AtomicOp) (returns : Bool) (tuple : Nat → Result VReg) (result : Result VReg)
    (address : Address) : Result Instr := do
  if op matches .addF32Global _ | .pkAddBf16 _ then require (!returns) "result of a float atomic"
  let data ← tuple (if op = .cmpswap then 2 else 1)
  return .atomic op (← if returns then some <$> result else pure none) address data
    (if op = .cmpswap then data + 1 else data)

def mubuf (target : Target) (word high : Nat) : Result Instr := do
  let op := field word 18 7
  /- `BUFFER_WBL2` and `BUFFER_INV` act on the caches only with `SC1` set, in bit 15. Otherwise they pass a wait
  state, and their count in `VM_CNT` is dropped, which makes a partial wait complete fewer of the other
  operations. `SC0` adds the case of a single L2 cache, where nothing has to be done. -/
  if op = 40 || op = 41 then
    require (field word 0 14 == 0 && field word 16 2 == 0 && field word 25 1 == 0 && high == 0) "cache control operands"
    return if field word 15 1 == 1 then .cacheControl (if op = 40 then .writeBack else .invalidate) else .nop 1
  let isAtomic := (atomicOp? target op).isSome
  -- Bit 14 is SC[0], which asks an atomic operation for its result.
  let returns := isAtomic && field word 14 1 == 1
  -- Bit 15 is SC[1], device scope if 0 and system scope if 1. The machine runs both on a value of `Machine.Held`.
  if op = 82 then requireGfx950 target "buffer_atomic_pk_add_bf16"
  let intoLds := field word 16 1 == 1
  -- Bit 12 takes an offset from the VGPR and bit 13 an index.
  let indexed := field word 12 2 == 2 && !intoLds && !isAtomic
  require (field word 12 2 == 1 || indexed) "MUBUF flags"
  /- `SC0`, `SC1` and `NT` of loads and stores (tables 49 and 50) only choose the caches an access uses. The
  memory model allows for all of them, so they are not recorded. -/
  require (!isAtomic || field word 17 1 == 0) "MUBUF flags"
  require (field word 25 1 == 0) "MUBUF reserved bit"
  require (field high 21 2 == 0) "MUBUF reserved bits"
  let scalar := field high 24 8
  let offset := field word 0 12
  let address := field high 0 8
  let data (count : Nat) := tuple count (field high 8 8) (field high 23 1 == 1)
  let resource := 4 * field high 16 5
  require (resource + 4 ≤ 102) s!"buffer resource s{resource}"
  if intoLds then
    require (field high 8 8 == 0 && field high 23 1 == 0 && offset == 0) "operands of a load into LDS"
    require (scalar < 102 || 128 ≤ scalar && scalar ≤ 192) "MUBUF scalar offset"
    let base ← ssrc scalar none
    if op = 20 then return .ldsLoad target 1 address resource base
    if op = 23 then
      requireGfx950 target "buffer_load_dwordx4 into LDS"
      return .ldsLoad target 4 address resource base
    .error s!"MUBUF opcode {op} into LDS"
  if indexed then
    require (scalar == 128 && offset == 0) "offset of an indexed buffer access"
    let location (count : Nat) : Address := .bufferIndex address resource (4 * count)
    if 20 ≤ op && op ≤ 23 then return .load (op - 19) (← data (op - 19)) (location (op - 19))
    if 28 ≤ op && op ≤ 31 then return .store (op - 27) (← data (op - 27)) (location (op - 27))
    .error s!"MUBUF opcode {op} with an index"
  -- A register or an integer from 0 to 64.
  require (scalar < 102 || 128 ≤ scalar && scalar ≤ 192) "MUBUF scalar offset"
  let location : Address ←
    if scalar == 128 then pure (.buffer address resource offset)
    else (Address.bufferBase target address resource · offset) <$> ssrc scalar none
  if scalar != 128 then
    if 20 ≤ op && op ≤ 23 then return .load (op - 19) (← data (op - 19)) location
    if 28 ≤ op && op ≤ 31 then return .store (op - 27) (← data (op - 27)) location
  match op with
  | 20 => return .bufferLoad 1 (← data 1) address resource offset
  | 21 => return .bufferLoad 2 (← data 2) address resource offset
  | 22 => return .bufferLoad 3 (← data 3) address resource offset
  | 23 => return .bufferLoad 4 (← data 4) address resource offset
  | 28 => return .bufferStore (← data 1) address resource offset
  | 29 => return .bufferStores 2 (← data 2) address resource offset
  | 30 => return .bufferStores 3 (← data 3) address resource offset
  | 31 => return .bufferStores 4 (← data 4) address resource offset
  | op =>
    if let some form := narrowLoad? target op then return .narrowLoad form (← data 1) location
    if let some (short, upper) := narrowStore? op then
      return .narrowStore short upper (← data 1) location
    if let some operation := atomicOp? target op then
      -- The result replaces the data.
      return (← atomic operation returns data (data (if operation = .cmpswap then 2 else 1)) location)
    .error s!"MUBUF opcode {op}"

/-- LDS atomic operations. Those with a result have opcodes 32 higher. -/
def dsAtomic? (target : Target) : Nat → Option AtomicOp
  | 0 => some .add
  | 1 => some .sub
  | 2 => some .rsub
  | 3 => some .inc
  | 4 => some .dec
  | 5 => some .smin
  | 6 => some .smax
  | 7 => some .umin
  | 8 => some .umax
  | 9 => some .and
  | 10 => some .or
  | 11 => some .xor
  | 16 => some .cmpswap
  | 21 => some (.addF32 target)
  | _ => none

/-- The 8- and 16-bit loads of LDS, which have other opcodes than those of global memory. -/
def dsNarrowLoad? (target : Target) : Nat → Option NarrowLoad
  | 57 => some ⟨false, true, .word⟩
  | 58 => some ⟨false, false, .word⟩
  | 59 => some ⟨true, true, .word⟩
  | 60 => some ⟨true, false, .word⟩
  | 86 => some ⟨false, false, .half target false⟩
  | 87 => some ⟨false, false, .half target true⟩
  | 88 => some ⟨false, true, .half target false⟩
  | 89 => some ⟨false, true, .half target true⟩
  | 90 => some ⟨true, false, .half target false⟩
  | 91 => some ⟨true, false, .half target true⟩
  | _ => none

def ds (target : Target) (word high : Nat) : Result Instr := do
  require (field word 16 1 == 0) "DS on GDS"
  let accumulator := field word 25 1 == 1
  let offset := field word 0 16
  let offset0 := field word 0 8
  let offset1 := field word 8 8
  let address := field high 0 8
  let data0 (count : Nat) := tuple count (field high 8 8) accumulator
  let data1 (count : Nat) := tuple count (field high 16 8) accumulator
  let result (count : Nat) := tuple count (field high 24 8) accumulator
  let noData := require (field high 8 16 == 0) "data operands of a DS load"
  let noData1 := require (field high 16 8 == 0) "second data operand of a DS instruction"
  let noResult := require (field high 24 8 == 0) "destination of a DS store"
  let words (first count offset : Nat) : List (VReg × Nat) :=
    (List.range count).map fun k => (first + k, offset + 4 * k)
  let offsets (count offset : Nat) : List Nat := (List.range count).map fun k => offset + 4 * k
  let write (count : Nat) : Result Instr := do
    noData1
    noResult
    return .dsWrite (4 * count) address (words (← data0 count) count offset)
  /- With equal offsets the hardware writes only the first operand (section 11.3.1). -/
  let write2 (count stride : Nat) : Result Instr := do
    noResult
    require (offset0 != offset1) "two DS stores at one offset"
    return .dsWrite (4 * count) address (words (← data0 count) count (offset0 * stride)
      ++ words (← data1 count) count (offset1 * stride))
  let read (count : Nat) : Result Instr := do
    noData
    return .dsRead (4 * count) (← result count) address (offsets count offset)
  let read2 (count stride : Nat) : Result Instr := do
    noData
    return .dsRead (4 * count) (← result (2 * count)) address
      (offsets count (offset0 * stride) ++ offsets count (offset1 * stride))
  let narrowWrite (short upper : Bool) : Result Instr := do
    noData1
    noResult
    return .narrowStore short upper (← data0 1) (.lds address offset)
  let atomic (op : AtomicOp) (returns : Bool) : Result Instr := do
    unless returns do noResult
    let destination ← if returns then some <$> result 1 else pure none
    if op = .cmpswap then
      -- Here the first operand is the comparison value.
      return .atomic op destination (.lds address offset) (← data1 1) (← data0 1)
    noData1
    let data ← data0 1
    return .atomic op destination (.lds address offset) data data
  match field word 17 8 with
  | 13 => write 1
  | 14 => write2 1 4
  | 15 => write2 1 256
  | 78 => write2 2 8
  | 30 => narrowWrite false false
  | 31 => narrowWrite true false
  | 54 => do
    noData
    return .dsRead32 (← result 1) address offset
  | 62 => do
    noData1
    return .dsPermute (← result 1) address (← data0 1) offset
  | 63 => do
    noData1
    return .dsBpermute (← result 1) address (← data0 1) offset
  | 77 => do
    noData1
    noResult
    return .dsWrite64 address (← data0 2) offset
  | 79 => write2 2 512
  | 84 => narrowWrite false true
  | 85 => narrowWrite true true
  | 55 => read2 1 4
  | 56 => read2 1 256
  | 118 => read 2
  | 119 => read2 2 8
  | 120 => read2 2 512
  | 223 => write 4
  | 227 => do
    requireGfx950 target "ds_read_b64_tr_b16"
    noData
    return .dsReadTr16 target (← result 2) address offset
  | 226 => do
    requireGfx950 target "ds_read_b64_tr_b8"
    noData
    return .dsReadTr8 target (← result 2) address offset
  | 255 => read 4
  | 45 => atomic .swap true
  | op =>
    if let some form := dsNarrowLoad? target op then
      noData
      return .narrowLoad form (← result 1) (.lds address offset)
    if let some operation := dsAtomic? target op then return (← atomic operation false)
    if let some operation := dsAtomic? target (op - 32) then
      if 32 ≤ op then return (← atomic operation true)
    .error s!"DS opcode {op}"

/-- Flat and global memory. `NT` of an atomic operation must be zero. SC[0] asks it for the result and SC[1]
widens its scope (see `mubuf`). -/
def flat (target : Target) (word high : Nat) : Result Instr := do
  let op := field word 18 7
  let isAtomic := (atomicOp? target op).isSome || (wideAtomicOp? target op).isSome
  let returns := isAtomic && field word 16 1 == 1
  require (field word 13 1 == 0) "FLAT flags"
  -- See `mubuf` for the cache controls of loads and stores.
  require (!isAtomic || field word 17 1 == 0) "FLAT flags"
  let accumulator := field high 23 1 == 1
  let base := field high 16 7
  let isGlobal := field word 14 2 == 2
  let address : Address ←
    if isGlobal then do
      let value := field word 0 13
      let offset : Int := if value < 2 ^ 12 then value else value - 2 ^ 13
      if base == 127 then pure (.global (← tuple 2 (field high 0 8)) offset)
      else
        -- LLVM excludes EXEC from the register class of this operand.
        require (base != execReg) "global base in EXEC"
        pure (.globalBase (← sdst64 base) (field high 0 8) offset)
    else do
      require (field word 12 1 == 0) "FLAT offset"
      require (base == 0) "FLAT scalar address"
      pure (.flat target (← tuple 2 (field high 0 8)) (field word 0 12))
  let result (count : Nat) := tuple count (field high 24 8) accumulator
  let data (count : Nat) := tuple count (field high 8 8) accumulator
  let load := require (field high 8 8 == 0) "data operand of a FLAT load"
  let store := require (field high 24 8 == 0) "destination of a FLAT store"
  if 20 ≤ op && op ≤ 23 then
    load
    let count := if op == 22 then 3 else if op == 23 then 4 else op - 19
    return .load count (← result count) address
  if 28 ≤ op && op ≤ 31 then
    store
    let count := if op == 30 then 3 else if op == 31 then 4 else op - 27
    return .store count (← data count) address
  if let some form := narrowLoad? target op then
    load
    return .narrowLoad form (← result 1) address
  if let some (short, upper) := narrowStore? op then
    store
    return .narrowStore short upper (← data 1) address
  if let some operation := atomicOp? target op then
    unless returns do store
    return (← atomic operation returns data (result 1) address)
  if let some operation := wideAtomicOp? target op then
    unless returns do store
    let first ← data (if operation = .cmpswap then 4 else 2)
    return .wideAtomic operation (← if returns then some <$> result 2 else pure none) address first
      (if operation = .cmpswap then first + 2 else first)
  .error s!"FLAT opcode {op}"

/-- Scratch memory at a constant offset, without address registers. -/
def scratch (word high : Nat) : Result Instr := do
  require (field word 14 2 == 1) "FLAT segment"
  require (field word 13 1 == 0 && field word 16 2 == 0 && field word 25 1 == 0) "scratch flags"
  require (field high 16 7 == 127 && field high 0 8 == 0) "scratch address register"
  let offset := field word 0 13
  require (offset < 2 ^ 12 && offset % 4 == 0) s!"scratch offset {offset}"
  let accumulator := field high 23 1 == 1
  let load (count : Nat) : Result Instr := do
    require (field high 8 8 == 0) "data operand of a scratch load"
    return .scratchLoad count (← tuple count (field high 24 8) accumulator) (offset / 4)
  let store (count : Nat) : Result Instr := do
    require (field high 24 8 == 0) "destination of a scratch store"
    return .scratchStore count (← tuple count (field high 8 8) accumulator) (offset / 4)
  match field word 18 7 with
  | 20 => load 1
  | 21 => load 2
  | 22 => load 3
  | 23 => load 4
  | 28 => store 1
  | 29 => store 2
  | 30 => store 3
  | 31 => store 4
  | op => .error s!"scratch opcode {op}"

/-- One instruction and its size in words. `rest` holds the words after `word`. -/
def instruction (target : Target) (word : Nat) (rest : List Nat) : Result (Instr × Nat) := do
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
  let vectorSdwa := field word 0 9 == 249
  /- SDWA and DPP put their controls in the second word. -/
  let vectorControl := field word 0 9 == 249 || field word 0 9 == 250
  if field word 23 9 = 0b101111111 then return (← sopp word, 1)
  else if field word 23 9 = 0b101111110 then short scalarLiteral sopc
  else if field word 23 9 = 0b101111101 then short (field word 0 8 == 255) (sop1 target)
  else if field word 23 9 = 0b101110100 then long setreg
  else if field word 28 4 = 0b1011 then return (← sopk word, 1)
  else if field word 30 2 = 0b10 then short scalarLiteral (sop2 target)
  else if field word 25 7 = 0b0111111 then short (vectorLiteral || vectorControl) (vop1 target)
  else if field word 25 7 = 0b0111110 then short (vectorLiteral || vectorSdwa) vopc
  else if field word 31 1 = 0 then
    short (vectorLiteral || vectorControl || field word 25 6 == 23) (vop2 target)
  else if field word 16 16 = 0b1101001110101100 then
    match rest with
    | high :: second :: secondHigh :: _ => return (← scaledMatrix target word high second secondHigh, 4)
    | _ => .error "truncated instruction"
  else if field word 23 9 = 0b110100111 then long (vop3p target)
  else if field word 26 6 = 0b110100 then long (vop3 target)
  else if field word 26 6 = 0b110000 then long smem
  else if field word 26 6 = 0b111000 then long (mubuf target)
  else if field word 26 6 = 0b110110 then long (ds target)
  else if field word 26 6 = 0b110111 then
    if field word 14 2 == 1 then long scratch
    else if field word 14 2 == 3 then .error "FLAT segment"
    else long (flat target)
  else .error s!"encoding of {word}"

/-- Decode a straight sequence of words. `skip` counts words that belong to the previous
instruction. The result has one entry per word, empty inside an instruction. -/
def table (target : Target) : (offset skip : Nat) → List Nat → Result (List (Option (Instr × Nat)))
  | _, 0, [] => .ok []
  | offset, _ + 1, [] => .error s!"word {offset}: truncated instruction"
  | offset, skip + 1, _ :: rest => return none :: (← table target (offset + 1) skip rest)
  | offset, 0, word :: rest =>
    match instruction target word rest with
    | .error message => .error s!"word {offset}: {message}"
    | .ok entry => return some entry :: (← table target (offset + 1) (entry.2 - 1) rest)

/-- Decoded words before the `MODE` register is taken into account. Float instructions have the meaning of
`Mode.standard` and `S_SETREG_IMM32_B32` faults. This is no program: `codeInMode` gives that. -/
structure Unmoded where
  entries : List (Option (Instr × Nat))
  deriving DecidableEq

def code (target : Target) (words : List Nat) : Result Unmoded := do
  return ⟨← table target 0 0 words⟩

/-- The program of a decoded table. Entering the middle of an instruction has no meaning. -/
def program (entries : List (Option (Instr × Nat))) : Program := fun pc => entries[pc]?.join

end AMDGPU.Decode
