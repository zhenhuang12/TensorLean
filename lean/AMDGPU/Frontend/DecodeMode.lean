import AMDGPU.Frontend.Decode

/-!
Decoding for a given `MODE` register (section 6.4). `Decode.code` gives float instructions the meaning they
have with denormals kept, rounding to nearest even, `IEEE` and `DX10_CLAMP` set and `FP16_OVFL` clear. A kernel
descriptor can start a wave in another mode, and `S_SETREG_IMM32_B32` changes it. `codeInMode` finds the mode of
every instruction, checks that all branches agree with it, and replaces the instructions that depend on it.
-/

namespace AMDGPU.Decode

/-- The `MODE` register. -/
abbrev Mode := Nat

namespace Mode

/-- The mode that `Decode.code` assumes. -/
def standard : Mode := 0x3f0

/-- `COMPUTE_PGM_RSRC1` of a kernel descriptor (LLVM AMDGPU usage): `FLOAT_ROUND_MODE_32`, `_16_64`,
`FLOAT_DENORM_MODE_32` and `_16_64` from bit 12, `ENABLE_DX10_CLAMP` in 21, `ENABLE_IEEE_MODE` in 23 and
`FP16_OVFL` in 26. -/
def ofDescriptor (rsrc1 : Nat) : Mode :=
  field rsrc1 12 8 + 2 ^ 8 * field rsrc1 21 1 + 2 ^ 9 * field rsrc1 23 1 + 2 ^ 23 * field rsrc1 26 1

def set (mode : Mode) (offset width value : Nat) : Mode :=
  mode - 2 ^ offset * field mode offset width + 2 ^ offset * value

end Mode

/-- An instruction with binary32 denormals flushed. -/
def flushed : Instr → Result Instr
  | .fop1 target op dst a => return match op with
    | .floor | .ceil | .trunc | .rndne => .flush target (.one op) dst a ⟨zero, false⟩ ⟨zero, false⟩
    -- Both devices convert denormals in every mode.
    | _ => .fop1 target op dst a
  | .vop2 (.cvtPkBf16 target) dst a b => return .vop2 (.cvtPkBf16Flush target) dst a b
  | .fop2 target op dst a b => return .flush target (.two op false) dst a b ⟨zero, false⟩
  | .fclamp2 target op dst a b => return .flush target (.two op true) dst a b ⟨zero, false⟩
  | .fop3 target op dst a b c => return .flush target (.three op false) dst a b c
  | .fclamp3 target op dst a b c => return .flush target (.three op true) dst a b c
  | .vcmp op dst a b => return match op with
    | .i32 _ | .u32 _ => .vcmp op dst a b
    | _ => .flushCompare op dst ⟨a, false, false⟩ ⟨b, false, false⟩
  | .vcmpSign op dst a b => return .flushCompare op dst a b
  | .pk2 target op dst a b => return .flushPacked target (.two op) dst (pair a) (pair b) ⟨⟨zero, false⟩, ⟨zero, false⟩⟩
  | .pkFma target dst a b c => return .flushPacked target .fma dst (pair a) (pair b) (pair c)
  | .pkSel2 target op dst a b => return .flushPacked target (.two op) dst a b ⟨⟨zero, false⟩, ⟨zero, false⟩⟩
  | .pkSelFma target dst a b c => return .flushPacked target .fma dst a b c
  | .divScale target dst mask a b c => return .flushScale target dst mask a b c
  | .divFmas target dst a b c => return .flushFmas target dst a b c
  | .divFixup target dst a b c => return .flush target .divFixup dst ⟨a, false⟩ ⟨b, false⟩ ⟨c, false⟩
  | .cvtF32F64 target _ dst a => return .cvtF32F64 target true dst a
  | .cvtF64F32 target _ dst a => return .cvtF64F32 target true dst a
  | .vop2 (.cvtPkBf16Clamp _) .. => .error "conversion with flushed denormals and FP16_OVFL"
  | .packFp8 .. | .packBf8 .. | .unpackFp8 .. => .error "FP8 conversion with flushed denormals"
  | .addDpp .. => .error "DPP addition with flushed denormals"
  | .atomic (.addF32 _) .. => .error "LDS float addition with flushed denormals"
  | instr => return instr
where
  zero : VSrc := .scalar (.lit 0)
  pair (register : VReg) : PkSrc := ⟨⟨.vgpr register, false⟩, ⟨.vgpr (register + 1), false⟩⟩

/-- Whether the result for a signaling NaN depends on `IEEE`, or that for any NaN on `DX10_CLAMP`. -/
def needsIeee : Instr → Bool
  | .fclamp2 .. | .fclamp3 .. => true
  | .fop2 _ op _ _ _ => op = .max || op = .min
  | .fop3 _ op _ _ _ _ => op ≠ .fma
  | .f64 _ op _ _ _ _ => op = .max || op = .min
  | .f16 _ op _ _ _ _ _ | .pkF16 _ op _ _ _ _ => op = .max || op = .min
  | _ => false

/-- An instruction with `FP16_OVFL` set. -/
def clamped : Instr → Result Instr
  | .packFp8 target _ upper dst a b scale => return .packFp8 target true upper dst a b scale
  | .packBf8 target _ upper dst a b => return .packBf8 target true upper dst a b
  | .matrix target form dst a b c => do
    require (form.format matches .fp8 ..) "matrix product with FP16_OVFL"
    return .matrix target { form with clamp := true } dst a b c
  | .matrixScaled target form dst a b c scaleA scaleB =>
    return .matrixScaled target { form with clamp := true } dst a b c scaleA scaleB
  | .vop2 (.cvtPkBf16 target) dst a b => return .vop2 (.cvtPkBf16Clamp target) dst a b
  | .fop1 _ .cvtF16F32 _ _ | .mfma .. => .error "conversion with FP16_OVFL"
  | instr => return instr

/-- The meaning of an instruction in a mode. -/
def inMode (mode : Mode) (instr : Instr) : Result Instr := do
  require (field mode 0 4 == 0) "rounding mode"
  require (field mode 6 2 == 3) "denormal mode of binary16 and binary64"
  require (field mode 8 2 == 3 || !needsIeee instr) "minimum, maximum or clamp without IEEE and DX10_CLAMP"
  let instr ← if field mode 23 1 = 1 then clamped instr else pure instr
  match instr, field mode 4 2 with
  | .setMode offset width value _, _ => return .setMode offset width value true
  | _, 3 => return instr
  | _, 0 => flushed instr
  | _, _ => .error "denormal mode of binary32"

/-- How far a branch goes. -/
def distance? : Instr → Option Int
  | .branch distance | .cbranch _ distance => some distance
  | _ => none

/-- The mode before every word, if it only changed in the order of the code. -/
def modes (mode : Mode) : List (Option (Instr × Nat)) → List Mode
  | [] => []
  | some (.setMode offset width value _, _) :: rest => mode :: modes (mode.set offset width value) rest
  | _ :: rest => mode :: modes mode rest

/-- Decode a program that starts in `mode`. Straight code has the modes of `modes` by construction, and every
branch must reach an instruction with the mode it leaves. -/
def codeInMode (target : Target) (mode : Mode) (words : List Nat) :
    Result (List (Option (Instr × Nat))) := do
  let entries ← code target words
  let modes := modes mode entries
  let table := modes.toArray
  (entries.zip modes).zipIdx.mapM fun ((entry, mode), offset) => do
    let some (instr, size) := entry | pure none
    if let some distance := distance? instr then
      let next : Int := offset + size + distance
      require (table[next.toNat]? == some mode) s!"word {offset}: branch into another mode"
    match inMode mode instr with
    | .error message => .error s!"word {offset}: {message}"
    | .ok instr => return some (instr, size)

end AMDGPU.Decode
