import AMDGPU.Frontend.Decode
import AMDGPU.Frontend.Mode

/-!
Decoding for a given `MODE` register (section 6.4). `Decode.code` gives float instructions the meaning they
have with denormals kept, rounding to nearest even, `IEEE` and `DX10_CLAMP` set and `FP16_OVFL` clear. A kernel
descriptor can start a wave in another mode, and `S_SETREG_IMM32_B32` changes it. `codeInMode` finds the mode of
every instruction, checks that all branches agree with it, and replaces the instructions that depend on it.
-/

namespace AMDGPU.Decode

namespace Mode

def set (mode : Mode) (offset width value : Nat) : Mode :=
  mode - 2 ^ offset * field mode offset width + 2 ^ offset * value

end Mode

/-- An instruction with binary32 denormals flushed. -/
def flushed (own : Instr) : Result Instr :=
  match own with
  | .fop1 _ .cvtF32Bf16 .. => .error "BF16 conversion with flushed denormals"
  | .fop1 target op dst a => return match op with
    | .floor | .ceil | .trunc | .rndne => .flush target (.one op) dst a ⟨zero, false⟩ ⟨zero, false⟩
    -- Both devices convert denormals in every mode.
    | _ => .fop1 target op dst a
  | .vop2 op dst a b => match op with
    | .cvtPkBf16 target => return .vop2 (.cvtPkBf16Flush target) dst a b
    | .cvtPkBf16Clamp _ => .error "conversion with flushed denormals and FP16_OVFL"
    | .cvtPkBf16Flush _ => .error "instruction that already has a mode"
    | op => return .vop2 op dst a b
  | .sdwa op dst a b place => do
    require (!(op matches .cvtPkBf16 _ | .cvtPkBf16Flush _ | .cvtPkBf16Clamp _)) "SDWA with flushed denormals"
    return .sdwa op dst a b place
  | .cvtSdwa target op dst a => do
    require (op matches .cvtF32I32 | .cvtF32U32 | .cvtI32F32 | .cvtU32F32 | .cvtF16F32 | .cvtF32F16)
      "SDWA with flushed denormals"
    return .cvtSdwa target op dst a
  | .vcmpSdwa op dst a b => do
    require (op matches .i32 _ | .u32 _ | .u16 _) "SDWA with flushed denormals"
    return .vcmpSdwa op dst a b
  | .fop2 target op dst a b => return .flush target (.two op false) dst a b ⟨zero, false⟩
  | .fclamp2 target op dst a b => return .flush target (.two op true) dst a b ⟨zero, false⟩
  | .fop3 target op dst a b c => return .flush target (.three op false) dst a b c
  | .fclamp3 target op dst a b c => return .flush target (.three op true) dst a b c
  | .vcmp op dst a b => return match op with
    | .i32 _ | .u32 _ | .u16 _ => .vcmp op dst a b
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
  | .packFp8 .. | .packBf8 .. | .unpackFp8 .. => .error "FP8 conversion with flushed denormals"
  | .addDpp target dst a b select => return .fop2Dpp target true false .add dst a b select
  | .fop2Dpp target _ keep op dst a b select => return .fop2Dpp target true keep op dst a b select
  -- A binary16 number is no binary32 denormal.
  | .fmaMix target _ dst a b c => return .fmaMix target true dst a b c
  | .atomic op result address data compare => do
    require (!(op matches .addF32 _)) "LDS float addition with flushed denormals"
    return .atomic op result address data compare
  -- Section 7.3 (CDNA4: 7.4): products of binary32 factors honor the mode for the factors, all others and the
  -- addend ignore it.
  | .matrix target form dst a b c => return match form.format with
    | .f32 => .matrix target { form with format := .f32Flush } dst a b c
    | _ => .matrix target form dst a b c
  -- Integers, moves, memory, binary64, binary16, and operations that treat denormals alike in every mode.
  | .nop .. | .cacheControl .. | .branch .. | .endpgm .. | .barrier .. | .waitcnt .. | .waitLgkm .. | .waitBoth .. | .smov ..
  | .smov64 .. | .sop1 .. | .sop2 .. | .sop64 .. | .sand64 .. | .snot64 .. | .sff1 .. | .scselect32 ..
  | .scselect64 .. | .scmp .. | .scmpEqU32 .. | .scmp64 .. | .saddCarry .. | .sshift64 .. | .saveexec ..
  | .sload .. | .sloadOffset .. | .smovSharedBase .. | .trap .. | .cbranch .. | .setMode .. | .indexOn ..
  | .readfirstlane .. | .readlane .. | .writelane .. | .vop1 .. | .vop3 .. | .vcmpGtI32 .. | .vcndmask ..
  | .cndmaskSdwa .. | .cndmaskSign .. | .movDpp .. | .movDppRows .. | .movDppKeep .. | .permlane32Swap ..
  | .permlane16Swap .. | .pkMov .. | .vmov64 .. | .lshlAdd64 .. | .shift64 .. | .mbcnt .. | .addCarry ..
  | .madU64 .. | .madI64 .. | .madConst .. | .vcmp64 .. | .approx .. | .f64 .. | .f64Scale .. | .f64Fmas ..
  | .f64Ldexp .. | .vcmpLtF64 .. | .vcmpF64 .. | .cvtIntF64 .. | .cvtF64Int .. | .f16 .. | .pkF16 .. | .mfma ..
  | .matrixScaled .. | .bufferLoad .. | .bufferStore .. | .bufferStores .. | .load .. | .store ..
  | .narrowLoad .. | .narrowStore .. | .ldsLoad .. | .dsWrite64 .. | .dsRead32 .. | .dsRead .. | .dsWrite ..
  | .dsReadTr16 .. | .dsReadTr8 .. | .dsBpermute .. | .dsPermute .. | .scratchLoad .. | .scratchStore ..
  | .wideAtomic .. => return own
  -- These have their mode already.
  | .flush .. | .flushCompare .. | .flushPacked .. | .flushScale .. | .flushFmas .. | .movIndexed .. =>
    .error "instruction that already has a mode"
where
  zero : VSrc := .scalar (.lit 0)
  pair (register : VReg) : PkSrc := ⟨⟨.vgpr register, false⟩, ⟨.vgpr (register + 1), false⟩⟩

/-- Whether the result for a signaling NaN depends on `IEEE`, or that for any NaN on `DX10_CLAMP`. -/
def needsIeee : Instr → Bool
  | .fclamp2 .. | .fclamp3 .. => true
  | .fop2 _ op _ _ _ => op = .max || op = .min
  | .fop3 _ op _ _ _ _ => op ≠ .fma
  | .f64 _ op _ _ _ _ => op = .max || op = .min
  | .fop2Dpp _ _ _ op _ _ _ _ => op = .max || op = .min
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
  | .fop1 _ .cvtF16F32 _ _ | .cvtSdwa _ .cvtF16F32 _ _ | .vop2 (.cvtPkF16F32 _) .. | .mfma .. =>
    .error "conversion with FP16_OVFL"
  -- The manual clamps "an overflowed FP16 result".
  | .f16 .. | .pkF16 .. => .error "binary16 operation with FP16_OVFL"
  | instr => return instr

/-- The bit of `MODE` that turns VGPR indexing on (section 6.6). -/
def indexBit : Nat := 27

/-- An instruction with VGPR indexing of the first source operand. The code names the VGPRs below `vgprs`. -/
def indexed (vgprs : Nat) : Instr → Result Instr
  | .vop1 .mov dst (.vgpr src) => do
    require (dst < accReg && src < accReg) "VGPR indexing of an accumulation register"
    return .movIndexed vgprs dst src
  | .indexOn src => return .indexOn src
  | .setMode offset width value _ => return .setMode offset width value true
  | .nop states => return .nop states
  | .cacheControl op => return .cacheControl op
  | _ => .error "instruction with VGPR indexing"

/-- The meaning of an instruction in a mode. -/
def inMode (vgprs : Nat) (mode : Mode) (instr : Instr) : Result Instr := do
  if field mode indexBit 1 = 1 then return (← indexed vgprs instr)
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
  | some (.indexOn _, _) :: rest => mode :: modes (mode.set indexBit 1 1) rest
  | _ :: rest => mode :: modes mode rest

/-- One more than the last VGPR that an instruction names. -/
def namedVgprs (entries : List (Option (Instr × Nat))) : Nat :=
  entries.foldl (init := 0) fun count entry => match entry with
    | some (instr, _) => (instr.vregs.filter (· < accReg)).foldl (fun count register => max count (register + 1)) count
    | none => count

/-- Decode a program that starts in `mode` at word 0 or 64. Straight code has the modes of `modes` by construction, and
every branch inside the code must reach the mode it leaves. `Kernel.checkedCode` rejects the other branches. -/
def codeInMode (target : Target) (mode : Mode) (words : List Nat) :
    Result (List (Option (Instr × Nat))) := do
  let entries := (← code target words).entries
  let modes := modes mode entries
  let table := modes.toArray
  let vgprs := namedVgprs entries
  -- Firmware that preloads arguments starts a wave at word 64.
  require (table[64]?.all (· == mode)) "word 64: entered in the mode of the descriptor and in another one"
  (entries.zip modes).zipIdx.mapM fun ((entry, mode), offset) => do
    let some (instr, size) := entry | pure none
    if let some distance := distance? instr then
      let next : Int := offset + size + distance
      require (table[next.toNat]?.all (· == mode)) s!"word {offset}: branch into another mode"
    match inMode vgprs mode instr with
    | .error message => .error s!"word {offset}: {message}"
    | .ok instr => return some (instr, size)

end AMDGPU.Decode
