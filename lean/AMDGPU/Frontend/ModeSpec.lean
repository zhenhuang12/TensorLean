import AMDGPU.Frontend.Kernel
import AMDGPU.Lowering.Descriptor

/-!
Expected use of the `MODE` register. `Decode.code` decodes words without it and has a result that is no program.
A program comes from `Decode.codeInMode`, whose mode is part of the descriptor that is read and of the launch
interface. No proofs are imported.
-/

namespace AMDGPU.Frontend

open Decode (Mode)

/-- The `MODE` register after an instruction. -/
def modeAfter : Instr → Mode → Mode
  | .setMode offset width value _, mode => mode.set offset width value
  -- `GPR_IDX_EN`.
  | .indexOn _, mode => mode.set 27 1 1
  | _, mode => mode

/-- Every word has one mode, in whatever way execution reaches it. Words 0 and 64, where the firmware enters,
have the mode of the descriptor. An instruction leaves its successors the mode in which it runs, unless it sets
another one. Each instruction of the program is the decoded one with the meaning it has in its mode. -/
def ModedExpected : Prop :=
  ∀ (target : Target) (mode : Mode) (words : List Nat) (table : Table),
    Decode.codeInMode target mode words = .ok table →
    ∃ (raw : Table) (modeAt : Nat → Mode), Decode.code target words = .ok ⟨raw⟩ ∧
      table.length = words.length ∧ modeAt 0 = mode ∧ modeAt 64 = mode ∧
      ∀ pc, (Decode.program raw pc = none ∧ Decode.program table pc = none) ∨
        ∃ instr own size, Decode.program raw pc = some (instr, size) ∧
          Decode.inMode (Decode.namedVgprs raw) (modeAt pc) instr = .ok own ∧ Decode.program table pc = some (own, size) ∧
          ∀ next ∈ own.successors (pc + size), (Decode.program table next).isSome →
            modeAt next = modeAfter instr (modeAt pc)

/-- The mode in the launch interface is that of `COMPUTE_PGM_RSRC1`, the word at byte 48. -/
def AbiModeExpected : Prop :=
  ∀ (descriptor : List Nat) (align lds : Nat) (abi : Lowering.Abi),
    Lowering.Abi.ofDescriptor descriptor align lds = .ok abi →
    ∃ rsrc1, descriptor[12]? = some rsrc1 ∧ abi.mode = .ofDescriptor rsrc1 ∧
      (rsrc1 / 2 ^ 16 % 4 = 0 ∨ rsrc1 / 2 ^ 16 % 4 = 3)

/-! ### Every instruction in every mode

The tables below follow `docs/amdgpu/evidence/flush-mode.md`. They name every kind of instruction, so that a new one
has to be entered, and do not refer to the rules of the decoder. -/

/-- What a field of `MODE` makes of an instruction. -/
inductive ModeRule
  | same
  | becomes (instr : Instr)
  | rejected

def ModeRule.meaning : ModeRule → Instr → Option Instr
  | .same, instr => some instr
  | .becomes other, _ => some other
  | .rejected, _ => none

def zeroOperand : FSrc := ⟨.scalar (.lit 0), false⟩
def zeroPair : PkSrc := ⟨zeroOperand, zeroOperand⟩
/-- A register and the next one, without modifiers. -/
def pairOperand (register : VReg) : PkSrc := ⟨⟨.vgpr register, false⟩, ⟨.vgpr (register + 1), false⟩⟩

/-- `FP_DENORM[1:0] = 0`: binary32 operands and results are flushed. -/
def flushRule : Instr → ModeRule
  | .fop1 target .floor dst a => .becomes (.flush target (.one .floor) dst a zeroOperand zeroOperand)
  | .fop1 target .ceil dst a => .becomes (.flush target (.one .ceil) dst a zeroOperand zeroOperand)
  | .fop1 target .trunc dst a => .becomes (.flush target (.one .trunc) dst a zeroOperand zeroOperand)
  | .fop1 target .rndne dst a => .becomes (.flush target (.one .rndne) dst a zeroOperand zeroOperand)
  -- The result for a denormal is the same or depends on the mode of binary16.
  | .fop1 _ .cvtF32I32 .. | .fop1 _ .cvtF32U32 .. | .fop1 _ .cvtI32F32 .. | .fop1 _ .cvtU32F32 ..
  | .fop1 _ .cvtF16F32 .. | .fop1 _ .cvtF32F16 .. => .same
  | .fop1 _ .cvtF32Bf16 .. => .rejected
  | .fop2 target op dst a b => .becomes (.flush target (.two op false) dst a b zeroOperand)
  | .fop3 target op dst a b c => .becomes (.flush target (.three op false) dst a b c)
  | .fclamp2 target op dst a b => .becomes (.flush target (.two op true) dst a b zeroOperand)
  | .fclamp3 target op dst a b c => .becomes (.flush target (.three op true) dst a b c)
  | .addDpp target dst a b select => .becomes (.fop2Dpp target true false .add dst a b select)
  | .fop2Dpp target _ keep op dst a b select => .becomes (.fop2Dpp target true keep op dst a b select)
  | .fmaMix target _ dst a b c => .becomes (.fmaMix target true dst a b c)
  | .pk2 target op dst a b => .becomes (.flushPacked target (.two op) dst (pairOperand a) (pairOperand b) zeroPair)
  | .pkFma target dst a b c =>
    .becomes (.flushPacked target .fma dst (pairOperand a) (pairOperand b) (pairOperand c))
  | .pkSel2 target op dst a b => .becomes (.flushPacked target (.two op) dst a b zeroPair)
  | .pkSelFma target dst a b c => .becomes (.flushPacked target .fma dst a b c)
  | .divScale target dst mask a b c => .becomes (.flushScale target dst mask a b c)
  | .divFmas target dst a b c => .becomes (.flushFmas target dst a b c)
  | .divFixup target dst a b c => .becomes (.flush target .divFixup dst ⟨a, false⟩ ⟨b, false⟩ ⟨c, false⟩)
  | .cvtF32F64 target _ dst a => .becomes (.cvtF32F64 target true dst a)
  | .cvtF64F32 target _ dst a => .becomes (.cvtF64F32 target true dst a)
  | .vcmp (.i32 _) .. | .vcmp (.u32 _) .. | .vcmp (.u16 _) .. => .same
  | .vcmp op dst a b => .becomes (.flushCompare op dst ⟨a, false, false⟩ ⟨b, false, false⟩)
  | .vcmpSign op dst a b => .becomes (.flushCompare op dst a b)
  | .vcmpSdwa (.i32 _) .. | .vcmpSdwa (.u32 _) .. | .vcmpSdwa (.u16 _) .. => .same
  | .vcmpSdwa .. => .rejected
  | .vop2 (.cvtPkBf16 target) dst a b => .becomes (.vop2 (.cvtPkBf16Flush target) dst a b)
  | .vop2 (.cvtPkBf16Flush _) .. | .vop2 (.cvtPkBf16Clamp _) .. => .rejected
  | .vop2 .. => .same
  | .sdwa (.cvtPkBf16 _) .. | .sdwa (.cvtPkBf16Flush _) .. | .sdwa (.cvtPkBf16Clamp _) .. => .rejected
  | .sdwa .. => .same
  | .cvtSdwa _ .floor .. | .cvtSdwa _ .ceil .. | .cvtSdwa _ .trunc .. | .cvtSdwa _ .rndne ..
  | .cvtSdwa _ .cvtF32Bf16 .. => .rejected
  | .cvtSdwa .. => .same
  | .packFp8 .. | .packBf8 .. | .unpackFp8 .. => .rejected
  | .atomic (.addF32 _) .. => .rejected
  | .atomic .. => .same
  -- Only the factors are flushed, and only binary32 ones.
  | .matrix target ⟨.f32, large, deep, clamp⟩ dst a b c =>
    .becomes (.matrix target ⟨.f32Flush, large, deep, clamp⟩ dst a b c)
  | .matrix .. => .same
  -- Instructions that have their mode already.
  | .flush .. | .flushCompare .. | .flushPacked .. | .flushScale .. | .flushFmas .. | .movIndexed .. => .rejected
  | .nop .. | .cacheControl .. | .branch .. | .endpgm .. | .barrier .. | .waitcnt .. | .smov .. | .smov64 .. | .sop2 ..
  | .sand64 .. | .scselect64 .. | .scmpEqU32 .. | .sload .. | .readfirstlane .. | .vop1 .. | .vop3 ..
  | .vcmpGtI32 .. | .vcndmask .. | .movDpp .. | .bufferLoad .. | .bufferStore .. | .dsWrite64 .. | .dsRead32 ..
  | .cbranch .. | .waitLgkm .. | .waitBoth .. | .sop1 .. | .saddCarry .. | .sshift64 .. | .scmp64 ..
  | .saveexec .. | .sop64 .. | .scselect32 .. | .scmp .. | .readlane .. | .writelane .. | .approx ..
  | .madU64 .. | .pkMov .. | .permlane32Swap .. | .permlane16Swap .. | .vmov64 .. | .lshlAdd64 .. | .vcmp64 ..
  | .f64 .. | .f64Scale .. | .f64Fmas .. | .vcmpLtF64 .. | .f64Ldexp .. | .cvtIntF64 .. | .cvtF64Int ..
  | .vcmpF64 .. | .f16 .. | .pkF16 .. | .ldsLoad .. | .setMode .. | .cndmaskSdwa .. | .movDppRows ..
  | .cndmaskSign .. | .movDppKeep .. | .indexOn .. | .sloadOffset .. | .dsPermute .. | .madConst .. | .mfma ..
  | .matrixScaled .. | .bufferStores .. | .dsRead .. | .dsWrite .. | .dsReadTr16 .. | .dsReadTr8 ..
  | .dsBpermute .. | .scratchLoad .. | .scratchStore .. | .trap .. | .smovSharedBase .. | .snot64 .. | .sff1 ..
  | .mbcnt .. | .addCarry .. | .shift64 .. | .madI64 .. | .load .. | .store .. | .narrowLoad ..
  | .narrowStore .. | .wideAtomic .. => .same

/-- Whether a result depends on `IEEE` or `DX10_CLAMP`: minima and maxima do for a NaN, and clamps. -/
def dependsOnIeee : Instr → Bool
  | .fop2 _ .max .. | .fop2 _ .min .. | .fop2Dpp _ _ _ .max .. | .fop2Dpp _ _ _ .min .. => true
  | .fop2 .. | .fop2Dpp .. => false
  | .fop3 _ .fma .. => false
  | .fop3 .. | .fclamp2 .. | .fclamp3 .. => true
  | .f64 _ .max .. | .f64 _ .min .. => true
  | .f64 .. => false
  | .f16 _ .max .. | .f16 _ .min .. | .pkF16 _ .max .. | .pkF16 _ .min .. => true
  | .f16 .. | .pkF16 .. => false
  | .nop .. | .cacheControl .. | .branch .. | .endpgm .. | .barrier .. | .waitcnt .. | .smov .. | .smov64 .. | .sop2 ..
  | .sand64 .. | .scselect64 .. | .scmpEqU32 .. | .sload .. | .readfirstlane .. | .vop1 .. | .vop3 ..
  | .vcmpGtI32 .. | .vcndmask .. | .movDpp .. | .bufferLoad .. | .bufferStore .. | .dsWrite64 .. | .dsRead32 ..
  | .cbranch .. | .waitLgkm .. | .waitBoth .. | .sop1 .. | .saddCarry .. | .sshift64 .. | .scmp64 ..
  | .saveexec .. | .sop64 .. | .scselect32 .. | .scmp .. | .readlane .. | .writelane .. | .approx ..
  | .madU64 .. | .pkMov .. | .permlane32Swap .. | .permlane16Swap .. | .vmov64 .. | .lshlAdd64 .. | .vcmp64 ..
  | .f64Scale .. | .f64Fmas .. | .vcmpLtF64 .. | .f64Ldexp .. | .cvtIntF64 .. | .cvtF64Int .. | .vcmpF64 ..
  | .ldsLoad .. | .setMode .. | .cndmaskSdwa .. | .movDppRows .. | .cndmaskSign .. | .movDppKeep ..
  | .indexOn .. | .sloadOffset .. | .dsPermute .. | .madConst .. | .mfma .. | .matrixScaled ..
  | .bufferStores .. | .dsRead .. | .dsWrite .. | .dsReadTr16 .. | .dsReadTr8 .. | .dsBpermute ..
  | .scratchLoad .. | .scratchStore .. | .trap .. | .smovSharedBase .. | .snot64 .. | .sff1 .. | .mbcnt ..
  | .addCarry .. | .shift64 .. | .madI64 .. | .load .. | .store .. | .narrowLoad .. | .narrowStore ..
  | .wideAtomic .. | .fop1 .. | .addDpp .. | .vcmp .. | .divScale .. | .divFmas .. | .divFixup .. | .pk2 ..
  | .pkFma .. | .pkSel2 .. | .pkSelFma .. | .vcmpSign .. | .cvtF32F64 .. | .cvtF64F32 .. | .packBf8 ..
  | .packFp8 .. | .unpackFp8 .. | .flush .. | .flushCompare .. | .flushPacked .. | .flushScale ..
  | .flushFmas .. | .sdwa .. | .cvtSdwa .. | .vcmpSdwa .. | .fmaMix .. | .movIndexed .. | .matrix ..
  | .atomic .. | .vop2 .. => false

/-- `FP16_OVFL = 1`: results of 8 and 16 bits that overflow are clamped. -/
def overflowRule : Instr → ModeRule
  | .packFp8 target _ upper dst a b scale => .becomes (.packFp8 target true upper dst a b scale)
  | .packBf8 target _ upper dst a b => .becomes (.packBf8 target true upper dst a b)
  | .matrix target ⟨.fp8 first second, large, deep, _⟩ dst a b c =>
    .becomes (.matrix target ⟨.fp8 first second, large, deep, true⟩ dst a b c)
  | .matrix .. | .mfma .. => .rejected
  | .matrixScaled target form dst a b c scaleA scaleB =>
    .becomes (.matrixScaled target ⟨form.format, form.large, form.deep, true⟩ dst a b c scaleA scaleB)
  | .vop2 (.cvtPkBf16 target) dst a b => .becomes (.vop2 (.cvtPkBf16Clamp target) dst a b)
  | .vop2 (.cvtPkF16F32 _) .. | .fop1 _ .cvtF16F32 .. | .cvtSdwa _ .cvtF16F32 .. | .f16 .. | .pkF16 .. => .rejected
  | .vop2 .. | .fop1 .. | .cvtSdwa .. | .sdwa .. => .same
  | .nop .. | .cacheControl .. | .branch .. | .endpgm .. | .barrier .. | .waitcnt .. | .smov .. | .smov64 .. | .sop2 ..
  | .sand64 .. | .scselect64 .. | .scmpEqU32 .. | .sload .. | .readfirstlane .. | .vop1 .. | .vop3 ..
  | .vcmpGtI32 .. | .vcndmask .. | .movDpp .. | .bufferLoad .. | .bufferStore .. | .dsWrite64 .. | .dsRead32 ..
  | .cbranch .. | .waitLgkm .. | .waitBoth .. | .sop1 .. | .saddCarry .. | .sshift64 .. | .scmp64 ..
  | .saveexec .. | .sop64 .. | .scselect32 .. | .scmp .. | .readlane .. | .writelane .. | .approx ..
  | .madU64 .. | .pkMov .. | .permlane32Swap .. | .permlane16Swap .. | .vmov64 .. | .lshlAdd64 .. | .vcmp64 ..
  | .f64 .. | .f64Scale .. | .f64Fmas .. | .vcmpLtF64 .. | .f64Ldexp .. | .cvtIntF64 .. | .cvtF64Int ..
  | .vcmpF64 .. | .ldsLoad .. | .setMode .. | .cndmaskSdwa .. | .movDppRows .. | .cndmaskSign ..
  | .movDppKeep .. | .indexOn .. | .sloadOffset .. | .dsPermute .. | .madConst .. | .bufferStores ..
  | .dsRead .. | .dsWrite .. | .dsReadTr16 .. | .dsReadTr8 .. | .dsBpermute .. | .scratchLoad ..
  | .scratchStore .. | .trap .. | .smovSharedBase .. | .snot64 .. | .sff1 .. | .mbcnt .. | .addCarry ..
  | .shift64 .. | .madI64 .. | .load .. | .store .. | .narrowLoad .. | .narrowStore .. | .wideAtomic ..
  | .fop2 .. | .fop3 .. | .fclamp2 .. | .fclamp3 .. | .addDpp .. | .vcmp .. | .divScale .. | .divFmas ..
  | .divFixup .. | .pk2 .. | .pkFma .. | .pkSel2 .. | .pkSelFma .. | .vcmpSign .. | .cvtF32F64 ..
  | .cvtF64F32 .. | .unpackFp8 .. | .flush .. | .flushCompare .. | .flushPacked .. | .flushScale ..
  | .flushFmas .. | .vcmpSdwa .. | .fop2Dpp .. | .fmaMix .. | .movIndexed .. | .atomic .. => .same

/-- `GPR_IDX_EN = 1`: only moves from a VGPR are modeled. -/
def indexRule (vgprs : Nat) : Instr → ModeRule
  | .vop1 .mov dst (.vgpr src) =>
    if dst < accReg ∧ src < accReg then .becomes (.movIndexed vgprs dst src) else .rejected
  | .indexOn _ | .setMode .. | .nop _ | .cacheControl _ => .same
  | _ => .rejected

/-- `S_SETREG` has a meaning in every mode that is modeled, since the modes behind it follow it. -/
def resolvedMode : Instr → Option Instr
  | .setMode offset width value _ => some (.setMode offset width value true)
  | _ => none

/-- The instruction that a mode makes of one, or none. Rounding is to nearest even, and denormals of 16 and 64 bits
are kept. -/
def meaningIn (vgprs : Nat) (mode : Mode) (instr : Instr) : Option Instr :=
  let bits (low count : Nat) : Nat := mode / 2 ^ low % 2 ^ count
  if bits 27 1 = 1 then resolvedMode instr <|> (indexRule vgprs instr).meaning instr
  else if bits 0 4 = 0 ∧ bits 6 2 = 3 ∧ (bits 8 2 = 3 ∨ dependsOnIeee instr = false) then
    resolvedMode instr <|>
      ((if bits 23 1 = 1 then overflowRule instr else .same).meaning instr).bind fun own =>
        if bits 4 2 = 3 then some own
        else if bits 4 2 = 0 then (flushRule own).meaning own
        else none
  else none

/-- The decoder gives every instruction this meaning in every mode, and rejects it where there is none. -/
def InModeExpected : Prop :=
  ∀ (vgprs : Nat) (mode : Mode) (instr : Instr),
    (Decode.inMode vgprs mode instr).toOption = meaningIn vgprs mode instr

/-! ### Modes that change during a program

`s_setreg_imm32_b32 hwreg(HW_REG_MODE, 4, 2), 0` and the same with 3, `v_add_f32 v2, v0, v1`, `s_branch`,
`s_cbranch_scc0` and `s_endpgm`. -/

def flushOn : List Nat := [0xba000901, 0]
def flushOff : List Nat := [0xba000901, 3]
def addition : Nat := 0x02040300
def ends : Nat := 0xbf810000

/-- The instructions of a program that starts in a mode, and what is said of one that is rejected. -/
def instructions (mode : Mode) (words : List Nat) : Result (List Instr) := do
  return (← Decode.codeInMode .gfx950 mode words).filterMap fun entry => entry.map (·.1)

def kept : Instr := .fop2 .gfx950 .add 2 ⟨.vgpr 0, false⟩ ⟨.vgpr 1, false⟩
def flushedAdd : Instr :=
  .flush .gfx950 (.two .add false) 2 ⟨.vgpr 0, false⟩ ⟨.vgpr 1, false⟩ ⟨.scalar (.lit 0), false⟩

/-- The same words are two programs in two modes, and `S_SETREG` changes the instructions behind it. A branch
into code with another mode is rejected with its place. So is a program whose word 64 is behind a change that
firmware with preloaded arguments skips. -/
def ModeChangesExpected : Prop :=
  instructions .standard [addition, ends] = .ok [kept, .endpgm] ∧
  instructions 0x3c0 [addition, ends] = .ok [flushedAdd, .endpgm] ∧
  instructions .standard (addition :: flushOn ++ addition :: flushOff ++ [addition, ends]) =
    .ok [kept, .setMode 4 2 0 true, flushedAdd, .setMode 4 2 3 true, kept, .endpgm] ∧
  errorOf (instructions .standard (addition :: flushOn ++ [0xbf84fffc, ends])) =
    some "word 3: branch into another mode" ∧
  errorOf (instructions .standard (flushOn ++ List.replicate 62 0xbf800000 ++ [ends])) =
    some "word 64: entered in the mode of the descriptor and in another one"

/-- `S_SETREG_IMM32_B32` with the second word `value`. Its immediate has the register in bits 0 to 5, the first bit in 6 to 10
and the width minus one in 11 to 15. Only `MODE` is written, with a value that fits, and only in the bits 0 to 7 of the
rounding and denormal modes or in bit 23, `FP16_OVFL`. Everything else is rejected. -/
def SetregExpected : Prop :=
  ∀ (target : Target) (word value : Nat) (rest : List Nat) (entry : Instr × Nat), word / 2 ^ 23 % 2 ^ 9 = 0b101110100 →
    let register := word % 2 ^ 6
    let offset := word / 2 ^ 6 % 2 ^ 5
    let width := word / 2 ^ 11 % 2 ^ 5 + 1
    (Decode.instruction target word (value :: rest) = .ok entry ↔
      word / 2 ^ 16 % 2 ^ 7 = 0 ∧ register = 1 ∧ (offset + width ≤ 8 ∨ offset = 23 ∧ width = 1) ∧ value < 2 ^ width ∧
        entry = (.setMode offset width value false, 2))

/-- A write of bit 8, `DX10_CLAMP`, of bits 7 and 8, of bit 9, `IEEE`, or of an exception bit has no program, and neither has one of
another register. A write of bit 23 has one. -/
def SetregRefusalsExpected : Prop :=
  errorOf (instructions .standard [0xba000201, 0, ends]) = some "word 0: MODE bits 8 to 8" ∧
  errorOf (instructions .standard [0xba0009c1, 0, ends]) = some "word 0: MODE bits 7 to 8" ∧
  errorOf (instructions .standard [0xba000241, 0, ends]) = some "word 0: MODE bits 9 to 9" ∧
  errorOf (instructions .standard [0xba000301, 0, ends]) = some "word 0: MODE bits 12 to 12" ∧
  errorOf (instructions .standard [0xba000002, 0, ends]) = some "word 0: hardware register 2" ∧
  instructions .standard [0xba0005c1, 1, ends] = .ok [.setMode 23 1 1 true, .endpgm]

/-! ### Refusals -/

/-- A mode with another rounding, with flushed binary16 and binary64 numbers, or in which only operands or only
results are flushed has no program. A minimum has none without `IEEE`. The last words are
`v_mfma_f32_16x16x4_f32`, whose factors honor the mode, so it is another operation when denormals are
flushed. -/
def ModeRefusalsExpected : Prop :=
  (∀ mode ∈ [0x3f1, 0x3f4, 0x3b0, 0x3d0, 0x3e0], (instructions mode [addition, ends]).isOk = false) ∧
  instructions 0x0c0 [addition, ends] = .ok [flushedAdd, .endpgm] ∧
  errorOf (instructions 0x0c0 [0x14040300, ends]) =
    some "word 0: minimum, maximum or clamp without IEEE and DX10_CLAMP" ∧
  (instructions 0x3c0 [0xd3c50008, 0x04220902, ends]).map (·.head?.map fun
      | .matrix _ form .. => form.format
      | _ => .f16) = .ok (some .f32Flush)

/-- `v_add_f32_dpp` with bound control 1 and `v_subrev_f32_dpp` with bound control 0 are operations that flush in a
mode that flushes. -/
def DppModeExpected : Prop :=
  instructions 0x3c0 [0x020206fa, 0xff094302, 0x060206fa, 0xff005502, ends] =
    .ok [.fop2Dpp .gfx950 true false .add 1 2 3 .rowBcast31,
      .fop2Dpp .gfx950 true true .subrev 1 2 3 (.quadPerm 1 1 1 1), .endpgm] ∧
  instructions .standard [0x020206fa, 0xff094302, 0x060206fa, 0xff005502, ends] =
    .ok [.addDpp .gfx950 1 2 3 .rowBcast31, .fop2Dpp .gfx950 false true .subrev 1 2 3 (.quadPerm 1 1 1 1), .endpgm]

/-! ### VGPR indexing

`s_set_gpr_idx_on s9, gpr_idx(SRC0)`, `v_mov_b32 v7, v2`, `s_nop 0` and `s_set_gpr_idx_off`. -/

def indexOn : Nat := 0xbf110109
def indexOff : Nat := 0xbf9c0000
def move : Nat := 0x7e0e0302

/-- Only the moves between the two instructions are indexed, up to the last register that the code names. Any other
vector instruction there is rejected, and so is a branch out of that part. -/
def IndexingExpected : Prop :=
  instructions .standard [move, indexOn, move, 0xbf800000, indexOff, move, ends] =
    .ok [.vop1 .mov 7 (.vgpr 2), .indexOn (.reg 9), .movIndexed 8 7 2, .nop 1, .setMode 27 1 0 true,
      .vop1 .mov 7 (.vgpr 2), .endpgm] ∧
  errorOf (instructions .standard [indexOn, addition, indexOff, ends]) =
    some "word 1: instruction with VGPR indexing" ∧
  errorOf (instructions .standard [indexOn, 0xbf820001, indexOff, ends]) =
    some "word 1: branch into another mode"

/-- Section 6.6: the index comes from the low byte of the operand and stays in `M0`, whose bits 12 to 15 name the
indexed operands. The other bits of `M0` stay. A move then takes the register that is so much further. -/
def IndexedMoveExpected : Prop := ∀ (r : Regs) (source : SSrc) (limit dst src next : Nat),
  ∃ m0 : Word, (Instr.indexOn source).effect r next = .regs [.s 124 m0] next ∧
    m0.toNat % 2 ^ 8 = (r.ssrc source).toNat % 2 ^ 8 ∧ m0.toNat / 2 ^ 12 % 2 ^ 4 = 1 ∧
    m0.toNat / 2 ^ 8 % 2 ^ 4 = (r.sgpr 124).toNat / 2 ^ 8 % 2 ^ 4 ∧
    m0.toNat / 2 ^ 16 = (r.sgpr 124).toNat / 2 ^ 16 ∧
    (Instr.movIndexed limit dst src).effect (r.set (.s 124 m0)) next =
      let index := src + (r.ssrc source).toNat % 2 ^ 8
      if index < limit then .regs [.v dst (r.set (.s 124 m0)).exec (r.vgpr index)] next else .fault

end AMDGPU.Frontend
