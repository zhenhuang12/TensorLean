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
