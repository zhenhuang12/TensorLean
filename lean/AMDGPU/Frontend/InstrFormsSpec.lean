import AMDGPU.Frontend.CodeObject
import AMDGPU.Frontend.Decode
import AMDGPU.Frontend.InstrForms

/-!
Expected meaning of single encodings. The instructions in `InstrForms` were read from disassembly text,
so an error in the decoder or in that reading contradicts the statement. No proofs are imported.
-/

namespace AMDGPU.Frontend

open InstrForms

/-- Each encoding is the instruction that its disassembly names, in as many words as listed. -/
def FormsExpected : Prop :=
  ∀ part ∈ captured ++ assembled, ∀ form ∈ part,
    Decode.instruction form.1 (form.2.1.headD 0) form.2.1.tail = .ok (form.2.2, form.2.1.length)

/-- `words` with one bit changed. Bit `32 * k + j` is bit `j` of word `k`. -/
def flipBit (words : List Nat) (bit : Nat) : List Nat :=
  words.modify (bit / 32) (· ^^^ 2 ^ (bit % 32))

/-- Bit `bit` is `SC0`, `SC1` or `NT` of a MUBUF or global access (CDNA3 ISA, sections 13.3.6 and 13.4).
They choose the caches the access uses. The memory model allows for every choice. `BUFFER_WBL2` (opcode 40) and
`BUFFER_INV` (opcode 41) do nothing without `SC1`, so bit 18 tells nothing there, and with it `SC1` has a meaning. -/
def CacheControl (words : List Nat) (bit : Nat) : Prop :=
  (words.headD 0 / 2 ^ 26 = 0x38 ∧ bit ∈ [14, 17]) ∨
    (words.headD 0 / 2 ^ 26 = 0x38 ∧ words.headD 0 / 2 ^ 19 % 64 ≠ 20 ∧ bit = 15) ∨ (words.headD 0 / 2 ^ 26 = 0x37 ∧ bit ∈ [16, 17, 25]) ∨
    (words.headD 0 / 2 ^ 26 = 0x38 ∧ words.headD 0 / 2 ^ 19 % 64 = 20 ∧ words.headD 0 / 2 ^ 15 % 2 = 0 ∧ bit = 18)

instance (words : List Nat) (bit : Nat) : Decidable (CacheControl words bit) := by
  unfold CacheControl; infer_instance

/-- Bit `bit` is in `EXP_CNT` of `S_WAITCNT`. The field counts GDS instructions on gfx942 (CDNA3 ISA, sections
3.1 and 4.4) and is unused on gfx950 (CDNA4 ISA, section 4.4). GDS instructions are rejected, so nothing raises
the counter and no value of the field waits. -/
def ExportCount (words : List Nat) (bit : Nat) : Prop :=
  words.headD 0 / 2 ^ 16 = 0xbf8c ∧ bit ∈ [4, 5, 6]

/-- The priority in `s_setprio` has no effect on registers or memory. With bit 16 changed the instruction is
`s_sleep`, which has none either. -/
def Priority (words : List Nat) (bit : Nat) : Prop := words.headD 0 / 2 ^ 16 = 0xbf8f ∧ bit ∈ [0, 1, 16]

/-- The bits without a meaning for the machine. -/
def NoEffect (words : List Nat) (bit : Nat) : Prop :=
  CacheControl words bit ∨ ExportCount words bit ∨ Priority words bit

instance (words : List Nat) (bit : Nat) : Decidable (NoEffect words bit) := by
  unfold NoEffect ExportCount Priority; infer_instance

/-- No bit is ignored but the cache controls, the export count and the wave priority. An encoding with one other changed bit is rejected or is
another instruction. -/
def ChangedBitExpected : Prop :=
  ∀ part ∈ captured ++ assembled, ∀ form ∈ part, ∀ bit < 32 * form.2.1.length,
    ¬NoEffect form.2.1 bit →
    let changed := flipBit form.2.1 bit
    Decode.instruction form.1 (changed.headD 0) changed.tail ≠ .ok (form.2.2, form.2.1.length)

/-- `s_waitcnt` waits for the same with every export count. -/
def ExportCountExpected : Prop :=
  ∀ target ∈ [Target.gfx950, .gfx942], ∀ count < 8,
    Decode.instruction target (0xbf8c0000 + 16 * count) [] = .ok (.waitcnt (some 0) true, 1) ∧
    Decode.instruction target (0xbf8c0f00 + 16 * count) [] = .ok (.waitcnt (some 0) false, 1) ∧
    Decode.instruction target (0xbf8cc00f + 16 * count) [] = .ok (.waitcnt none true, 1)

/-- Encodings and why they are rejected, after one accepted instruction. -/
def Rejected (target : Target) (cases : List (List Nat × String)) : Prop :=
  ∀ entry ∈ cases, errorOf (Decode.code target (0xbf800000 :: entry.1)) = some entry.2

/-- Instructions of gfx950 that gfx942 does not have. -/
def OnlyGfx950Expected : Prop := Rejected .gfx942 [
  ([0xd2340609, 0xdc1a0e0b], "word 1: v_bitop3 does not exist on gfx942"),
  ([0xd2680042, 0x00032792], "word 1: v_cvt_pk_bf16_f32 does not exist on gfx942"),
  ([0x7e44b524], "word 1: v_permlane32_swap_b32 does not exist on gfx942"),
  ([0xd3b70052, 0x1a023138], "word 1: v_mfma_f32_32x32x16_bf16 does not exist on gfx942"),
  ([0xdbc60000, 0x380000e6], "word 1: ds_read_b64_tr_b16 does not exist on gfx942")]

/-- Opcodes, flags and operands outside the supported set. -/
def UnsupportedFormsExpected : Prop := Rejected .gfx950 [
  ([0xd1e00042], "word 1: truncated instruction"),
  ([0xbfff0000], "word 1: SOPP opcode 127"),
  ([0xbf8cc0ff], "word 1: s_waitcnt with reserved bits"),
  ([0xbf8cc08f], "word 1: s_waitcnt with reserved bits"),
  ([0xbf8c1000], "word 1: s_waitcnt with reserved bits"),
  ([0xbf800010], "word 1: s_nop 16"),
  ([0xe0503000, 0x80000000], "word 1: MUBUF flags"),
  ([0xe0501000, 0x80200000], "word 1: MUBUF reserved bits"),
  ([0xc0030000, 0x00000000], "word 1: SMEM flags"),
  ([0xd86d0000, 0x00000000], "word 1: DS on GDS"),
  ([0xd86c0000, 0x00000100], "word 1: data operands of a DS load"),
  ([0xd8180000, 0x00000000], "word 1: DS opcode 12"),
  ([0x7e0802fa, 0xff192802], "word 1: DPP modifiers or reserved bits"),
  ([0x7e0802fa, 0xaf012802], "word 1: DPP row mask without bound control"),
  ([0x060206fa, 0xff092802], "word 1: DPP row mask or bound control"),
  -- An index for another operand, an indexed buffer access with an offset, and two atomic operations of it.
  ([0xbf110209], "word 1: VGPR indexing of other operands than the first"),
  ([0xbf1101ff, 0x00000003], "word 1: literal VGPR index"),
  ([0xe0502004, 0x80010803], "word 1: offset of an indexed buffer access"),
  ([0xe0482000, 0x80010803], "word 1: MUBUF opcode 18 with an index"),
  ([0xe1082000, 0x80010803], "word 1: MUBUF flags"),
  -- A sign, another result selection or preserved bits of a conversion with SDWA.
  ([0x7e0216f9, 0x000d0602], "word 1: SDWA sign extension"),
  ([0x7e0216f9, 0x00150602], "word 1: SDWA operand modifiers"),
  ([0x7e0216f9, 0x00050502], "word 1: SDWA result selection or second operand"),
  ([0x7e0216f9, 0x00051602], "word 1: SDWA result selection or second operand"),
  ([0x7e020af9, 0x00050602], "word 1: scalar operand 249"),
  ([0x7d580cf9, 0x050d000a], "word 1: SDWA sign extension of an unsigned operand"),
  ([0x7d880cf9, 0x0506000a], "word 1: SDWA on comparison opcode 196"),
  ([0x520406f9, 0x06050402], "word 1: SDWA on VOP2 opcode 41"),
  -- The constants of 16-bit operands have other values than those of 32-bit ones.
  ([0x7d5204f2], "word 1: float constant as a 16-bit integer operand"),
  ([0x7d5204ff, 0x00010000], "word 1: literal wider than its 16-bit operand"),
  ([0xd2a00001, 0x000204f2], "word 1: float constant as a 16-bit integer operand"),
  ([0xd3a00001, 0x0c1204f2], "word 1: constant as a binary16 operand"),
  ([0xd3a00101, 0x1c120702], "word 1: clamp or absolute value of v_fma_mix_f32"),
  ([0xd3a02001, 0x04120702], "word 1: upper half of a binary32 operand"),
  ([0x7e0802fa, 0xf7092802], "word 1: DPP bank or row mask"),
  ([0x2607d8f9, 0x06050d1e], "word 1: SDWA padding or output modifiers"),
  ([0xd1ff8000, 0x00000000], "word 1: VOP3 modifiers"),
  -- V_ADD_F64 and V_MUL_F64 have no third operand to negate.
  ([0xd2800004, 0x80021106], "word 1: negated third operand"),
  ([0xd2810004, 0x8001e506], "word 1: negated third operand"),
  ([0xd3e00100, 0x00000000], "word 1: MFMA broadcast controls"),
  ([0xc4000000, 0x00000000], "word 1: encoding of 3288334336")]

end AMDGPU.Frontend
