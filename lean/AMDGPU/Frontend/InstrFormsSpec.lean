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
They choose the caches the access uses. The memory model allows for every choice. Bit 18 tells `BUFFER_WBL2`
(opcode 40) from `BUFFER_INV` (opcode 41), which act on the caches alone. -/
def CacheControl (words : List Nat) (bit : Nat) : Prop :=
  (words.headD 0 / 2 ^ 26 = 0x38 ∧ bit ∈ [14, 15, 17]) ∨ (words.headD 0 / 2 ^ 26 = 0x37 ∧ bit ∈ [16, 17, 25]) ∨
    (words.headD 0 / 2 ^ 26 = 0x38 ∧ words.headD 0 / 2 ^ 19 % 64 = 20 ∧ bit = 18)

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
  ([0xe0502000, 0x80000000], "word 1: MUBUF flags"),
  ([0xe0501000, 0x80200000], "word 1: MUBUF reserved bits"),
  ([0xc0030000, 0x00000000], "word 1: SMEM flags"),
  ([0xd86d0000, 0x00000000], "word 1: DS on GDS"),
  ([0xd86c0000, 0x00000100], "word 1: data operands of a DS load"),
  ([0xd8180000, 0x00000000], "word 1: DS opcode 12"),
  ([0x7e0802fa, 0xff012802], "word 1: DPP bound control, modifiers or reserved bits"),
  ([0x7e0802fa, 0xf7092802], "word 1: DPP bank or row mask"),
  ([0x2607d8f9, 0x06050d1e], "word 1: SDWA padding or output modifiers"),
  ([0xd1ff8000, 0x00000000], "word 1: VOP3 modifiers"),
  -- V_ADD_F64 and V_MUL_F64 have no third operand to negate.
  ([0xd2800004, 0x80021106], "word 1: negated third operand"),
  ([0xd2810004, 0x8001e506], "word 1: negated third operand"),
  ([0xd3e00100, 0x00000000], "word 1: MFMA broadcast controls"),
  ([0xc4000000, 0x00000000], "word 1: encoding of 3288334336")]

end AMDGPU.Frontend
