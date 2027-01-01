import AMDGPU.Frontend.Captures
import AMDGPU.Frontend.Kernel

/-!
Expected treatment of the modes and register counts in the 64-byte kernel descriptor. Bit positions
and names are from the LLVM AMDGPU usage tables for the descriptor, `compute_pgm_rsrc1` and
`compute_pgm_rsrc3`, the register limits from section 3.6 of the CDNA3 and CDNA4 ISA. They are written
out here without the tables the reader uses, and without importing proofs.
-/

namespace AMDGPU.Frontend

/-- A descriptor that is read starts a wave in a mode of the semantics: rounding to nearest even, denormals of 16
and 64 bits kept, those of 32 bits all kept or all flushed, no fp16 overflow clamp, no `TG_SPLIT`. The result
holds the `MODE` register that the fields of `compute_pgm_rsrc1` give, at the bits of section 6.4. Its counts are the
encoded ones and leave the accumulation registers inside the allocation. -/
def ModesExpected : Prop :=
  ∀ (start bits : Nat) (d : Descriptor), Descriptor.decode start bits = .ok d →
    let rsrc3 := bits / 2 ^ 352 % 2 ^ 32
    let rsrc1 := bits / 2 ^ 384 % 2 ^ 32
    rsrc1 / 2 ^ 12 % 4 = 0 ∧ rsrc1 / 2 ^ 14 % 4 = 0 ∧ (rsrc1 / 2 ^ 16 % 4 = 0 ∨ rsrc1 / 2 ^ 16 % 4 = 3) ∧
    rsrc1 / 2 ^ 18 % 4 = 3 ∧
    d.mode = 2 ^ 4 * (rsrc1 / 2 ^ 16 % 4) + 2 ^ 6 * 3 + 2 ^ 8 * (rsrc1 / 2 ^ 21 % 2) +
      2 ^ 9 * (rsrc1 / 2 ^ 23 % 2) ∧
    rsrc1 / 2 ^ 26 % 2 = 0 ∧ rsrc3 / 2 ^ 16 % 2 = 0 ∧
    d.registers.vgprs = 8 * (rsrc1 % 2 ^ 6 + 1) ∧
    d.registers.sgprs = 8 * (rsrc1 / 2 ^ 6 % 2 ^ 4 + 1) ∧
    d.registers.accumOffset = 4 * (rsrc3 % 2 ^ 6 + 1) ∧
    d.registers.sgprs ≤ 112 ∧ d.registers.accumOffset ≤ d.registers.vgprs

/-- In code that is accepted, every instruction names allocated registers only: `s0` to `s101` below
the six special ones, `VCC`, `M0` and `EXEC`, ordinary registers below `ACCUM_OFFSET`, accumulation registers
between `ACCUM_OFFSET` and the VGPR count, and words of the private segment. -/
def RegistersExpected : Prop :=
  ∀ (k : Kernel) (table : Table), k.checkedCode = .ok table →
    ∀ pc instr size, Decode.program table pc = some (instr, size) →
      let a := k.descriptor.registers
      (∀ r ∈ instr.sregs, r ∈ [106, 107, 124, 126, 127] ∨ r < 102 ∧ r + 6 < a.sgprs) ∧
      ∀ r ∈ instr.vregs,
        r < 256 ∧ r < a.accumOffset ∧ r < a.vgprs ∨
        256 ≤ r ∧ r < 512 ∧ a.accumOffset + (r - 256) < a.vgprs ∨
        512 ≤ r ∧ 4 * (r - 512) + 4 ≤ k.descriptor.privateBytes

/-! ### The captured kernels -/

/-- The descriptor's 64 bytes, at the file offset of `.rodata`. -/
def descriptorOf (file : File) (start : Nat) : Nat := file.field start 64

/-- Each capture, the byte at which its descriptor starts, and the counts from the `.amdhsa_*`
directives and `SGPRBlocks` of the compiler's assembly output. -/
def capturedDescriptors : List (File × Nat × Launch.Allocation) :=
  [(Captures.attnFwd950, 0xa40, { sgprs := 104, vgprs := 256, accumOffset := 252 }),
    (Captures.bwdPreprocess950, 0x700, { sgprs := 104, vgprs := 176, accumOffset := 36 }),
    (Captures.bwdNoncausal950, 0xcc0, { sgprs := 112, vgprs := 376, accumOffset := 256 }),
    (Captures.attnFwd942, 0xa40, { sgprs := 104, vgprs := 256, accumOffset := 256 }),
    (Captures.bwdPreprocess942, 0x700, { sgprs := 104, vgprs := 176, accumOffset := 32 }),
    (Captures.bwdNoncausal942, 0xcc0, { sgprs := 112, vgprs := 432, accumOffset := 256 })]

def CapturedDescriptorsExpected : Prop :=
  ∀ entry ∈ capturedDescriptors,
    (Descriptor.decode entry.2.1 (descriptorOf entry.1 entry.2.1)).map (·.registers) = .ok entry.2.2

def codeAccepted (file : File) : Bool := (file.onlyKernel >>= fun k => k.checkedCode).isOk

/-- The code of every capture passes the checks, with the counts of its own descriptor. -/
def CapturedCodeExpected : Prop :=
  ∀ entry ∈ capturedDescriptors, codeAccepted entry.1 = true

/-! ### Wrong edits -/

/-- `bits` with the `width` bits from `low` replaced by `value`. -/
def withField (bits low width value : Nat) : Nat :=
  bits - bits / 2 ^ low % 2 ^ width * 2 ^ low + value * 2 ^ low

/-- Name, word, lowest bit and width of each mode field, and the values it may have. `ENABLE_DX10_CLAMP` and
`ENABLE_IEEE_MODE` may have both. -/
def modeFields : List (String × Nat × Nat × Nat × List Nat) :=
  [("TG_SPLIT", 352, 16, 1, [0]), ("PRIORITY", 384, 10, 2, [0]), ("FLOAT_ROUND_MODE_32", 384, 12, 2, [0]),
    ("FLOAT_ROUND_MODE_16_64", 384, 14, 2, [0]), ("FLOAT_DENORM_MODE_32", 384, 16, 2, [0, 3]),
    ("FLOAT_DENORM_MODE_16_64", 384, 18, 2, [3]), ("PRIV", 384, 20, 1, [0]),
    ("ENABLE_DX10_CLAMP", 384, 21, 1, [0, 1]), ("DEBUG_MODE", 384, 22, 1, [0]),
    ("ENABLE_IEEE_MODE", 384, 23, 1, [0, 1]), ("BULKY", 384, 24, 1, [0]), ("CDBG_USER", 384, 25, 1, [0]),
    ("FP16_OVFL", 384, 26, 1, [0])]

/-- In every capture, every other value of every mode field is rejected with the field's name. -/
def WrongModesExpected : Prop :=
  ∀ entry ∈ capturedDescriptors, ∀ field ∈ modeFields,
    let (name, word, low, width, values) := field
    ∀ other ∈ (List.range (2 ^ width)).filter (!values.contains ·),
      errorOf (Descriptor.decode entry.2.1
        (withField (descriptorOf entry.1 entry.2.1) (word + low) width other)) =
        some s!"byte {entry.2.1 + 44}: descriptor field {name} is {other}, expected {
          " or ".intercalate (values.map toString)}"

/-- The accepted values of the fields that are free, set in a capture, are read into the mode: those of the CK
kernels, of AITER's assembly and of the captures themselves. -/
def AcceptedModesExpected : Prop :=
  ∀ entry ∈ capturedDescriptors, ∀ mode ∈ [(0, 1, 0x3c0), (0, 0, 0x0c0), (3, 1, 0x3f0)],
    let bits := withField (withField (withField (descriptorOf entry.1 entry.2.1) (384 + 16) 2 mode.1)
      (384 + 21) 1 mode.2.1) (384 + 23) 1 mode.2.1
    (Descriptor.decode entry.2.1 bits).map (·.mode) = .ok mode.2.2

/-- So is every reserved bit of both words. -/
def ReservedBitsExpected : Prop :=
  ∀ entry ∈ capturedDescriptors, ∀ word ∈ [(352, List.range' 6 10 ++ List.range' 17 15),
      (384, List.range' 27 5)], ∀ bit ∈ word.2,
    (Descriptor.decode entry.2.1
      (withField (descriptorOf entry.1 entry.2.1) (word.1 + bit) 1 1)).isOk = false

/-- Counts that no allocation has: more than 112 scalar registers, and an `ACCUM_OFFSET` past the
vector registers. -/
def WrongCountsExpected : Prop :=
  (∀ entry ∈ capturedDescriptors, ∀ count ∈ [14, 15],
    errorOf (Descriptor.decode entry.2.1
      (withField (descriptorOf entry.1 entry.2.1) (384 + 6) 4 count)) =
      some s!"byte {entry.2.1 + 44}: descriptor field GRANULATED_WAVEFRONT_SGPR_COUNT is {count}, \
        more than 112 registers") ∧
  (∀ entry ∈ capturedDescriptors,
    (Descriptor.decode entry.2.1
      (withField (descriptorOf entry.1 entry.2.1) 384 6 ((entry.2.2.accumOffset - 1) / 8 - 1))).isOk =
      false) ∧
  errorOf (Descriptor.decode 0x700 (withField (descriptorOf Captures.bwdPreprocess950 0x700) 352 6 44)) =
    some "byte 1836: descriptor field ACCUM_OFFSET is 44, past the 176 registers of \
      GRANULATED_WORKITEM_VGPR_COUNT"

/-- `s_mov_b32 m0, s0` names `M0`, which every wave has beside its allocated registers. The registers on
both sides of `M0` in the encoding are none. -/
def SpecialRegistersExpected : Prop :=
  let check (dst : SReg) := checkRegisters { sgprs := 8, vgprs := 8, accumOffset := 4 } 0 1
    [some (.smov dst (.reg 0), 1)]
  (∀ dst ∈ [106, 107, 124, 126, 127], errorOf (check dst) = none) ∧
  ∀ dst ∈ [2, 105, 108, 123, 125, 128], errorOf (check dst) =
    some s!"word 0: s{dst} is not among the 8 allocated SGPRs, 6 of them special"

/-- What the register check says of a capture's code under other counts. -/
def registerError (file : File) (a : Launch.Allocation) : Option String :=
  errorOf (file.onlyKernel >>= fun k => k.code >>= fun table =>
    checkRegisters a k.descriptor.privateBytes table.length table)

/-- One register too few of each kind is reported at the first instruction that names it. The words are
those of the disassembly. -/
def WrongRegistersExpected : Prop :=
  -- `s27` is the highest scalar register of both, so 34 are needed with the special ones.
  registerError Captures.bwdPreprocess950 { sgprs := 34, vgprs := 176, accumOffset := 36 } = none ∧
  registerError Captures.bwdPreprocess950 { sgprs := 33, vgprs := 176, accumOffset := 36 } =
    some "word 96: s27 is not among the 33 allocated SGPRs, 6 of them special" ∧
  registerError Captures.bwdPreprocess942 { sgprs := 33, vgprs := 176, accumOffset := 32 } =
    some "word 95: s27 is not among the 33 allocated SGPRs, 6 of them special" ∧
  registerError Captures.bwdPreprocess950 { sgprs := 104, vgprs := 176, accumOffset := 32 } =
    some "word 102: v32 is not allocated (176 VGPRs, ACCUM_OFFSET 32, 0 private bytes)" ∧
  registerError Captures.bwdPreprocess942 { sgprs := 104, vgprs := 176, accumOffset := 28 } =
    some "word 68: v28 is not allocated (176 VGPRs, ACCUM_OFFSET 28, 0 private bytes)" ∧
  registerError Captures.attnFwd950 { sgprs := 104, vgprs := 248, accumOffset := 248 } =
    some "word 1410: v248 is not allocated (248 VGPRs, ACCUM_OFFSET 248, 0 private bytes)" ∧
  registerError Captures.attnFwd942 { sgprs := 104, vgprs := 248, accumOffset := 248 } =
    some "word 689: v252 is not allocated (248 VGPRs, ACCUM_OFFSET 248, 180 private bytes)" ∧
  registerError Captures.bwdNoncausal950 { sgprs := 112, vgprs := 368, accumOffset := 256 } =
    some "word 1346: a112 is not allocated (368 VGPRs, ACCUM_OFFSET 256, 0 private bytes)" ∧
  registerError Captures.bwdNoncausal942 { sgprs := 112, vgprs := 424, accumOffset := 256 } =
    some "word 1279: a171 is not allocated (424 VGPRs, ACCUM_OFFSET 256, 0 private bytes)"

/-- An edit of the file itself is rejected as well: `FLOAT_ROUND_MODE_32` set to 1. -/
def EditedFilesExpected : Prop :=
  ∀ entry ∈ capturedDescriptors,
    errorOf (entry.1.patch (entry.2.1 + 49) 1 (entry.1.field (entry.2.1 + 49) 1 + 16)).onlyKernel =
      some s!"byte {entry.2.1 + 44}: descriptor field FLOAT_ROUND_MODE_32 is 1, expected 0"

end AMDGPU.Frontend
