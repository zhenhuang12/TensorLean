import AMDGPU.Target

/- The input to this check is extracted from the ELF symbols, kernel descriptor
and AMDHSA metadata. Offsets and sizes are in bytes. -/
namespace AMDGPU.Launch

structure Arg where
  offset : Nat
  size : Nat

def checkArgs (limit : Nat) : Nat → List Arg → Bool
  | _, [] => true
  | low, a :: rest =>
    decide (low ≤ a.offset ∧ 0 < a.size ∧ a.offset + a.size ≤ limit) &&
    checkArgs limit (a.offset + a.size) rest

def Fits (low limit : Nat) (a : Arg) : Prop :=
  low ≤ a.offset ∧ 0 < a.size ∧ a.offset + a.size ≤ limit

def Before (a b : Arg) : Prop := a.offset + a.size ≤ b.offset

theorem checkArgs_sound (limit low : Nat) (args : List Arg)
    (h : checkArgs limit low args = true) :
    (∀ a ∈ args, Fits low limit a) ∧ args.Pairwise Before := by
  induction args generalizing low with
  | nil => simp
  | cons a rest ih =>
    simp only [checkArgs, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨bounds, ordered⟩ := ih _ h.2
    constructor
    · intro b member
      rcases List.mem_cons.mp member with rfl | mem
      · exact h.1
      · obtain ⟨lo, hi⟩ := bounds b mem
        exact ⟨Nat.le_trans h.1.1 (Nat.le_trans (Nat.le_add_right _ _) lo), hi⟩
    · exact List.pairwise_cons.mpr ⟨fun b mem => (bounds b mem).1, ordered⟩

def machine : Target → Nat
  | .gfx950 => 0x4f
  | .gfx942 => 0x4c

/-! ### Modes and registers

`compute_pgm_rsrc3` is at byte 44 of the kernel descriptor, `compute_pgm_rsrc1` at byte 48 (LLVM AMDGPU
usage, "Code Object V3 Kernel Descriptor"). A wave starts in the modes they give. -/

/-- Bits `low` to `low + width - 1` of a descriptor, whose 64 bytes are the little-endian `bits`. -/
def field (bits low width : Nat) : Nat := bits >>> low % 2 ^ width

/-- A descriptor field with the values the semantics cover. -/
structure Mode where
  name : String
  low : Nat
  width : Nat
  values : List Nat

/-- Rounding 0 is to nearest even. Denormal mode 3 keeps denormals of operands and results, 0 flushes them.
`Decode.codeInMode` gives the instructions their meaning in the mode of the descriptor, and rejects those
that would need `IEEE` or `DX10_CLAMP` where these are clear. -/
def modes : List Mode :=
  [⟨"compute_pgm_rsrc3 bits 6 to 15", 352 + 6, 10, [0]⟩, ⟨"TG_SPLIT", 352 + 16, 1, [0]⟩,
    ⟨"compute_pgm_rsrc3 bits 17 to 31", 352 + 17, 15, [0]⟩, ⟨"PRIORITY", 384 + 10, 2, [0]⟩,
    ⟨"FLOAT_ROUND_MODE_32", 384 + 12, 2, [0]⟩, ⟨"FLOAT_ROUND_MODE_16_64", 384 + 14, 2, [0]⟩,
    ⟨"FLOAT_DENORM_MODE_32", 384 + 16, 2, [0, 3]⟩, ⟨"FLOAT_DENORM_MODE_16_64", 384 + 18, 2, [3]⟩,
    ⟨"PRIV", 384 + 20, 1, [0]⟩, ⟨"ENABLE_DX10_CLAMP", 384 + 21, 1, [0, 1]⟩, ⟨"DEBUG_MODE", 384 + 22, 1, [0]⟩,
    ⟨"ENABLE_IEEE_MODE", 384 + 23, 1, [0, 1]⟩, ⟨"BULKY", 384 + 24, 1, [0]⟩, ⟨"CDBG_USER", 384 + 25, 1, [0]⟩,
    ⟨"FP16_OVFL", 384 + 26, 1, [0]⟩, ⟨"compute_pgm_rsrc1 bits 27 to 31", 384 + 27, 5, [0]⟩]

def Mode.holds (mode : Mode) (bits : Nat) : Bool := mode.values.contains (field bits mode.low mode.width)

/-- The registers of a wave. An index outside them does not fault: a read returns register 0 and a
write is dropped (CDNA3 and CDNA4 ISA, section 3.6.1). -/
structure Allocation where
  /-- the scalar registers counted by `GRANULATED_WAVEFRONT_SGPR_COUNT`, special ones included -/
  sgprs : Nat
  /-- ordinary and accumulation vector registers -/
  vgprs : Nat
  /-- the first accumulation register in the unified file, after the ordinary ones -/
  accumOffset : Nat
  deriving DecidableEq, Repr

/-- VCC, FLAT_SCRATCH and XNACK_MASK. The count includes them, and the hardware keeps VCC in the last
two allocated registers (section 3.6.2), so an ordinary register may not reach them. LLVM's
`getNumExtraSGPRs` adds 6 where `FeatureArchitectedFlatScratch` is set, and `GCNFeatures.td` sets it for
gfx942 and gfx950 in `FeatureISAVersion9_4_Common`. -/
def specialSgprs : Nat := 6

namespace Allocation

/-- The SGPR field counts blocks of 8, less one, and may be odd. LLVM fed1c49 writes it in
`AMDGPUBaseInfo.cpp`: `getNumSGPRBlocks` is `ceil(max(1, n) / 8) - 1`, with `getSGPREncodingGranule` 8 on
every processor. The `2 * max(0, ceil(n / 16) - 1)` that `AMDGPUUsage` gives for GFX9 rounds to the
allocation granule of 16 and is even. The captured gfx942 `bwd_kernel_fused_noncausal` has 13. Hardware
that rounds an odd count up only allocates more registers than are accepted here. -/
def ofBits (bits : Nat) : Allocation where
  sgprs := 8 * (field bits (384 + 6) 4 + 1)
  vgprs := 8 * (field bits 384 6 + 1)
  accumOffset := 4 * (field bits 352 6 + 1)

def hasSgpr (a : Allocation) (index : Nat) : Bool :=
  decide (index < 102 ∧ index + specialSgprs < a.sgprs)

def hasVgpr (a : Allocation) (index : Nat) : Bool :=
  decide (index < a.accumOffset ∧ index < a.vgprs)

def hasAgpr (a : Allocation) (index : Nat) : Bool :=
  decide (index < 256 ∧ a.accumOffset + index < a.vgprs)

/-- At most 112 scalar registers, and the accumulation registers start inside the allocation. -/
def valid (a : Allocation) : Bool := decide (a.sgprs ≤ 112 ∧ a.accumOffset ≤ a.vgprs)

end Allocation

/-- What a descriptor sets that the semantics do not cover, by the name of the field. -/
def unsupported (bits : Nat) : Option String :=
  match modes.find? (!·.holds bits) with
  | some mode => some s!"{mode.name} is {field bits mode.low mode.width}, expected {
      " or ".intercalate (mode.values.map toString)}"
  | none =>
    let a := Allocation.ofBits bits
    if 112 < a.sgprs then
      some s!"GRANULATED_WAVEFRONT_SGPR_COUNT is {field bits (384 + 6) 4}, more than 112 registers"
    else if a.vgprs < a.accumOffset then
      some s!"ACCUM_OFFSET is {field bits 352 6}, past the {a.vgprs} registers of \
        GRANULATED_WORKITEM_VGPR_COUNT"
    else none

/-- The modes and register counts of a descriptor are those the semantics cover. -/
def Covered (bits : Nat) : Prop :=
  (∀ mode ∈ modes, field bits mode.low mode.width ∈ mode.values) ∧
    (Allocation.ofBits bits).sgprs ≤ 112 ∧
    (Allocation.ofBits bits).accumOffset ≤ (Allocation.ofBits bits).vgprs

theorem unsupported_none (bits : Nat) : unsupported bits = none ↔ Covered bits := by
  unfold unsupported Covered
  split
  · rename_i mode found
    refine iff_of_false (by simp) fun covered => ?_
    have wrong := List.find?_some found
    simp [Mode.holds, covered.1 mode (List.mem_of_find?_eq_some found)] at wrong
  · rename_i none
    simp only [List.find?_eq_none, Mode.holds, Bool.not_eq_true', Bool.not_eq_false,
      List.contains_iff_mem] at none
    dsimp only
    split
    · simp; omega
    · split
      · simp; omega
      · simp only [true_iff]; exact ⟨none, by omega, by omega⟩

/-! ### Launch -/

structure Descriptor where
  flags : Nat
  wave : Nat
  address : Nat
  entryOffset : Int
  entryPC : Nat
  codeBytes : Nat
  kernargBytes : Nat
  /-- the 64 bytes of the kernel descriptor, little-endian -/
  bits : Nat
  args : List Arg

def Accepts (t : Target) (d : Descriptor) : Prop :=
  d.flags % 256 = machine t ∧ d.wave = t.lanes ∧
  d.address % 64 = 0 ∧ (d.address : Int) + d.entryOffset = d.entryPC ∧
  d.entryPC % 256 = 0 ∧ 0 < d.codeBytes ∧ d.codeBytes % 4 = 0 ∧
  field d.bits 64 32 = d.kernargBytes ∧ (field d.bits 128 64 : Int) = d.entryOffset % 2 ^ 64 ∧
  Covered d.bits ∧
  (∀ a ∈ d.args, Fits 0 d.kernargBytes a) ∧ d.args.Pairwise Before

def check (t : Target) (d : Descriptor) : Bool :=
  decide (d.flags % 256 = machine t ∧ d.wave = t.lanes ∧
    d.address % 64 = 0 ∧ (d.address : Int) + d.entryOffset = d.entryPC ∧
    d.entryPC % 256 = 0 ∧ 0 < d.codeBytes ∧ d.codeBytes % 4 = 0 ∧
    field d.bits 64 32 = d.kernargBytes ∧ (field d.bits 128 64 : Int) = d.entryOffset % 2 ^ 64) &&
  (unsupported d.bits).isNone &&
  checkArgs d.kernargBytes 0 d.args

theorem check_sound (t : Target) (d : Descriptor) (h : check t d = true) :
    Accepts t d := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨target, wave, align, entry, pc, size, words, kernarg, offset⟩, modes⟩, args⟩ := h
  exact ⟨target, wave, align, entry, pc, size, words, kernarg, offset, (unsupported_none _).1 modes,
    checkArgs_sound _ _ _ args⟩

end AMDGPU.Launch
