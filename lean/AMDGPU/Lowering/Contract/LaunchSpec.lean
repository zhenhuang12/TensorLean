import AMDGPU.Lowering.Contract.BindingSpec
import AMDGPU.Lowering.Descriptor
import AMDGPU.Lowering.Lower
import AMDGPU.Semantics.MachineRun

/-!
Expected machine state at launch, written from LLVM's "Initial Kernel Execution State", "Kernel
Descriptor" and "Preloaded Kernel Arguments" without importing proofs. `captured…` is the official
`_bwd_preprocess` of each target, gfx950's `9367e91f…` and gfx942's `bcc995a5…`, transcribed from
`readelf`, the bytes of `_bwd_preprocess.kd` and the metadata note.
-/

namespace AMDGPU.Lowering.Contract

/-! ### The captured kernels -/

/-- The kernel descriptor's words. The targets differ in `COMPUTE_PGM_RSRC3`. -/
def capturedDescriptor : Target → List ℕ
  | .gfx950 =>
    [0x0, 0x0, 0x50, 0x0, 0x1100, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x8, 0xaf0315, 0x3a0, 0xe0008, 0x0]
  | .gfx942 =>
    [0x0, 0x0, 0x50, 0x0, 0x1100, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x7, 0xaf0315, 0x3a0, 0xe0008, 0x0]

/-- A descriptor's 64 bytes as one little-endian number. -/
def descriptorBits (words : List ℕ) : ℕ := words.foldr (fun word rest => word + 2 ^ 32 * rest) 0

/-- The ELF flags, wave size, addresses, sizes and arguments. -/
def capturedObject : Target → Launch.Descriptor
  | .gfx950 =>
    { flags := 0x54f, wave := 64, address := 0x700, entryOffset := 0x1100, entryPC := 0x1800
      codeBytes := 1128, kernargBytes := 80, bits := descriptorBits (capturedDescriptor .gfx950), args := capturedArgs .gfx950 }
  | .gfx942 =>
    { flags := 0x54c, wave := 64, address := 0x700, entryOffset := 0x1100, entryPC := 0x1800
      codeBytes := 1076, kernargBytes := 80, bits := descriptorBits (capturedDescriptor .gfx942), args := capturedArgs .gfx942 }

/-- Each code object is accepted for its own target and for no other. -/
def CapturedObjectExpected : Prop :=
  ∀ target other, Launch.check target (capturedObject other) = decide (target = other)

/-- Two user SGPRs hold the kernarg pointer and 14 hold preloaded words. The metadata gives a
kernarg segment of 80 bytes aligned to 8, and Triton launches the kernel with 256 bytes of LDS. -/
def capturedAbi : Abi where
  userSgprCount := 16
  mode := .standard
  preloadLength := 14
  kernargBytes := 80
  kernargAlign := 8
  ldsBytes := 256

def CapturedDescriptorExpected : Prop :=
  ∀ target, Abi.ofDescriptor (capturedDescriptor target) 8 256 = .ok capturedAbi

/-- With `FLOAT_DENORM_MODE_32` 0, and with `ENABLE_IEEE_MODE` and `ENABLE_DX10_CLAMP` clear as well, only the
mode of the interface differs. These are the modes of CK's kernels and of AITER's assembly. -/
def DescriptorModesExpected : Prop :=
  ∀ target, ∀ entry ∈ [(0xac0315, 0x3c0), (0x0c0315, 0x0c0)],
    Abi.ofDescriptor ((capturedDescriptor target).set 12 entry.1) 8 256 =
      .ok { capturedAbi with mode := entry.2 }

/-- A descriptor is refused when one word asks for something else: a private segment that is not
enabled, one that is enabled without a size, a reserved word, split threadgroups, another rounding, flushed
denormals of 16 and 64 bits or of operands only, a clamped FP16 overflow, a queue pointer, a wrong count of
user SGPRs, a missing workgroup id or a second work-item id. So is a packet with too little LDS. -/
def DescriptorRejects : Prop :=
  ∀ target,
    let rejects (index word : ℕ) : Prop :=
      (Abi.ofDescriptor ((capturedDescriptor target).set index word) 8 256).toOption = none
    rejects 1 0x10 ∧ rejects 3 0x1 ∧ rejects 11 0x10008 ∧ rejects 12 0xaf1315 ∧
    rejects 12 0xae0315 ∧ rejects 12 0xa30315 ∧ rejects 12 0x4af0315 ∧
    rejects 14 0xe000c ∧ rejects 13 0x39e ∧ rejects 13 0x3a1 ∧
    rejects 13 0x320 ∧ rejects 13 0xba0 ∧ rejects 0 0x101 ∧
    (Abi.ofDescriptor ((capturedDescriptor target).take 15) 8 256).toOption = none

/-- The size of a private segment together with its enable bit is accepted, 180 bytes in gfx942's `attn_fwd`.
Nothing else of the interface changes. -/
def PrivateDescriptorExpected : Prop :=
  ∀ target, Abi.ofDescriptor (((capturedDescriptor target).set 1 180).set 13 0x3a1) 8 256 =
    .ok { capturedAbi with privateBytes := 180 }

/-- With a private segment `FLAT_SCRATCH` holds the wave's base. The user SGPRs and the workgroup ids are where
they are without one. -/
def ScratchRegistersExpected : Prop :=
  ∀ (firmware : Firmware) (L : Dispatch) (entry index bytes : ℕ) (group : L.Group) (wave : Wave),
    0 < bytes → L.WaveStarts { capturedAbi with privateBytes := bytes } firmware entry group index wave →
    wave.regs.pair flatScratchReg = L.scratchBase group.1 group.2.1 group.2.2 index ∧
    L.WaveStarts capturedAbi firmware entry group index wave

/-- The private words may start with any values, so a kernel cannot rely on them. -/
def ScratchContentsFree : Prop :=
  ∀ (abi : Abi) (firmware : Firmware) (L : Dispatch) (entry : ℕ) (memory : Memory) (left : ℕ → Lanes Word),
    L.Legal abi → ∃ start : Machine L.Group L.waves, L.Starts abi firmware entry memory start ∧
      ∀ group index word, (start.wave group index).regs.vgpr (scratchReg + word) = left word

/-- The kernarg address is in `s[0:1]` and the workgroup id in `s16` to `s18`. Preloading firmware
puts the first 56 bytes of arguments in `s2` to `s15` and starts after the 256 bytes of code that
load them. With workgroups of 512, lane `l` of wave `i` is work-item `64 i + l` and all lanes run. -/
def CapturedRegistersExpected : Prop :=
  ∀ (firmware : Firmware) (L : Dispatch) (entry index : ℕ) (group : L.Group) (wave : Wave),
    L.Legal capturedAbi → L.WaveStarts capturedAbi firmware entry group index wave →
    (wave.regs.pair 0).toNat = L.kernargBase ∧
    (firmware = .preloading → ∀ k < 14, wave.regs.sgpr (2 + k) = L.kernarg.read (4 * k)) ∧
    (wave.regs.sgpr 16).toNat = group.1 ∧ (wave.regs.sgpr 17).toNat = group.2.1 ∧
    (wave.regs.sgpr 18).toNat = group.2.2 ∧
    wave.pc = entry + (match firmware with | .plain => 0 | .preloading => 64) ∧
    wave.status = .running ∧ wave.outstanding = [] ∧
    (L.groupSize = ⟨512, 1, 1⟩ → index < 8 → wave.regs.pair execReg = BitVec.allOnes 64 ∧
      ∀ lane : Fin 64, ((wave.regs.vgpr 0)[lane]).toNat = 64 * index + lane)

/-- Without preloading the reserved registers may hold anything, so a kernel cannot rely on them. -/
def PlainRegistersFree : Prop :=
  ∀ (L : Dispatch) (entry : ℕ) (memory : Memory) (left : ℕ → Word), L.Legal capturedAbi →
    ∃ start : Machine L.Group L.waves, L.Starts capturedAbi .plain entry memory start ∧
      ∀ group index, ∀ k < 14, (start.wave group index).regs.sgpr (2 + k) = left k

/-- Every optional register, in the ABI's order. -/
def fullAbi (privateSize : Word) : Abi where
  userSgprCount := 10
  mode := .standard
  dispatchPtr := true
  queuePtr := true
  dispatchId := true
  privateSegmentSize := some privateSize
  preloadLength := 1
  preloadOffset := 2
  groupIdY := false
  workItemId := 2
  kernargBytes := 16
  kernargAlign := 8

/-- A disabled register takes no SGPR, so later ones move down. -/
def FullRegistersExpected : Prop :=
  ∀ (L : Dispatch) (privateSize : Word) (entry index : ℕ) (group : L.Group) (wave : Wave),
    L.Legal (fullAbi privateSize) → L.WaveStarts (fullAbi privateSize) .preloading entry group index wave →
    wave.regs.pair 0 = L.dispatchPtr ∧ wave.regs.pair 2 = L.queuePtr ∧
    (wave.regs.pair 4).toNat = L.kernargBase ∧ wave.regs.pair 6 = L.dispatchId ∧
    wave.regs.sgpr 8 = privateSize ∧ wave.regs.sgpr 9 = L.kernarg.read 8 ∧
    (wave.regs.sgpr 10).toNat = group.1 ∧ (wave.regs.sgpr 11).toNat = group.2.2

/-- Without preloading, execution starts at the entry symbol. -/
def EntryExpected : Prop :=
  ∀ (abi : Abi) (entry : ℕ), abi.firstPc entry .plain = entry ∧
    (abi.preloadLength = 0 → abi.firstPc entry .preloading = entry) ∧
    (0 < abi.preloadLength → 4 * abi.firstPc entry .preloading = 4 * entry + 256)

/-- Each work-item of a workgroup is in exactly one active lane, and an active lane is a work-item. -/
def WorkItemsExpected : Prop :=
  ∀ (abi : Abi) (L : Dispatch), L.Legal abi →
    (∀ x < L.groupSize.x, ∀ y < L.groupSize.y, ∀ z < L.groupSize.z,
      ∃! place : Fin L.waves × Fin 64,
        let item := Dispatch.workItem place.1 place.2
        item < L.groupSize.size ∧ L.itemX item = x ∧ L.itemY item = y ∧ L.itemZ item = z) ∧
    ∀ item < L.groupSize.size,
      L.itemX item < L.groupSize.x ∧ L.itemY item < L.groupSize.y ∧ L.itemZ item < L.groupSize.z

/-- VGPR 0 packs ids of ten bits. An id the descriptor does not request reads zero. -/
def PackedIdExpected : Prop :=
  ∀ (abi : Abi) (x y z : ℕ), x < 1024 → y < 1024 → z < 1024 →
    let word := (abi.workItemWord x y z).toNat
    word % 1024 = x ∧ word / 1024 % 1024 = (if abi.workItemId = 0 then 0 else y) ∧
    word / 2 ^ 20 = if abi.workItemId = 2 then z else 0

/-- An argument the program loads from memory is the binding's argument: a 32-bit integer and a
pointer read through the kernarg address. -/
def KernargLoadExpected : Prop :=
  ∀ (abi : Abi) (L : Dispatch) (memory : Memory) (offset : ℕ) (target : SrcType),
    L.KernargIn abi memory →
    let value (type : SrcType) : Option (SrcValue ℚ) :=
      srcVar (fun _ => some (.kernarg offset type)) L "x"
    let word (k : ℕ) : Word := memory.read (L.kernargBase + offset + 4 * k)
    (offset + 4 ≤ abi.kernargBytes →
      value (.int .w32 false) = some (.int (word 0).toNat) ∧
      value (.int .w32 true) = some (.int (word 0).toInt)) ∧
    (offset + 8 ≤ abi.kernargBytes →
      value (.pointer target) = some (.pointer (word 1 ++ word 0).toNat target))

/-- Runtime-written arguments hold the dispatch's extents. -/
def HiddenArgsExpected : Prop :=
  ∀ (abi : Abi) (L : Dispatch), L.Legal abi → ∀ (axis : Axis) (offset : ℕ),
    ((.blockCount axis, offset) ∈ abi.hidden → L.kernargNat offset 4 = L.groups.along axis) ∧
    ((.groupSize axis, offset) ∈ abi.hidden → L.kernargNat offset 2 = L.groupSize.along axis) ∧
    ((.remainder axis, offset) ∈ abi.hidden → L.kernargNat offset 2 = 0)

/-- Every legal dispatch has a launch state on either firmware, whatever memory holds. -/
def StartsExists : Prop :=
  ∀ (abi : Abi) (firmware : Firmware) (L : Dispatch) (entry : ℕ) (memory : Memory), L.Legal abi →
    ∃ start : Machine L.Group L.waves, L.Starts abi firmware entry memory start

/-- At launch nothing is outstanding, no wave waits, no cache holds an earlier value, and each
workgroup has as many waves as its work-items fill, the last possibly in part. -/
def StartsFresh : Prop :=
  ∀ (abi : Abi) (firmware : Firmware) (L : Dispatch) (entry : ℕ) (memory : Memory) (waves : ℕ)
    (start : Machine L.Group waves), L.Starts abi firmware entry memory start →
    start.Launched ∧ start.global = memory ∧ waves = (L.groupSize.size + 63) / 64

/-- The dispatch the capture ran, 128 rows and 2 heads, is legal exactly when its kernarg segment has
the alignment of the metadata. A segment aligned to 8 bytes and not to 16 is legal. -/
def CapturedDispatchLegal : Prop :=
  ∀ (kernarg : Memory) (base : ℕ), base < 2 ^ 48 →
    (Dispatch.Legal
      { groups := ⟨2, 1, 2⟩, groupSize := ⟨512, 1, 1⟩, kernargBase := base, kernarg } capturedAbi ↔
      base % 8 = 0)

end AMDGPU.Lowering.Contract
