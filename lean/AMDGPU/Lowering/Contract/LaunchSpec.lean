import AMDGPU.Lowering.Lower

/-!
Expected machine state at launch, written from LLVM's "Initial Kernel Execution State" without
importing proofs. The two descriptors are the captured gfx950 `_bwd_preprocess` (`9367e91f…`:
kernarg pointer, 14 preloaded words, three workgroup ids) and one that enables every register.
-/

namespace AMDGPU.Lowering.Contract

/-- `.amdhsa_*` of the captured kernel. -/
def capturedAbi : Abi where
  userSgprCount := 16
  preloadLength := 14
  kernargBytes := 80

/-- The kernarg address is in `s[0:1]`, the first 56 bytes of arguments are in `s2` to `s15`, the
workgroup id is in `s16` to `s18`, and execution starts after the 256-byte compatibility code. -/
def CapturedRegistersExpected : Prop :=
  ∀ (L : Dispatch) (entry index : ℕ) (group : L.Group) (wave : Wave), L.Legal capturedAbi →
    L.WaveStarts capturedAbi entry group index wave →
    (wave.regs.pair 0).toNat = L.kernargBase ∧
    (∀ k < 14, wave.regs.sgpr (2 + k) = L.kernarg.read (4 * k)) ∧
    (wave.regs.sgpr 16).toNat = group.1 ∧ (wave.regs.sgpr 17).toNat = group.2.1 ∧
    (wave.regs.sgpr 18).toNat = group.2.2 ∧
    wave.pc = entry + 64 ∧ wave.status = .running ∧ wave.outstanding = []

/-- Every optional register, in the ABI's order. -/
def fullAbi (privateSize : Word) : Abi where
  userSgprCount := 10
  dispatchPtr := true
  queuePtr := true
  dispatchId := true
  privateSegmentSize := some privateSize
  preloadLength := 1
  preloadOffset := 2
  groupIdY := false
  workItemId := 2
  kernargBytes := 16

/-- A disabled register takes no SGPR, so later ones move down. -/
def FullRegistersExpected : Prop :=
  ∀ (L : Dispatch) (privateSize : Word) (entry index : ℕ) (group : L.Group) (wave : Wave),
    L.Legal (fullAbi privateSize) → L.WaveStarts (fullAbi privateSize) entry group index wave →
    wave.regs.pair 0 = L.dispatchPtr ∧ wave.regs.pair 2 = L.queuePtr ∧
    (wave.regs.pair 4).toNat = L.kernargBase ∧ wave.regs.pair 6 = L.dispatchId ∧
    wave.regs.sgpr 8 = privateSize ∧ wave.regs.sgpr 9 = L.kernarg.read 8 ∧
    (wave.regs.sgpr 10).toNat = group.1 ∧ (wave.regs.sgpr 11).toNat = group.2.2

/-- Without preloading, execution starts at the entry symbol. -/
def EntryExpected : Prop :=
  ∀ (abi : Abi) (entry : ℕ), (abi.preloadLength = 0 → abi.firstPc entry = entry) ∧
    (0 < abi.preloadLength → 4 * abi.firstPc entry = 4 * entry + 256)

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

/-- Every legal dispatch has a launch state, whatever memory holds. -/
def StartsExists : Prop :=
  ∀ (abi : Abi) (L : Dispatch) (entry : ℕ) (memory : Memory), L.Legal abi →
    ∃ start, L.Starts abi entry memory start

/-- The dispatch the capture ran is legal: 128 rows and 2 heads, 512 work-items a group. -/
def CapturedDispatchLegal : Prop :=
  ∀ (kernarg : Memory) (base : ℕ), base % 16 = 0 → base < 2 ^ 48 →
    Dispatch.Legal { groups := ⟨8, 1, 2⟩, groupSize := ⟨512, 1, 1⟩, kernargBase := base, kernarg }
      capturedAbi

end AMDGPU.Lowering.Contract
