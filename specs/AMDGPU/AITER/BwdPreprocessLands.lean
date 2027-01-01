import AMDGPU.AITER.BwdPreprocessDomain
import AMDGPU.AITER.BwdPreprocessParts
import AMDGPU.AITER.BwdPreprocessExceededRuns

/-!
`WritesLand` fails for a `Delta` of more than `2^31` elements. The launch has 3 batches, `2^10` heads and
`2^20` queries. Head 0 of batch 2 starts at element `2 * 2^30 = 2^31` of `Delta`. The code computes this index in
32 bits, so the store goes `2^33` bytes before the tensor.

This is the counterpart of `not_writes_land_issue3162` of the PTX Goals. That theorem has no condition on
sizes either, and `Delta` has more than `2^31` rows here, so the launch does not meet `Launch.PtxSafe`.
-/

namespace AMDGPU.AITER.BwdPreprocess.Shared.Lands

open AMDGPU.Lowering (Firmware)
open _root_.AMDGPU.AITER.BwdPreprocess.Select

def base : Nat := 0x60000000000

/-- The inputs are single rows that `torch.Tensor.expand` repeats. -/
def call : Call where
  batch := 3
  heads := 2 ^ 10
  headDim := 128
  longest := 2 ^ 20
  packed := none
  out := ⟨0x40000000000, 256⟩
  dOut := ⟨0x50000000000, 256⟩
  delta := ⟨base, 12 * 2 ^ 30⟩
  outStrides := ⟨0, 0, 0⟩
  dOutStrides := ⟨0, 0, 0⟩

/-- The arguments at `0x1000`, and zeros. -/
def memory : Memory := fun byte =>
  if 0x1000 ≤ byte ∧ byte < 0x2000 then
    Sample.argumentByte ((Launch.fields ⟨call, 0x1000, fun _ => 0⟩).zip Source.capturedKernargs) (byte - 0x1000)
  else 0

def launch : Launch := ⟨call, 0x1000, memory⟩

abbrev grid : Grid := launch.grid 64

abbrev packet : Lowering.Dispatch := dispatch 8 grid 0x1000 memory

def start (firmware : Firmware) : Machine grid.Group 8 :=
  Lowering.Contract.launchState Lowering.Contract.capturedAbi firmware packet 0 memory fun _ => 0

/-- Head 0 of batch 2, with the first rows. -/
def group : grid.Group := (⟨0, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩)

/-- Some store of the wave begins below `Delta`. -/
def below (w : Wave) : Bool :=
  w.outstanding.any fun op => op.size != 0 && (op.written .global).any fun entry => entry.1.blt base

/-- What is evaluated for a code object: wave 0 passes the barrier and issues its store. -/
def stores (program : Program) (firmware : Firmware) (first second : Fin 8 → List Machine.Act) (i : Fin 8) : Bool :=
  Machine.crosses program first second (start firmware).global ((start firmware).lds group)
    ((start firmware).wave group) Machine.unchecked true (fun w => i.val != 0 || below w) i

def variant : Variant := ⟨.d128, true, true, false, true, true, .general⟩

theorem legal : packet.Legal Lowering.Contract.capturedAbi :=
  ⟨fun axis => by cases axis <;> decide, fun axis => by cases axis <;> decide,
    ⟨rfl, by decide⟩, by decide, by decide, by decide, fun _ member => nomatch member⟩

theorem applies (firmware : Firmware) :
    Applies Launch.Oversized variant Lowering.Contract.capturedAbi firmware Source.capturedKernargs launch
      (start firmware) where
  selects := by decide +kernel
  pre := {
    domain := ptxDomain_of_holds (by decide +kernel)
    fit := by change call.arguments.LengthsFit; decide
    passed := by unfold Launch.Passed; decide +kernel
    kernarg_aligned := by change 0x1000 % 8 = 0; decide
    addresses := by decide
    offsets := by decide +kernel
    separate := fun byte inside => by
      change base ≤ byte ∧ byte < base + 12 * 2 ^ 30 at inside
      unfold base at inside
      refine ⟨fun h => ?_, fun h => ?_, fun pointer member h => ?_, fun h => ?_⟩
      · change 0x40000000000 ≤ byte ∧ byte < 0x40000000000 + 256 at h; omega
      · change 0x50000000000 ≤ byte ∧ byte < 0x50000000000 + 256 at h; omega
      · cases member
      · change 0x1000 ≤ byte ∧ byte < 0x1000 + 80 at h; omega }
  limit := .inr (.inr (show 2 ^ 31 - 1 < 12 * 2 ^ 30 by decide))
  global := rfl
  starts := Lowering.Contract.starts_launchState 0 _ _ legal

theorem not_writes_land {target : Target} {words descriptor : List Nat}
    {entries : List (Option (Instr × Nat))} (decoded : Decode.codeInMode target .standard words = .ok entries)
    (launchable : launchAbi descriptor 256 = .ok Lowering.Contract.capturedAbi)
    (evidence : ∀ firmware, ∃ first second, ∀ i, stores (Decode.program entries) firmware first second i = true)
    {config : Config} (known : config ∈ allConfigs target) (waves : config.numWarps = 8) (block : config.preBlock = 64) :
    SomeLaunchFails Launch.Oversized WritesLand target words descriptor Source.capturedKernargs 8 256 := by
  obtain ⟨preBlock, wavesPerEu, numStages, numWarps⟩ := config
  cases waves
  cases block
  refine ⟨variant, by decide +kernel, _, known, rfl, entries, _, decoded, launchable, fun firmware =>
    ⟨launch, start firmware, applies firmware, fun lands => ?_⟩⟩
  obtain ⟨first, second, evaluated⟩ := evidence firmware
  obtain ⟨_, m, _, ran, -, -, holds, -, -⟩ := Machine.crosses_run
    (hidden := fun _ => False) (check := Machine.unchecked) (fun _ _ _ _ _ _ _ => id)
    (start := start firmware) (other := start firmware) ⟨rfl, rfl, fun _ _ => rfl⟩ (g := group) (quiet := true)
    first second (by decide) evaluated
  have stored := holds 0
  simp only [below, Fin.val_zero, bne_self_eq_false, Bool.false_or, List.any_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq,
    Nat.blt_eq] at stored
  obtain ⟨op, member, some, entry, inside, low⟩ := stored
  obtain ⟨t, -, high, -⟩ := lands m (Machine.schedule_expected _ _ _ _ _ _ ran).reachable group 0 op member entry inside
    0 (by omega)
  have : base ≤ launch.deltaAddress t := Nat.le_add_right _ _
  dsimp only at high
  omega

end AMDGPU.AITER.BwdPreprocess.Shared.Lands
