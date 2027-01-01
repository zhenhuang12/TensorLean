import AMDGPU.AITER.BwdPreprocessArgs
import AMDGPU.AITER.BwdPreprocessSource
import AMDGPU.Lowering.Contract.Launch
import AMDGPU.Reconstruct.Refute

/-!
`_bwd_preprocess` computes the element index of a row in 32 bits. Triton compiles a tensor whose
storage exceeds `2^31 - 1` bytes without `tt.pointer_range`, and that code sign-extends the 32-bit
index, so a row from element `2^31` on is loaded `2^32` elements before its place. AITER passes such
tensors without a check. This file states the defect and gives a launch that shows it: contiguous
bf16 tensors of shape `(2, 65600, 128, 128)`, 4.3 GB each.
-/

namespace AMDGPU.AITER.BwdPreprocess

open AMDGPU.Lowering (Firmware)

/-- `BufferPre` without the limit on the storage: whole buffers of any size, apart from each other
and below address `2^48`. -/
structure StoragePre (kernargs : List (Nat × Nat)) (a : Args) (grid : Grid) (kernarg : BitVec 64)
    (memory : Memory) (outBytes dOutBytes deltaBytes : Nat) : Prop where
  arguments : a.Passed kernargs kernarg memory
  kernarg_aligned : kernarg.toNat % 8 = 0
  queries : 64 * grid.x ≤ 2 ^ 31
  pointers : a.out.toNat + outBytes ≤ 2 ^ 48 ∧ a.dOut.toNat + dOutBytes ≤ 2 ^ 48 ∧
    a.delta.toNat + deltaBytes ≤ 2 ^ 48
  pointers_aligned : a.out.toNat % 16 = 0 ∧ a.dOut.toNat % 16 = 0 ∧ a.delta.toNat % 16 = 0
  out_index : ∀ t : Row grid, a.Active t →
    0 ≤ a.outIndex t ∧ 2 * (a.outIndex t + 128) ≤ outBytes
  dOut_index : ∀ t : Row grid, a.Active t →
    0 ≤ a.dOutIndex t ∧ 2 * (a.dOutIndex t + 128) ≤ dOutBytes
  delta_index : ∀ t : Row grid, a.Active t →
    0 ≤ a.deltaIndex t ∧ 4 * (a.deltaIndex t + 1) ≤ deltaBytes
  injective : ∀ t u : Row grid, a.Active t → a.Active u → a.deltaIndex t = a.deltaIndex u → t = u
  separate : ∀ byte, a.delta.toNat ≤ byte → byte < a.delta.toNat + deltaBytes →
    ¬(a.out.toNat ≤ byte ∧ byte < a.out.toNat + outBytes) ∧
    ¬(a.dOut.toNat ≤ byte ∧ byte < a.dOut.toNat + dOutBytes) ∧
    ¬(kernarg.toNat ≤ byte ∧ byte < kernarg.toNat + 60)

/-- The arguments AITER passes for contiguous tensors: `Out` and `DO` of shape
`(batch, queries, heads, 128)` and its own `Delta` of shape `(batch, heads, queries)`. -/
structure Contiguous (a : Args) (grid : Grid) (queries : Nat) : Prop where
  grid_x : grid.x = (queries + 63) / 64
  strideOut : a.strideOutH.toInt = 128 ∧ a.strideOutM.toInt = grid.z * 128 ∧
    a.strideOutB.toInt = queries * grid.z * 128
  strideDOut : a.strideDOutH.toInt = 128 ∧ a.strideDOutM.toInt = grid.z * 128 ∧
    a.strideDOutB.toInt = queries * grid.z * 128
  strideDelta : a.strideDeltaH.toInt = queries ∧ a.strideDeltaB.toInt = grid.z * queries
  maxSeqlen : a.maxSeqlen.toInt = queries

/-- On either firmware some launch with contiguous tensors reaches a state in which a wave has loaded
the row at element index `2^31` of `Out` from `2^32` elements before it, below the tensor and outside
every buffer. The launch is therefore not correct, whatever final memory is asked for. -/
def LoadIndexWraps (target : Target) (words descriptor : List Nat) (kernargs : List (Nat × Nat))
    (num_warps shared : Nat) : Prop :=
  ∃ entries abi, Decode.codeInMode target abi.mode words = .ok entries ∧ launchAbi descriptor shared = .ok abi ∧
    kernargs.map Prod.snd = argumentSizes ∧ ∀ firmware : Firmware,
      ∃ (grid : Grid) (a : Args) (kernarg : BitVec 64) (start : Machine grid.Group num_warps)
        (queries outBytes dOutBytes deltaBytes : Nat),
        (dispatch num_warps grid kernarg start.global).Legal abi ∧
        Starts abi firmware kernarg start ∧
        StoragePre kernargs a grid kernarg start.global outBytes dOutBytes deltaBytes ∧
        Contiguous a grid queries ∧
        (∃ m, Machine.Reachable (Decode.program entries) start m ∧
          ∃ t : Row grid, a.Active t ∧ a.outIndex t = 2 ^ 31 ∧
          ∃ g i, ∃ op ∈ (m.wave g i).outstanding, ∃ byte, op.ReadsAt .global byte ∧
            (byte : Int) = a.outAddress t - 2 * 2 ^ 32 ∧
            byte < a.out.toNat ∧ ¬Readable a grid kernarg byte) ∧
        ¬∃ cells outcome bound joined, start.CorrectWith (Decode.program entries)
          (access shared a grid kernarg) cells outcome bound joined

namespace Wrap

section

variable {Group : Type} [DecidableEq Group] {waves : Nat}

/-- After the schedule the wave's next instruction loads from global memory at `byte`. -/
def LoadsNext (program : Program) (start : Machine Group waves)
    (schedule : List (Machine.Agent Group waves)) (g : Group) (i : Fin waves) (byte : Nat) : Bool :=
  match start.run? program schedule with
  | none => false
  | some m =>
    let wave := m.wave g i
    match wave.status, program wave.pc with
    | .running, some (instr, size) =>
      match instr.effect wave.regs (wave.pc + size) with
      | .memory _ op => op.reads.contains (.global, byte) && decide (0 < op.size)
      | _ => false
    | _, _ => false

theorem loadsNext_cases {program : Program} {start : Machine Group waves}
    {schedule : List (Machine.Agent Group waves)} {g : Group} {i : Fin waves} {byte : Nat}
    (next : LoadsNext program start schedule g i byte = true) :
    ∃ m, Machine.Reachable program start m ∧ (m.wave g i).status = .running ∧
      ∃ instr size queue op, program (m.wave g i).pc = some (instr, size) ∧
        instr.effect (m.wave g i).regs ((m.wave g i).pc + size) = .memory queue op ∧
        (Space.global, byte) ∈ op.reads ∧ 0 < op.size := by
  unfold LoadsNext at next
  split at next
  · cases next
  rename_i m ran
  refine ⟨m, (Machine.schedule_expected _ _ _ _ _ _ ran).reachable, ?_⟩
  dsimp only at next
  split at next
  · rename_i instr size running fetch
    split at next
    · rename_i queue op effect
      obtain ⟨member, size⟩ : (Space.global, byte) ∈ op.reads ∧ 0 < op.size := by simpa using next
      exact ⟨running, instr, _, queue, op, fetch, effect, member, size⟩
    · cases next
  · cases next

/-- Some reachable state has that load outstanding. -/
theorem loadsNext_sound {program : Program} {start : Machine Group waves}
    {schedule : List (Machine.Agent Group waves)} {g : Group} {i : Fin waves} {byte : Nat}
    (next : LoadsNext program start schedule g i byte = true) :
    ∃ m, Machine.Reachable program start m ∧ ∃ op ∈ (m.wave g i).outstanding,
      op.ReadsAt .global byte := by
  obtain ⟨m, reachable, running, instr, size, queue, op, fetch, effect, member, positive⟩ :=
    loadsNext_cases next
  refine ⟨_, reachable.step (.issue g i (.memory running fetch effect)), op, ?_,
    ⟨_, member, rfl, le_rfl, Nat.lt_add_of_pos_right positive⟩⟩
  simp only [Machine.setWave, Function.update_self]
  cases queue <;> simp [Wave.enqueue, Wave.outstanding]

/-- A correct launch is allowed to read there. -/
theorem loadsNext_readable {program : Program} {start : Machine Group waves}
    {schedule : List (Machine.Agent Group waves)} {g : Group} {i : Fin waves} {byte : Nat}
    (next : LoadsNext program start schedule g i byte = true) {access : Access} {cells : Nat → Prop}
    {outcome : Memory → Prop} {bound : Nat} {joined : Group → Nat → Number → Prop}
    (correct : start.CorrectWith program access cells outcome bound joined) : access.readable byte := by
  obtain ⟨m, reachable, running, instr, size, queue, op, fetch, effect, member, positive⟩ :=
    loadsNext_cases next
  by_contra forbidden
  refine correct.no_fault m reachable g i ⟨running, ?_⟩
  rw [fetch]
  refine .inr ?_
  rw [effect]
  exact fun allowed => forbidden ((allowed.1 _ member).2 0 positive)

end

open Lowering Lowering.Contract Common Source

def grid : Grid := { x := 1025, y := 2, z := 128 }

def args : Args where
  out := 0x40000000000
  dOut := 0x50000000000
  delta := 0x60000000000
  strideOutB := 1074790400
  strideOutH := 128
  strideOutM := 16384
  strideDOutB := 1074790400
  strideDOutH := 128
  strideDOutM := 16384
  strideDeltaB := 8396800
  strideDeltaH := 65600
  maxSeqlen := 65600

def kernarg : BitVec 64 := 0x1000

/-- The arguments, and zero everywhere else. -/
def memory : Memory := fun byte =>
  if 0x1000 ≤ byte then
    wordByte ((argumentWords args).getD ((byte - 0x1000) / 4) 0) (byte % 4) else 0

theorem legal : (dispatch 8 grid kernarg memory).Legal capturedAbi := by
  refine ⟨?_, ?_, ⟨rfl, by decide⟩, by decide, by decide, by decide, fun _ member => nomatch member⟩
  · intro axis; cases axis <;> decide
  · intro axis; cases axis <;> decide

def start (firmware : Firmware) : Machine grid.Group 8 :=
  Contract.launchState capturedAbi firmware (dispatch 8 grid kernarg memory) 0 memory fun _ => 0

theorem starts (firmware : Firmware) : Starts capturedAbi firmware kernarg (start firmware) :=
  Contract.starts_launchState 0 memory _ legal

theorem index (t : Row grid) :
    args.outIndex t = t.batch * 1074790400 + t.head * 128 + t.query * 16384 ∧
    args.dOutIndex t = t.batch * 1074790400 + t.head * 128 + t.query * 16384 ∧
    args.deltaIndex t = t.batch * 8396800 + t.head * 65600 + t.query := ⟨rfl, rfl, rfl⟩

theorem bounds {t : Row grid} (active : args.Active t) :
    t.batch.val < 2 ∧ t.head.val < 128 ∧ t.query.val < 65600 :=
  ⟨t.batch.isLt, t.head.isLt, by
    have : (t.query : Int) < 65600 := active
    omega⟩

theorem storage :
    StoragePre capturedKernargs args grid kernarg memory 4299161600 4299161600 67174400 := by
  refine {
    arguments := by unfold Args.Passed; decide +kernel
    kernarg_aligned := by decide
    queries := by decide
    pointers := by decide
    pointers_aligned := by decide
    out_index := fun t active => ?_
    dOut_index := fun t active => ?_
    delta_index := fun t active => ?_
    injective := nested_strides_suffice args grid (by decide) (by decide)
    separate := fun byte low high => ?_ }
  · have := bounds active; rw [(index t).1]; omega
  · have := bounds active; rw [(index t).2.1]; omega
  · have := bounds active; rw [(index t).2.2]; omega
  · change 0x60000000000 ≤ byte at low
    change byte < 0x60000000000 + 67174400 at high
    show ¬(0x40000000000 ≤ byte ∧ byte < 0x40000000000 + 4299161600) ∧
      ¬(0x50000000000 ≤ byte ∧ byte < 0x50000000000 + 4299161600) ∧
      ¬(0x1000 ≤ byte ∧ byte < 0x1000 + 60)
    omega

theorem contiguous : Contiguous args grid 65600 where
  grid_x := by decide
  strideOut := by decide
  strideDOut := by decide
  strideDelta := by decide
  maxSeqlen := by decide

/-- The row at element index `2^31`. -/
def row : Row grid := { batch := ⟨1, by decide⟩, head := ⟨0, by decide⟩, query := ⟨65472, by decide⟩ }

theorem row_active : args.Active row := show (65472 : Int) < 65600 by decide

/-- The workgroup that handles it, in lane 0 of wave 0. -/
def group : grid.Group := (⟨1023, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩)

/-- `2^32` elements before the row. -/
def wrapped : Nat := 0x40000000000 - 2 ^ 32

theorem not_readable : ¬Readable args grid kernarg wrapped := by
  rintro (inside | ⟨t, active, inside | inside⟩)
  · exact absurd inside (by decide)
  · have := bounds active
    have low : args.out.toNat + 2 * (args.outIndex t).toNat ≤ wrapped := inside.1
    change 0x40000000000 + _ ≤ 0x40000000000 - 2 ^ 32 at low
    omega
  · have := bounds active
    have low : args.dOut.toNat + 2 * (args.dOutIndex t).toNat ≤ wrapped := inside.1
    change 0x50000000000 + _ ≤ 0x40000000000 - 2 ^ 32 at low
    omega

/-- Issue `count` instructions of the wave. -/
def issues (count : Nat) : List (Machine.Agent grid.Group 8) :=
  List.replicate count (.issue group 0)

/-- Complete the oldest scalar load of the wave. -/
def loaded (count : Nat) : List (Machine.Agent grid.Group 8) :=
  List.replicate count (.lgkm group 0 0)

/-- What a schedule has to end in: the next instruction loads from the wrapped address. -/
def AboutToLoad (program : Program) (firmware : Firmware)
    (schedule : List (Machine.Agent grid.Group 8)) : Bool :=
  LoadsNext program (start firmware) schedule group 0 wrapped

/-- A schedule up to that load proves the defect. -/
theorem load_index_wraps {target : Target} {words descriptor : List Nat}
    {entries : List (Option (Instr × Nat))} (decoded : Decode.codeInMode target .standard words = .ok entries)
    (abi : launchAbi descriptor 256 = .ok capturedAbi)
    (reaches : ∀ firmware, ∃ schedule, AboutToLoad (Decode.program entries) firmware schedule = true) :
    LoadIndexWraps target words descriptor capturedKernargs 8 256 := by
  refine ⟨entries, capturedAbi, decoded, abi, rfl, fun firmware => ?_⟩
  refine ⟨grid, args, kernarg, start firmware, 65600, 4299161600, 4299161600, 67174400, legal,
    starts firmware, storage, contiguous, ?_⟩
  obtain ⟨schedule, about⟩ := reaches firmware
  obtain ⟨m, reachable, op, member, reads⟩ := loadsNext_sound about
  exact ⟨⟨m, reachable, row, row_active, by decide, group, 0, op, member, wrapped, reads, by decide,
    by decide, not_readable⟩, fun ⟨_, _, _, _, correct⟩ => not_readable
      (loadsNext_readable about correct)⟩

end Wrap

end AMDGPU.AITER.BwdPreprocess
