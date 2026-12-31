import AMDGPU.AITER.DqConvertLaunch
import AMDGPU.Lowering.Contract.Launch
import AMDGPU.Reconstruct.Refute

/-!
`dq_convert` reads the byte stride between sequences of dQ in 32 bits. AITER passes a longer one
without a check. This file gives a launch that shows it: two sequences of 131072 rows, 128 heads and
head size 128, in the contiguous tensors that AITER allocates itself. The stride is 2^32 bytes, so
the second sequence is stored over the first.
-/

namespace AMDGPU.AITER.DqConvert

open Lowering (Firmware)
open Lowering.Contract (starts_launchState)
open BwdPreprocess (Grid dispatch Starts)

/-- What the host passes for contiguous tensors with sequences of one length. -/
structure Contiguous (a : Args) (batch rows heads headDim : Nat) : Prop where
  loadRow : a.loadRow.toNat = 4 * headDim
  loadHead : a.loadHead.toNat = rows * (4 * headDim)
  loadBatch : a.loadBatch.toNat = heads * (rows * (4 * headDim))
  storeHead : a.storeHead.toNat = 2 * headDim
  storeRow : a.storeRow.toNat = heads * (2 * headDim)
  storeBatch : a.storeBatch.toNat = rows * (heads * (2 * headDim))
  rowCount : a.rows.toNat = rows
  width : a.headDim.toNat = headDim
  /-- The two tensors lie apart, below address 2^48. -/
  apart : a.accumulator.toNat + batch * (heads * (rows * (4 * headDim))) ≤ a.dq.toNat ∧
    a.dq.toNat + batch * (rows * (heads * (2 * headDim))) ≤ 2 ^ 48

/-- On either firmware some launch with contiguous tensors reaches a state in which two workgroups
have conflicting stores to dQ outstanding. No final memory and no choice of accessible memory makes
the launch correct. -/
def SequencesCollide (target : Target) (words descriptor : List Nat) : Prop :=
  ∃ entries abi, Decode.codeInMode target abi.mode words = .ok entries ∧ launchAbi descriptor = .ok abi ∧
    ∀ firmware : Firmware,
      ∃ (a : Args) (batch rows heads : Nat) (kernarg : BitVec 64)
        (start : Machine (Grid.Group ⟨(rows + 63) / 64, heads, batch⟩) 4),
        (dispatch 4 ⟨(rows + 63) / 64, heads, batch⟩ kernarg start.global).Legal abi ∧
        Starts abi firmware kernarg start ∧ a.Passed kernarg start.global ∧
        Contiguous a batch rows heads 128 ∧
        (∃ m, Machine.Reachable (Decode.program entries) start m ∧ m.Race) ∧
        ∀ access final bound, ¬start.Correct (Decode.program entries) access final bound

namespace Collision

def grid : Grid := ⟨2048, 128, 2⟩

def args : Args where
  accumulator := 0x40000000000
  dq := 0x50000000000
  loadHead := 0x4000000
  loadBatch := 0x200000000
  loadRow := 0x200
  storeHead := 0x100
  storeBatch := 0x100000000
  storeRow := 0x8000
  rows := 0x20000
  headDim := 0x80
  lengths := 0
  starts := 0

def kernarg : BitVec 64 := 0x1000

/-- The argument that covers an offset, if one does. -/
def argumentByte (offset : Nat) : Nat :=
  match args.fields.find? fun field => field.1 ≤ offset && offset < field.1 + field.2.1 with
  | some (from', _, value) => value / 2 ^ (8 * (offset - from')) % 2 ^ 8
  | none => 0

/-- The arguments, and zero everywhere else. -/
def memory : Memory := fun byte =>
  if 0x1000 ≤ byte ∧ byte < 0x10c0 then BitVec.ofNat 8 (argumentByte (byte - 0x1000)) else 0

def start (abi : Lowering.Abi) (firmware : Firmware) : Machine grid.Group 4 :=
  Lowering.Contract.launchState abi firmware (dispatch 4 grid kernarg memory) 0 memory fun _ => 0

/-- Tile 1 of head 0 in a sequence. gfx942 drops the stores of tile 0. -/
def group (sequence : Fin 2) : grid.Group := (⟨1, by decide⟩, ⟨0, by decide⟩, sequence)

/-- A wave with a store to global memory outstanding. -/
def storing (w : Wave) : Bool := w.outstanding.any fun op => !(op.stores .global).isEmpty

/-- Let a wave run alone until it meets `stop` or waits at a barrier. Its memory operations complete
only when it cannot go on without them. The result is the schedule, the
last first, and the state. -/
def runWave {Group : Type} [DecidableEq Group] (stop : Wave → Bool) (program : Program) (g : Group)
    (i : Fin 4) : Nat → List (Machine.Agent Group 4) × Machine Group 4 →
      List (Machine.Agent Group 4) × Machine Group 4
  | 0, state => state
  | fuel + 1, (schedule, m) =>
    if stop (m.wave g i) || (m.wave g i).status == .barrier then (schedule, m)
    else
      match [Machine.Agent.issue g i, .lgkm g i 0, .vm g i].findSome? fun agent =>
          (m.act? program agent).map (agent, ·) with
      | some (agent, m') => runWave stop program g i fuel (agent :: schedule, m')
      | none => (schedule, m)

/-- All waves of a group in turn, until wave 0 meets `stop`. -/
def runGroup {Group : Type} [DecidableEq Group] (stop : Wave → Bool) (program : Program) (g : Group) :
    Nat → List (Machine.Agent Group 4) × Machine Group 4 →
      List (Machine.Agent Group 4) × Machine Group 4
  | 0, state => state
  | rounds + 1, state =>
    let state := runWave stop program g 0 1000 state
    if stop (state.2.wave g 0) then state
    else
      let state := [1, 2, 3].foldl (fun state i => runWave stop program g i 1000 state) state
      match state.2.act? program (.barrier g) with
      | some m => runGroup stop program g rounds (.barrier g :: state.1, m)
      | none => state

end Collision

end AMDGPU.AITER.DqConvert
