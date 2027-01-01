import AMDGPU.AITER.DqConvertCollision
import AMDGPU.AITER.DqConvertDomain

/-!
The gfx942 `dq_convert` reads each pair of BF16 numbers back from LDS and stores it to dQ without a
`s_waitcnt` in between, only with a `s_barrier`. "Barrier instructions do not wait for any counters to
go to zero" (CDNA3 ISA, `S_BARRIER`), and a program "must insert S_WAITCNT instructions to ensure that
previous operations have completed" (section 4.4). The store may therefore take the register before the
load has written it. This file states that for a small launch that has no other defect.
-/

namespace AMDGPU.AITER.DqConvert

open Lowering (Firmware)
open BwdPreprocess (Grid dispatch Starts)

/-- The arguments that the host passes for an input. -/
structure Args.Describes (a : Args) (x : Input) : Prop where
  loadRow : a.loadRow.toNat = x.loadRow
  loadHead : a.loadHead.toNat = x.loadHead
  loadBatch : a.loadBatch.toNat = x.loadBatch
  storeHead : a.storeHead.toNat = x.storeHead
  storeRow : a.storeRow.toNat = x.storeRow
  storeBatch : a.storeBatch.toNat = x.storeBatch
  rowCount : a.rows.toNat = x.length 0
  width : a.headDim.toNat = x.headDim
  pointers : a.accumulator.toNat < 2 ^ 48 ∧ a.dq.toNat < 2 ^ 48 ∧
    a.accumulator.toNat % 16 = 0 ∧ a.dq.toNat % 16 = 0

/-- The next instruction may not issue yet, since an outstanding load has still to write a register that it
uses. -/
def _root_.AMDGPU.Wave.UsesUnfinishedLoad (program : Program) (w : Wave) : Prop :=
  w.status = .running ∧ ∃ instr size, program w.pc = some (instr, size) ∧ w.Blocked instr

/-- On either firmware some launch of the PTX domain that AITER gives to `dq_convert`, and whose rows
it all finds, reaches such a use. No final memory and no choice of accessible memory makes it correct. -/
def ReadsUnfinishedLoad (target : Target) (words descriptor : List Nat) : Prop :=
  ∃ entries abi, Decode.codeInMode target abi.mode words = .ok entries ∧ launchAbi descriptor = .ok abi ∧
    ∀ firmware : Firmware,
      ∃ (x : Input) (a : Args) (kernarg : BitVec 64)
        (start : Machine (Grid.Group ⟨(x.length 0 + 63) / 64, x.heads, x.batch⟩) 4),
        InDomain x ∧ Served target x ∧ a.Describes x ∧
        (dispatch 4 ⟨(x.length 0 + 63) / 64, x.heads, x.batch⟩ kernarg start.global).Legal abi ∧
        Starts abi firmware kernarg start ∧ a.Passed kernarg start.global ∧
        (∃ m, Machine.Reachable (Decode.program entries) start m ∧
          ∃ g i, (m.wave g i).UsesUnfinishedLoad (Decode.program entries)) ∧
        ∀ access final bound, ¬start.Correct (Decode.program entries) access final bound

namespace Unwaited

/-- One sequence of 64 rows with 2 heads of size 128, in contiguous tensors. -/
def input : Input where
  varlen := false
  batch := 1
  heads := 2
  headDim := 128
  length _ := 64
  first _ := 0
  totalRows := 64
  rowStride := 256
  headStride := 128
  batchStride := 16384
  deterministic := false
  splits := 1
  keys := 512

def grid : Grid := ⟨(input.length 0 + 63) / 64, input.heads, input.batch⟩

def args : Args where
  accumulator := 0x40000000000
  dq := 0x50000000000
  loadHead := 0x8000
  loadBatch := 0x10000
  loadRow := 0x200
  storeHead := 0x100
  storeBatch := 0x8000
  storeRow := 0x200
  rows := 0x40
  headDim := 0x80
  lengths := 0
  starts := 0

def kernarg : BitVec 64 := 0x1000

def argumentByte (offset : Nat) : Nat :=
  match args.fields.find? fun field => field.1 ≤ offset && offset < field.1 + field.2.1 with
  | some (from', _, value) => value / 2 ^ (8 * (offset - from')) % 2 ^ 8
  | none => 0

def memory : Memory := fun byte =>
  if 0x1000 ≤ byte ∧ byte < 0x10c0 then BitVec.ofNat 8 (argumentByte (byte - 0x1000)) else 0

def start (abi : Lowering.Abi) (firmware : Firmware) : Machine grid.Group 4 :=
  Lowering.Contract.launchState abi firmware (dispatch 4 grid kernarg memory) 0 memory fun _ => 0

def group : grid.Group := (⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩)

/-- Whether the next instruction may not issue yet, since an outstanding load has still to write a register that it
uses. -/
def meets (program : Program) (w : Wave) : Bool :=
  w.status == .running && match program w.pc with
  | some (instr, _) => w.vm.any (·.blocks instr) || (w.lgkm ++ w.flat).any (·.hazard instr)
  | none => false

/-- The state after the workgroup has run until wave 0 is about to use such a register. -/
def final (program : Program) (firmware : Firmware) (abi : Lowering.Abi) : Machine grid.Group 4 :=
  (Collision.runGroup (meets program) program group 8 ([], start abi firmware)).2

end Unwaited

end AMDGPU.AITER.DqConvert
