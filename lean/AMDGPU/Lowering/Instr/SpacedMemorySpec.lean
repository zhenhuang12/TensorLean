import AMDGPU.Lowering.Instr.PollSpec
import AMDGPU.Lowering.Instr.SpacedSpec
import AMDGPU.Lowering.Instr.TransferSpec

/-! Wait states for the sequences of the PTX rows that access memory or repeat (`Instr.requiredStates`). -/

namespace AMDGPU.Lowering.Rows

open Instr (wellSpaced)

/-- The loop that polls a counter needs no idle state, in any number of turns. -/
def PollSpacedExpected : Prop :=
  ∀ (target : Target) (blank value addr s turns : Nat) (limit : SSrc) (offset : Int),
    wellSpaced target ((List.replicate turns
      (pollTurn blank value addr s limit ++ [.cbranch .scc1 offset])).flatten) = true

/-- A copy: how many words, and between which addresses. -/
structure CopyStep where
  count : Nat
  temp : Nat
  src : Address
  dst : Address

def CopyStep.code (step : CopyStep) : List Instr :=
  [.load step.count step.temp step.src, waitAll, .store step.count step.temp step.dst, .nop 1]

/-- Any number of copies. A store of more than 64 bits still reads its data when the next instruction is
issued, so one idle state precedes the load that overwrites them. Without it the check fails for four words. -/
def CopiesSpacedExpected : Prop :=
  (∀ (target : Target) (steps : List CopyStep), wellSpaced target (steps.flatMap CopyStep.code) = true) ∧
  ∀ target : Target, wellSpaced target [.store 4 0 (.lds 8 0), .load 4 0 (.lds 9 0)] = false

/-- One word of a box, one byte of `cp.async` with a source size, and a reduction. -/
def TransfersSpacedExpected : Prop :=
  ∀ (target : Target) (src dst : Address) (temp saved : Nat),
    (∀ within : Nat, wellSpaced target (boxBefore temp saved within ++ [.load 1 temp src] ++ fillAfter saved ++
      [waitAll, .store 1 temp dst]) = true) ∧
    (∀ (below byte : Nat) (size : VSrc), saved + 1 < below →
      (∀ index : Nat, index ∈ Instr.addressScalars src ++ Instr.addressScalars dst → index < saved) →
      wellSpaced target (fillBefore temp saved below byte size ++
        [.narrowLoad ⟨false, false, .word⟩ temp src] ++ fillAfter saved ++
        [waitAll, .narrowStore false false temp dst]) = true) ∧
    ∀ op : AtomicOp, wellSpaced target [.load 1 temp src, waitAll, .atomic op none dst temp 0] = true

/-- Any other sequence has its wait states after `padded`, which only inserts `s_nop`. -/
def PaddedSpacedExpected : Prop :=
  ∀ (target : Target) (code : List Instr), wellSpaced target (padded target code) = true

end AMDGPU.Lowering.Rows
