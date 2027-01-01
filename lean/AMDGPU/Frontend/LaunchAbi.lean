import AMDGPU.Frontend.Kernel
import AMDGPU.Lowering.Launch

/-!
The launch interface of a kernel read from its file, for the specifications in `Lowering`. With it a
certificate takes registers, kernarg size and entry points from the captured bytes.
-/

namespace AMDGPU.Frontend

open Lowering (Abi HiddenArg)

/-- The implicit arguments whose values the launch semantics define, by `.value_kind`. -/
def hiddenArgs : List (String × HiddenArg) :=
  [("hidden_block_count_x", .blockCount .x), ("hidden_block_count_y", .blockCount .y),
    ("hidden_block_count_z", .blockCount .z), ("hidden_group_size_x", .groupSize .x),
    ("hidden_group_size_y", .groupSize .y), ("hidden_group_size_z", .groupSize .z),
    ("hidden_remainder_x", .remainder .x), ("hidden_remainder_y", .remainder .y),
    ("hidden_remainder_z", .remainder .z)]

/-- The implicit arguments of a signature with their offsets. `hidden_none` is only space. -/
def hiddenOf : List Param → Result (List (HiddenArg × Nat))
  | [] => .ok []
  | param :: rest => do
    let later ← hiddenOf rest
    if !"hidden_".toList.isPrefixOf param.kind.toList || param.kind == "hidden_none" then
      return later
    match hiddenArgs.lookup param.kind with
    | some hidden => return (hidden, param.offset) :: later
    | none => .error s!"kernarg byte {param.offset}: implicit argument {param.kind} is not covered"

/-- What a launch passes to the kernel. `addedLds` is the group memory the host asks for in the
dispatch packet, on top of the descriptor's fixed size. -/
def Kernel.abi (k : Kernel) (addedLds : Nat := 0) : Result Abi := do
  let d := k.descriptor
  let hidden ← hiddenOf k.params
  if small : d.workItemDims < 3 then
    return {
      userSgprCount := d.userSgprs, dispatchPtr := d.dispatchPtr, queuePtr := d.queuePtr
      kernargPtr := d.kernargPtr, dispatchId := d.dispatchId
      privateSegmentSize := if d.privateSizeSgpr then some (BitVec.ofNat 32 d.privateBytes) else none
      privateBytes := d.privateBytes
      preloadLength := d.preloadWords, preloadOffset := d.preloadOffset
      groupIdX := d.groupIdX, groupIdY := d.groupIdY, groupIdZ := d.groupIdZ
      workItemId := ⟨d.workItemDims, small⟩, kernargBytes := k.metadata.kernargBytes
      kernargAlign := k.metadata.kernargAlign
      ldsBytes := d.groupBytes + addedLds, hidden, mode := d.mode }
  else .error s!"{k.name}: ENABLE_VGPR_WORKITEM_ID is {d.workItemDims}"

/-- The explicit arguments, against which `SrcVar.fits` checks a binding. -/
def Kernel.launchArgs (k : Kernel) : List Launch.Arg :=
  (k.params.filter fun param => !"hidden_".toList.isPrefixOf param.kind.toList).map fun param =>
    { offset := param.offset, size := param.size }

end AMDGPU.Frontend
