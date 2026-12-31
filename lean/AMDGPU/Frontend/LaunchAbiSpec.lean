import AMDGPU.Frontend.Captures
import AMDGPU.Frontend.LaunchAbi
import AMDGPU.Lowering.Contract.LaunchSpec

/-!
Expected launch interface of a kernel read from its file. The conditions that `Dispatch.Legal` puts on
the code object, and not on the launch, hold for every kernel that is read. No proofs are imported.
-/

namespace AMDGPU.Frontend

open Lowering (Abi Dispatch SrcType SrcVar)

/-- The interface has the sizes, the alignment and the mode of the file, the user SGPRs are as many as its fields
take, and the preloaded words are inside the kernarg segment. Each firmware enters at one of the entry
points, and each entry point belongs to one. -/
def AbiExpected : Prop :=
  ∀ (file : File) (name : String) (k : Kernel) (addedLds : Nat) (abi : Abi),
    file.kernel name = .ok k → k.abi addedLds = .ok abi →
    abi.kernargBytes = k.metadata.kernargBytes ∧ abi.kernargAlign = k.metadata.kernargAlign ∧
    abi.ldsBytes = k.metadata.groupBytes + addedLds ∧ abi.privateBytes = k.metadata.privateBytes ∧
    abi.mode = k.descriptor.mode ∧
    (∀ L : Dispatch, (abi.userWords L .preloading).length = abi.userSgprCount) ∧
    abi.userSgprCount ≤ 16 ∧ 4 * (abi.preloadOffset + abi.preloadLength) ≤ abi.kernargBytes ∧
    abi.firstPc 0 .plain = k.plainEntry ∧ abi.firstPc 0 .preloading = k.preloadedEntry ∧
    ∀ pc, pc ∈ k.entryPoints ↔ ∃ firmware, abi.firstPc 0 firmware = pc

/-- The interface of the captured kernels: the kernarg pointer in `s0` and `s1`, then 14 preloaded
words, then the workgroup ids. The kernarg size differs, and gfx942's `attn_fwd` has a
private segment. -/
def capturedAbi (kernargBytes ldsBytes privateBytes : Nat) : Abi :=
  { userSgprCount := 16, preloadLength := 14, kernargBytes, kernargAlign := 8, ldsBytes, privateBytes
    mode := .standard }

/-- What `Abi` holds, as values that can be compared. -/
def abiFields (abi : Abi) : List Nat × List Bool × Option (BitVec 32) × Nat :=
  ([abi.userSgprCount, abi.preloadLength, abi.preloadOffset, abi.workItemId, abi.kernargBytes,
      abi.kernargAlign, abi.ldsBytes, abi.privateBytes, abi.mode],
    [abi.dispatchPtr, abi.queuePtr, abi.kernargPtr, abi.dispatchId, abi.groupIdX, abi.groupIdY,
      abi.groupIdZ], abi.privateSegmentSize, abi.hidden.length)

/-- The group memory of 256, 16384 and 32768 bytes is the `shared` entry of each capture's
`kernel.json`, which Triton's launcher adds to the packet. -/
def CapturedAbiExpected : Prop :=
  ∀ entry ∈ [(Captures.attnFwd950, 168, 32768, 0), (Captures.bwdPreprocess950, 80, 256, 0),
      (Captures.bwdNoncausal950, 232, 16384, 0), (Captures.attnFwd942, 168, 32768, 180),
      (Captures.bwdPreprocess942, 80, 256, 0), (Captures.bwdNoncausal942, 232, 16384, 0)],
    let (file, kernargBytes, added, privateBytes) := entry
    (file.onlyKernel >>= (·.abi added)).map abiFields = .ok (abiFields (capturedAbi kernargBytes added privateBytes))

/-- `Abi.ofDescriptor`, which certificates use on the descriptor's words, gives the same interface for
the captured `_bwd_preprocess`, and its input is the descriptor in the file. -/
def SameAbiExpected : Prop :=
  ∀ entry ∈ [(Captures.bwdPreprocess950, Target.gfx950), (Captures.bwdPreprocess942, .gfx942)],
    entry.1.onlyKernel.map (·.descriptorWords) =
      .ok (Lowering.Contract.capturedDescriptor entry.2) ∧
    (entry.1.onlyKernel >>= fun k => Abi.ofDescriptor k.descriptorWords 8 256).map abiFields =
      (entry.1.onlyKernel >>= (·.abi 256)).map abiFields

/-- A binding is checked against the arguments in the file: `DO` of `_bwd_preprocess` is the pointer
at byte 8. One that reaches over two arguments, or past the last one, is rejected. -/
def BindingFitsExpected : Prop :=
  ∀ file ∈ [Captures.bwdPreprocess950, Captures.bwdPreprocess942],
    (file.onlyKernel.map fun k => [SrcVar.kernarg 8 (.pointer .bool), .kernarg 24 (.int .w32 true),
      .kernarg 12 (.pointer .bool), .kernarg 24 (.int .w64 true), .kernarg 80 (.int .w32 true)].map
        (·.fits k.launchArgs)) = .ok [true, true, false, false, false]

/-- An implicit argument without a value in the launch semantics is rejected with its place. -/
def WrongHiddenExpected : Prop :=
  errorOf (hiddenOf [⟨none, 0, 8, "global_buffer", some "global"⟩,
    ⟨none, 88, 8, "hidden_hostcall_buffer", none⟩]) =
      some "kernarg byte 88: implicit argument hidden_hostcall_buffer is not covered" ∧
  (hiddenOf [⟨none, 0, 8, "global_buffer", some "global"⟩,
    ⟨none, 80, 4, "hidden_block_count_x", none⟩]).map List.length = .ok 1

end AMDGPU.Frontend
