import AMDGPU.Frontend.Captures
import AMDGPU.Frontend.LaunchAbi

/-!
Expected launch interface of a kernel read from its file. The conditions that `Dispatch.Legal` puts on
the code object, and not on the launch, hold for every kernel that is read. No proofs are imported.
-/

namespace AMDGPU.Frontend

open Lowering (Abi Dispatch SrcType SrcVar)

/-- The interface has the sizes of the file, the user SGPRs are as many as its fields take, and the
preloaded words are inside the kernarg segment. Firmware without preloading passes the pointers alone and
starts at the first instruction. Every first instruction is one of the entry points. -/
def AbiExpected : Prop :=
  ∀ (file : File) (name : String) (k : Kernel) (addedLds : Nat) (abi : Abi),
    file.kernel name = .ok k → k.abi addedLds = .ok abi →
    abi.kernargBytes = k.metadata.kernargBytes ∧ abi.ldsBytes = k.metadata.groupBytes + addedLds ∧
    abi.kernargAlign = k.metadata.kernargAlign ∧
    (∀ L : Dispatch, (abi.userWords L .preloading).length = abi.userSgprCount) ∧ abi.userSgprCount ≤ 16 ∧
    4 * (abi.preloadOffset + abi.preloadLength) ≤ abi.kernargBytes ∧
    abi.firstPc 0 .plain = 0 ∧ abi.firstPc 0 .preloading = k.preloadedEntry ∧
    ∀ firmware, abi.firstPc 0 firmware ∈ k.entryPoints

/-- The interface of the captured kernels: the kernarg pointer in `s0` and `s1`, then 14 preloaded
words, then the workgroup ids. Only the kernarg size differs. -/
def capturedAbi (kernargBytes ldsBytes : Nat) : Abi :=
  { userSgprCount := 16, preloadLength := 14, kernargBytes, kernargAlign := 8, ldsBytes }

/-- What `Abi` holds, as values that can be compared. -/
def abiFields (abi : Abi) : List Nat × List Bool × Option (BitVec 32) × Nat :=
  ([abi.userSgprCount, abi.preloadLength, abi.preloadOffset, abi.workItemId, abi.kernargBytes,
      abi.kernargAlign, abi.ldsBytes],
    [abi.dispatchPtr, abi.queuePtr, abi.kernargPtr, abi.dispatchId, abi.groupIdX, abi.groupIdY,
      abi.groupIdZ], abi.privateSegmentSize, abi.hidden.length)

/-- The group memory of 256, 16384 and 32768 bytes is the `shared` entry of each capture's
`kernel.json`, which Triton's launcher adds to the packet. -/
def CapturedAbiExpected : Prop :=
  ∀ entry ∈ [(Captures.attnFwd950, 168, 32768), (Captures.bwdPreprocess950, 80, 256),
      (Captures.bwdNoncausal950, 232, 16384), (Captures.attnFwd942, 168, 32768),
      (Captures.bwdPreprocess942, 80, 256), (Captures.bwdNoncausal942, 232, 16384)],
    let (file, kernargBytes, added) := entry
    (file.onlyKernel >>= (·.abi added)).map abiFields = .ok (abiFields (capturedAbi kernargBytes added))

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
