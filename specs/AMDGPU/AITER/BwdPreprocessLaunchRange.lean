import AMDGPU.AITER.BwdPreprocessSelect

/-!
The launches of `_bwd_preprocess` that a certificate covers, as far as the conditions are neither the PTX ones nor
those of another page (`docs/amdgpu/differences/bwd-preprocess-launch.md`). `BwdPreprocessLaunchRangeProof` shows that
the precondition of the certificates consists of these, the PTX ones and those of the other pages.
-/

namespace AMDGPU.AITER.BwdPreprocess.Select

/-- The `storageBytes` bytes from the address on. Triton takes the size of the whole storage, and the address is that
of the first element of the view, so for a view with an offset the range goes past the end of the storage. -/
def Pointer.Spans (pointer : Pointer) (byte : Nat) : Prop :=
  pointer.address ≤ byte ∧ byte < pointer.address + pointer.storageBytes

/-- The launch with arguments in the `kernargBytes` bytes from `kernarg` on. -/
structure Call.LaunchServed (call : Call) (kernarg kernargBytes : Nat) : Prop where
  /-- The grid has a workgroup. Triton launches nothing for an empty one. -/
  grid : 0 < call.batch ∧ 0 < call.heads ∧ 0 < call.longest
  deltaAligned : call.delta.address % 16 = 0
  kernargAligned : kernarg % 8 = 0
  offsetsAligned : ∀ packed ∈ call.packed, packed.2.address % 4 = 0
  /-- `Delta` has no more bytes than the rows that it holds. -/
  allocated : call.delta.storageBytes = 4 * call.deltaElements
  /-- The storages of the inputs hold their views. -/
  outHolds : call.Holds call.out call.outStrides
  dOutHolds : call.Holds call.dOut call.dOutStrides
  offsetsHold : ∀ packed ∈ call.packed, 4 * (call.batch + 1) ≤ packed.2.storageBytes
  /-- `Delta` is apart from the inputs, `cu_seqlens_q` and the arguments. The inputs may overlap. -/
  separate : ∀ byte, call.delta.Spans byte → ¬call.out.Spans byte ∧ ¬call.dOut.Spans byte ∧
    (∀ packed ∈ call.packed, ¬packed.2.Spans byte) ∧ ¬(kernarg ≤ byte ∧ byte < kernarg + kernargBytes)

end AMDGPU.AITER.BwdPreprocess.Select
