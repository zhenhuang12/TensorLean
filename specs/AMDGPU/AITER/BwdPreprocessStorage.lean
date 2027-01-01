import AMDGPU.AITER.BwdPreprocessSelect

/-!
The calls of `_bwd_preprocess` whose three storages have at most `2^31 - 1` bytes, and the other ones. AITER
computes element indices in 32 bits and does not check the size of a storage, so the index can wrap in the other
ones (`docs/amdgpu/differences/bwd-preprocess-storage.md`).
-/

namespace AMDGPU.AITER.BwdPreprocess.Select

/-- The storage limit under which Triton sets `tt.pointer_range`. -/
def Call.Within2GB (call : Call) : Prop :=
  call.out.storageBytes ≤ 2 ^ 31 - 1 ∧ call.dOut.storageBytes ≤ 2 ^ 31 - 1 ∧
    call.delta.storageBytes ≤ 2 ^ 31 - 1

/-- Some storage has more than `2^31 - 1` bytes. -/
def Call.Oversized (call : Call) : Prop :=
  2 ^ 31 - 1 < call.out.storageBytes ∨ 2 ^ 31 - 1 < call.dOut.storageBytes ∨
    2 ^ 31 - 1 < call.delta.storageBytes

end AMDGPU.AITER.BwdPreprocess.Select
