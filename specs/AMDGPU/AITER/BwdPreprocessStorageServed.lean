import AMDGPU.AITER.BwdPreprocessServed

/-!
The storage limit of the `_bwd_preprocess` certificates is `StorageServed` of its three tensors.
-/

namespace AMDGPU.AITER.BwdPreprocess.Shared

open AMDGPU.Shared

theorem Launch.within2GB_iff (launch : Launch) : launch.Within2GB ↔
    StorageServed launch.call.out.storageBytes 1 ∧ StorageServed launch.call.dOut.storageBytes 1 ∧
      StorageServed launch.call.delta.storageBytes 1 := by
  simp only [Launch.Within2GB, _root_.AMDGPU.AITER.BwdPreprocess.Select.Call.Within2GB, StorageServed]
  omega

end AMDGPU.AITER.BwdPreprocess.Shared
