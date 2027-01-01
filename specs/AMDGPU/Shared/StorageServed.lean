import Mathlib.Algebra.Order.Ring.Int

/-!
The launches on which AITER's Triton kernels are claimed to stay within their buffers, where the PTX certificates
show a launch that does not (`docs/amdgpu/differences/ptx-defects.md`). Triton marks a buffer of this size with
`tt.pointer_range = 32`, and the certified code objects are compiled for it.
-/

namespace AMDGPU.Shared

/-- A storage of `elements` elements of `bytes` bytes has at most `2^31 - 1` bytes. -/
def StorageServed (elements bytes : ℤ) : Prop := elements * bytes < 2 ^ 31

end AMDGPU.Shared
