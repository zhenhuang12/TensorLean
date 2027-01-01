import AMDGPU.AITER.BwdPreprocess
import AMDGPU.Frontend.DecodeMode

/-!
How AITER launches `dq_convert`: `fmha_bwd_post_kernel_args` and the grid in `mha_bwd.cu`. Strides
count bytes, as the host passes them.
-/

namespace AMDGPU.AITER.DqConvert

open AMDGPU.AITER.BwdPreprocess (Grid)
open AMDGPU.Lowering (Abi)

/-- The arguments. gfx942 reads the low words of the strides between heads and sequences. -/
structure Args where
  accumulator : BitVec 64
  dq : BitVec 64
  loadHead : BitVec 64
  loadBatch : BitVec 64
  loadRow : Word
  storeHead : BitVec 64
  storeBatch : BitVec 64
  storeRow : Word
  rows : Word
  headDim : Word
  /-- The prefix sums of the lengths, for sequences of several lengths. -/
  lengths : BitVec 64
  /-- The first rows of the sequences. -/
  starts : BitVec 64

/-- Offset, size and value of each argument. -/
def Args.fields (a : Args) : List (Nat × Nat × Nat) :=
  [(0x00, 8, a.accumulator.toNat), (0x10, 8, a.dq.toNat), (0x20, 8, a.loadHead.toNat),
    (0x30, 8, a.loadBatch.toNat), (0x40, 4, a.loadRow.toNat), (0x50, 8, a.storeHead.toNat),
    (0x60, 8, a.storeBatch.toNat), (0x70, 4, a.storeRow.toNat), (0x80, 4, a.rows.toNat),
    (0x90, 4, a.headDim.toNat), (0xa0, 8, a.lengths.toNat), (0xb0, 8, a.starts.toNat)]

/-- Memory holds every argument, little endian. -/
def Args.Passed (a : Args) (kernarg : BitVec 64) (memory : Memory) : Prop :=
  ∀ field ∈ a.fields, ∀ k < field.2.1,
    (memory (kernarg.toNat + field.1 + k)).toNat = field.2.2 / 2 ^ (8 * k) % 2 ^ 8

/-- The four captured descriptors flush binary32 denormals and clear `IEEE` and `DX10_CLAMP`. The interface
holds that mode, and the program is decoded in it. -/
def launchAbi (descriptor : List Nat) : Except String Abi :=
  Abi.ofDescriptor descriptor 8 (descriptor.getD 0 0)

end AMDGPU.AITER.DqConvert
