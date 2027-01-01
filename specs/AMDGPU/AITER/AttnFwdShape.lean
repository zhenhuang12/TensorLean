import AMDGPU.Shared.KernelLayout
import AMDGPU.Shared.StorageServed

/-!
The launches that the certificates of AITER's `attn_fwd` cover (`docs/amdgpu/differences/forward-fixed-shape.md`).
Triton compiles one code object for each number of heads, length, head size and scale. `AttnFwdShapeProof` shows that
the launches of the certified builds are these.
-/

namespace AMDGPU.AITER.AttnFwd

open AMDGPU.Shared

/-- The element at `(b, h, m)` of a tensor with the strides `stride_<name>`. -/
def rowPlace (env : SourceEnv) (batch head row : String) (b h m : ℤ) : ℤ :=
  b * env.value ("stride_" ++ batch) + h * env.value ("stride_" ++ head) + m * env.value ("stride_" ++ row)

/-- A storage of `elements` elements of `bytes` bytes has at most `2^31 - 1` bytes. -/
def SmallStorage (elements bytes : ℤ) : Prop := StorageServed elements bytes

/-- What the build of a code object fixes. -/
structure HeadsAndLengths where
  heads : ℕ
  keyHeads : ℕ
  queries : ℕ
  keys : ℕ
  /-- Whether the strides of the log-sum-exp are compiled as multiples of 16. -/
  sumStridesDivide : Bool

/-- The shapes with a certificate. -/
def shapes : List HeadsAndLengths := [⟨2, 2, 128, 128, true⟩, ⟨2, 2, 201, 330, false⟩, ⟨2, 1, 201, 330, false⟩]

/-- The scale of all of them, the binary32 number nearest to `128 ^ (-1 / 2)`. -/
def servedScale : ℚ := 11863283 / 134217728

/-- The launches of `batch` problems that a code object of this shape serves. -/
structure HeadsAndLengths.Served (shape : HeadsAndLengths) (batch : ℤ) (env : SourceEnv) : Prop where
  heads : env.value "HQ" = shape.heads ∧ env.value "HK" = shape.keyHeads
  headDim : env.value "ACTUAL_BLOCK_DMODEL_QK" = 128 ∧ env.value "ACTUAL_BLOCK_DMODEL_V" = 128
  lengths : env.value "MAX_SEQLENS_Q" = shape.queries ∧ env.value "MAX_SEQLENS_K" = shape.keys
  dense : env.value "IS_VARLEN" = 0
  contiguous : ∀ stride ∈ ["qk", "kk", "vn", "on", "lse_m"], env.value ("stride_" ++ stride) = 1
  strides : ∀ stride ∈ ["qz", "qh", "qm", "kz", "kh", "kn", "vz", "vh", "vk", "oz", "oh", "om"],
    0 ≤ env.value ("stride_" ++ stride) ∧ 16 ∣ env.value ("stride_" ++ stride)
  sumStrides : ∀ stride ∈ ["lse_z", "lse_h"], 0 ≤ env.value ("stride_" ++ stride) ∧
    (shape.sumStridesDivide = true → 16 ∣ env.value ("stride_" ++ stride))
  aligned : ∀ pointer ∈ ["Q", "K", "V", "LSE", "Out"], 16 ∣ env.value pointer
  storages : SmallStorage (rowPlace env "qz" "qh" "qm" (batch - 1) (shape.heads - 1) (shape.queries - 1) + 128) 2 ∧
    SmallStorage (rowPlace env "kz" "kh" "kn" (batch - 1) (shape.keyHeads - 1) (shape.keys - 1) + 128) 2 ∧
    SmallStorage (rowPlace env "vz" "vh" "vk" (batch - 1) (shape.keyHeads - 1) (shape.keys - 1) + 128) 2 ∧
    SmallStorage (rowPlace env "oz" "oh" "om" (batch - 1) (shape.heads - 1) (shape.queries - 1) + 128) 2 ∧
    SmallStorage ((batch - 1) * env.value "stride_lse_z" + (shape.heads - 1) * env.value "stride_lse_h" +
      shape.queries) 4

end AMDGPU.AITER.AttnFwd
