import AMDGPU.AITER.AttnFwdShape

/-!
The launches that the certificate of AITER's `bwd_kernel_fused_noncausal` covers
(`docs/amdgpu/differences/backward-fixed-shape.md`). `BwdNoncausalShapeProof` shows that the launches of the
certified build are these.
-/

namespace AMDGPU.AITER.BwdNoncausal

open AMDGPU.Shared AttnFwd

/-- The launches of `batch` problems with two heads, `queries` queries and `keys` keys that the code object serves. -/
structure ShapeServed (batch queries keys : ℤ) (env : SourceEnv) : Prop where
  heads : env.value "HQ" = 2 ∧ env.value "HK" = 2
  headDim : env.value "ACTUAL_HEAD_DIM_QK" = 128 ∧ env.value "ACTUAL_HEAD_DIM_V" = 128
  lengths : env.value "max_seqlen_q" = queries ∧ env.value "max_seqlen_k" = keys ∧ 16 ∣ queries ∧ 16 ∣ keys
  dense : env.value "IS_VARLEN" = 0
  contiguous : ∀ stride ∈ ["qd", "kd", "vd", "dqd", "dkd", "dvd", "dod", "lse_m", "delta_m"],
    env.value ("stride_" ++ stride) = 1
  strides : ∀ stride ∈ ["qb", "qh", "qm", "kb", "kh", "kn", "vb", "vh", "vn", "dqb", "dqh", "dqm", "dkb", "dkh",
      "dkn", "dvb", "dvh", "dvn", "dob", "doh", "dom", "lse_b", "lse_h", "delta_b", "delta_h"],
    0 ≤ env.value ("stride_" ++ stride) ∧ 16 ∣ env.value ("stride_" ++ stride)
  aligned : ∀ pointer ∈ ["Q", "K", "V", "DO", "DQ", "DK", "DV", "M", "Delta"], 16 ∣ env.value pointer
  storages :
    (∀ tensor ∈ [("qb", "qh", "qm"), ("dqb", "dqh", "dqm"), ("dob", "doh", "dom")],
      SmallStorage (rowPlace env tensor.1 tensor.2.1 tensor.2.2 (batch - 1) 1 (queries - 1) + 128) 2) ∧
    (∀ tensor ∈ [("kb", "kh", "kn"), ("vb", "vh", "vn"), ("dkb", "dkh", "dkn"), ("dvb", "dvh", "dvn")],
      SmallStorage (rowPlace env tensor.1 tensor.2.1 tensor.2.2 (batch - 1) 1 (keys - 1) + 128) 2) ∧
    ∀ tensor ∈ ["lse", "delta"],
      SmallStorage ((batch - 1) * env.value ("stride_" ++ tensor ++ "_b") +
        env.value ("stride_" ++ tensor ++ "_h") + queries) 4

end AMDGPU.AITER.BwdNoncausal
