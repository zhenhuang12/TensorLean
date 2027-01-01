import AMDGPU.Shared.KernelLayout

/-!
The launches of the PTX attention kernels whose parameters the official AMD kernels take
(`docs/amdgpu/differences/parameters.md`).
-/

namespace AMDGPU.Shared

/-- Tensors, each given by its strides of problems and rows, start every problem at the same row: their problems lie
the same whole number of rows apart. -/
def SameRows (strides : List (ℤ × ℤ)) : Prop :=
  ∃ rows : ℤ, 0 ≤ rows ∧ ∀ stride ∈ strides, stride.1 = rows * stride.2

namespace Flash2

/-- Both strides of the tensors with these names. -/
def problemStrides (env : SourceEnv) (names : List String) : List (ℤ × ℤ) :=
  names.map fun name =>
    (env.value ("params." ++ name ++ "_batch_stride"), env.value ("params." ++ name ++ "_row_stride"))

/-- `flash_fwd_kernel`: one array of first rows serves the keys and the values, and one the queries and the output.
`arrays` are the pointers that the official kernel takes only as first rows and lengths. -/
def StartsServed (arrays : List String) (B : ℕ) (env : SourceEnv) : Prop :=
  B ≤ 1 ∨ (∀ pointer ∈ arrays, env.value pointer = 0) ∨
    (env.value "params.cu_seqlens_k" ≠ 0 ∨ SameRows (problemStrides env ["k", "v"])) ∧
    (env.value "params.cu_seqlens_q" ≠ 0 ∨ SameRows (problemStrides env ["q", "o"]))

/-- `flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel`: the official kernel takes the lengths of both the queries and the
keys, or of neither. Without those of the keys, one array of first rows must serve `K`, `V`, `dK` and `dV`. Without
those of the queries, the log-sum-exp is not where the official kernel reads it. -/
def BackwardStartsServed (B : ℕ) (env : SourceEnv) : Prop :=
  B ≤ 1 ∨ (env.value "params.cu_seqlens_q" = 0 ∧ env.value "params.cu_seqlens_k" = 0) ∨
    env.value "params.cu_seqlens_q" ≠ 0 ∧
      (env.value "params.cu_seqlens_k" ≠ 0 ∨ SameRows (problemStrides env ["k", "v", "dk", "dv"]))

/-- `flash_bwd_convert_dq_kernel`: the official kernel multiplies by nothing. -/
def ConvertServed {α : Type} [One α] (scale : α) : Prop := scale = 1

end Flash2

namespace Flash3

/-- `FlashAttnBwdPostprocessConvertdQ`: as `Flash2.ConvertServed`. -/
def ConvertServed {α : Type} [One α] (scale : α) : Prop := scale = 1

/-- `FlashAttnBwdPreprocess` and `FlashAttnBwdSm90` by the assembly kernels: the head dimensions are equal, above 64
on gfx950 and from 64 on gfx942. -/
def HeadServed (gfx950 : Bool) (d dv : ℕ) : Prop :=
  d = dv ∧ d ≤ 128 ∧ if gfx950 then 64 < d else 64 ≤ d

/-- `FlashAttnFwdSm90` on FP8 by `fmha_fwd_hd128_fp8`: both head dimensions are 128, the keys have neither pages nor
a row of the cache of their own, and a power of two query heads share a key head. The object of gfx950 reads the
first scale of each tensor only, and knows ratios up to 16. -/
def Fp8Served {α : Type} (gfx950 : Bool) (B Hk G D Dv : ℕ) (scale : String → Fin B → Fin Hk → α)
    (env : SourceEnv) : Prop :=
  D = 128 ∧ Dv = 128 ∧ env.value "mainloop.ptr_pagetable" = 0 ∧
  (env.value "mainloop.kv_batch_idx" = 0 ∨ B ≤ 1) ∧ (∃ k, G = 2 ^ k) ∧
  (gfx950 = true → G ≤ 16 ∧ ∀ tensor ∈ ["q", "k", "v"], ∀ b b' h h', scale tensor b h = scale tensor b' h')

end Flash3

end AMDGPU.Shared
