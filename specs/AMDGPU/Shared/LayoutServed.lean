import AMDGPU.Shared.KernelLayout

/-!
Where the official AMD kernels place the log-sum-exp, `dO · O` and the accumulator of dQ, and the launches whose
log-sum-exp they can place as PTX does (`docs/amdgpu/differences/layout.md`).
-/

namespace AMDGPU.Shared

namespace Flash2

/-- `flash_fwd_kernel` and one split of `flash_fwd_splitkv_kernel`: the log-sum-exp of several problems has
contiguous rows, and its problems follow each other only if no array places the problems. `arrays` are the pointers
that the official kernel takes only in its group mode. -/
def LogSumServed (arrays : List String) (B : ℕ) (env : SourceEnv) : Prop :=
  B ≤ 1 ∨
    env.value "params.seqlenq_ngroups_swapped" = 0 ∧
      (env.value "params.unpadded_lse" ≠ 0 ∨ ∀ pointer ∈ arrays, env.value pointer = 0)

/-- Several splits of `flash_fwd_splitkv_kernel`: PTX always stores problem after problem, the group mode of
Composable Kernel stores the rows of all problems together. -/
def SplitServed (arrays : List String) (B : ℕ) (env : SourceEnv) : Prop :=
  B ≤ 1 ∨ ∀ pointer ∈ arrays, env.value pointer = 0

/-- The pointers that `fmha_fwd_hd128_bf16` takes only in its group mode. -/
def asmArrays : List String :=
  ["params.cu_seqlens_q", "params.cu_seqlens_k", "params.leftpad_k", "params.seqused_k"]

/-- Those of `FmhaFwdKernel`, whose batch mode takes the lengths of the keys. -/
def ckArrays : List String := ["params.cu_seqlens_q", "params.cu_seqlens_k", "params.leftpad_k"]

/-- Those of `FmhaFwdSplitKVKernel`. Its batch mode takes the lengths of the keys one by one, as `cu_seqlens_k` gives
them when it is not cumulative. -/
def splitArrays (env : SourceEnv) : List String :=
  if env.value "params.is_seqlens_k_cumulative" ≠ 0 then ckArrays
  else ["params.cu_seqlens_q", "params.leftpad_k"]

end Flash2

/-- The shape of the workspaces of a backward pass: heads, rows and columns. With `starts`, the rows of all
problems, `total` of them, are together. -/
structure Workspace where
  heads : ℕ
  columns : ℕ
  length : ℕ
  total : ℕ
  starts : Option (ℕ → ℕ)

namespace Workspace

variable (space : Workspace)

/-- The element of `dO · O` of problem `b`, head `h`, row `i`, in AITER. The log-sum-exp has the same place. -/
def rowPlace (b h i : ℕ) : ℕ :=
  match space.starts with
  | some first => h * space.total + first b + i
  | none => (b * space.heads + h) * space.length + i

/-- The element of the accumulator of dQ in AITER: as `rowPlace`, with `columns` elements a row. -/
def accumPlace (b h i d : ℕ) : ℕ := space.rowPlace b h i * space.columns + d

/-- The element in Composable Kernel: a problem starts at row `first`, as the host says, and has `rows` rows, its `splits` splits of
a head follow each other, then the next head. -/
def splitAccumPlace (first splits rows h s i d : ℕ) : ℕ :=
  first * space.columns + ((h * splits + s) * rows + i) * space.columns + d

end Workspace

end AMDGPU.Shared
