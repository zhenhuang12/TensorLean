import AMDGPU.Shared.KernelLayout
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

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

/-- The steps, in elements, from batch to batch and from head to head for which `bwd_kernel_fused_noncausal` is
certified to read the log-sum-exp and `dO · O`. The rows of a head are contiguous. -/
def StepsServed (batch head : ℤ) : Prop := 0 ≤ batch ∧ 0 ≤ head ∧ 16 ∣ batch ∧ 16 ∣ head

/-- PTX places both, for problems of one length, at `(b * H + h) * rows + i`, where `rows` is the length or the length
rounded up to 128. These are served steps if 16 divides the length. -/
theorem stepsServed_of_rows {H rows : ℕ} (divides : 16 ∣ rows) :
    StepsServed (H * rows) rows ∧ ∀ b h i : ℤ, (b * H + h) * rows + i = b * (H * rows) + h * rows + i := by
  have divided : (16 : ℤ) ∣ rows := by exact_mod_cast divides
  exact ⟨⟨by positivity, by positivity, divided.mul_left _, divided⟩, fun b h i => by ring⟩

end AMDGPU.Shared
