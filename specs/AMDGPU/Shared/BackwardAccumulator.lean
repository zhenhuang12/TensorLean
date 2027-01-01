import Mathlib.Algebra.BigOperators.Fin

/-!
What the official AMD backward kernels add to the accumulator of dQ
(`docs/amdgpu/differences/backward-accumulator.md`). PTX adds `dQ / c` to the split of each key, and a second kernel
multiplies the sum of the splits by `c`. The assembly kernels of AITER and Composable Kernel multiply by `c` before they
add, and choose their own splits.
-/

namespace AMDGPU.Shared

/-- The launches of `flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel` the assembly kernels take: they have one
accumulator, and no parameter for more. -/
def OneSplit (splits : ℕ) : Prop := splits = 1

/-- For one element of dQ, `ptx` are the exact values PTX adds to its splits, and `official` those the AMD kernel adds
to its own. Only the sum over the splits is related. -/
def AccumulatorServed {α : Type} [Semiring α] {N M : ℕ} (c : α) (ptx : Fin N → α) (official : Fin M → α) : Prop :=
  ∑ split, official split = c * ∑ split, ptx split

end AMDGPU.Shared
