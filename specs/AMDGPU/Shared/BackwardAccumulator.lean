import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith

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

/-- The bound on what the AMD kernel leaves. PTX allows an error of `7e-2 * scale + 1e-5` in each split of `dQ / c`. The
official accumulator holds `c` times that, so its bound is `c` times as large. -/
def AccumulatorWithin {α : Type} [Field α] [LinearOrder α] {N M : ℕ} (c : α) (ptx scale : Fin N → α)
    (stored : Fin M → α) : Prop :=
  |∑ split, stored split - c * ∑ split, ptx split| ≤ c * ∑ split, (7 / 100 * scale split + 1 / 100000)

/-- Divided by `c`, the bound is the sum of the errors PTX allows. -/
theorem accumulatorWithin_iff {α : Type} [Field α] [LinearOrder α] [IsStrictOrderedRing α] {N M : ℕ} {c : α}
    (positive : 0 < c) (ptx scale : Fin N → α) (stored : Fin M → α) :
    AccumulatorWithin c ptx scale stored ↔
      |(∑ split, stored split) / c - ∑ split, ptx split| ≤ ∑ split, (7 / 100 * scale split + 1 / 100000) := by
  have same : (∑ split, stored split) / c - ∑ split, ptx split =
      (∑ split, stored split - c * ∑ split, ptx split) / c := by
    rw [sub_div, mul_div_cancel_left₀ _ positive.ne']
  rw [AccumulatorWithin, same, abs_div, abs_of_pos positive, div_le_iff₀ positive]
  constructor <;> intro bound <;> linarith

end AMDGPU.Shared
