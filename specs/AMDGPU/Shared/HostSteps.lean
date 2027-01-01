import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic

/-!
The steps of a backward pass that a PTX kernel does and the host does for the official AMD kernels
(`docs/amdgpu/differences/backward-host-steps.md`).
-/

namespace AMDGPU.Shared

/-- The accumulator of dQ as the host allocates it, before the first kernel of AITER: every element is 0. The PTX
kernel with `Clear_dQaccum` writes these zeros itself. -/
def ClearedByHost {ι α : Type} [Zero α] (accumulator : ι → α) : Prop := ∀ i, accumulator i = 0

/-- The gradient of key head `g` from those the AMD kernels write for each query head: the query heads
`g * G, …, g * G + G - 1` are its group. The host adds them. The PTX kernel adds them to `dk_accum` and `dv_accum`. -/
def headSum {α : Type} [AddCommMonoid α] {Hk G : ℕ} (gradient : Fin (Hk * G) → α) (g : Fin Hk) : α :=
  ∑ r : Fin G, gradient (finProdFinEquiv (g, r))

end AMDGPU.Shared
