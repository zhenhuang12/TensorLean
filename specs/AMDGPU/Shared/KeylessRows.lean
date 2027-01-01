import Mathlib.Order.WithBot

/-!
The log-sum-exp that the official AMD backward kernels read on a row without a visible key
(`docs/amdgpu/differences/keyless-rows.md`).
-/

namespace AMDGPU.Shared

/-- The log-sum-exp the statement uses for a row whose input is `lse`. PTX has replaced `-∞` by 0 in the kernel
before, the AMD kernels read the `-∞` of the forward. -/
def rowLogSumExp {α : Type} [Zero α] (lse : WithBot α) : α := lse.unbotD 0

theorem rowLogSumExp_coe {α : Type} [Zero α] (x : α) : rowLogSumExp (x : WithBot α) = x := rfl

theorem rowLogSumExp_bot {α : Type} [Zero α] : rowLogSumExp (⊥ : WithBot α) = 0 := rfl

end AMDGPU.Shared
