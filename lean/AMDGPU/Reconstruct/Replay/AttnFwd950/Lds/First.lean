import AMDGPU.Reconstruct.FootprintParts
import AMDGPU.Reconstruct.Replay.AttnFwd950.Paths

/-! The LDS accesses of the captured `attn_fwd` kernel of gfx950, on the path `first`. -/

namespace AMDGPU.Footprint.AttnFwd950

open Symbolic

set_option maxRecDepth 1000000
set_option exponentiation.threshold 5000

/-- Wave `i` has the work items from `64 * i` on. -/
def facts (i : Fin 4) : Known := [(.vgpr 0, Lanes.pack 64 fun lane => 64 * i.val + lane)]

evaluate_def firstValues_0 := (.ok (values first.1.regs.graph (facts 0)) : Except Unit (Log (Option Nat)))
theorem firstValues_0_eq : values first.1.regs.graph (facts 0) = firstValues_0 := by kernel_rfl
evaluate_def firstValues_1 := (.ok (values first.1.regs.graph (facts 1)) : Except Unit (Log (Option Nat)))
theorem firstValues_1_eq : values first.1.regs.graph (facts 1) = firstValues_1 := by kernel_rfl
evaluate_def firstValues_2 := (.ok (values first.1.regs.graph (facts 2)) : Except Unit (Log (Option Nat)))
theorem firstValues_2_eq : values first.1.regs.graph (facts 2) = firstValues_2 := by kernel_rfl
evaluate_def firstValues_3 := (.ok (values first.1.regs.graph (facts 3)) : Except Unit (Log (Option Nat)))
theorem firstValues_3_eq : values first.1.regs.graph (facts 3) = firstValues_3 := by kernel_rfl
evaluate_def firstDepends := (.ok (depends first.1.regs.graph) : Except Unit (Log (Option Nat)))
theorem firstDepends_eq : depends first.1.regs.graph = firstDepends := by kernel_rfl

theorem firstValues_eq : (List.ofFn facts).map (values first.1.regs.graph) =
    [firstValues_0, firstValues_1, firstValues_2, firstValues_3] := by
  simp only [List.ofFn_succ, List.ofFn_zero, List.map_cons, List.map_nil]
  exact congrArg₂ _ firstValues_0_eq (congrArg₂ _ firstValues_1_eq (congrArg₂ _ firstValues_2_eq
    (congrArg₂ _ firstValues_3_eq rfl)))

theorem first_checked : check (List.ofFn facts) first.1.regs.graph first.2 first.1.interval 32768 [6] = true := by
  rw [check_eq firstValues_eq firstDepends_eq]
  kernel_rfl

/-- LDS of 32 KiB is needed, and the double stores are not overlooked. -/
theorem lds_rejected : check (List.ofFn facts) first.1.regs.graph first.2 first.1.interval 30000 [6] = false ∧
    check (List.ofFn facts) first.1.regs.graph first.2 first.1.interval 32768 [] = false := by
  rw [check_eq firstValues_eq firstDepends_eq, check_eq firstValues_eq firstDepends_eq]
  constructor <;> kernel_rfl

end AMDGPU.Footprint.AttnFwd950
