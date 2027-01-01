import AMDGPU.Reconstruct.Replay.AttnFwd950.Lds.First

/-! The LDS accesses of the captured `attn_fwd` kernel of gfx950, on the path `later`. -/

namespace AMDGPU.Footprint.AttnFwd950

open Symbolic

set_option maxRecDepth 1000000
set_option exponentiation.threshold 5000

evaluate_def laterValues_0 := (.ok (values later.1.regs.graph (facts 0)) : Except Unit (Log (Option Nat)))
theorem laterValues_0_eq : values later.1.regs.graph (facts 0) = laterValues_0 := by kernel_rfl
evaluate_def laterValues_1 := (.ok (values later.1.regs.graph (facts 1)) : Except Unit (Log (Option Nat)))
theorem laterValues_1_eq : values later.1.regs.graph (facts 1) = laterValues_1 := by kernel_rfl
evaluate_def laterValues_2 := (.ok (values later.1.regs.graph (facts 2)) : Except Unit (Log (Option Nat)))
theorem laterValues_2_eq : values later.1.regs.graph (facts 2) = laterValues_2 := by kernel_rfl
evaluate_def laterValues_3 := (.ok (values later.1.regs.graph (facts 3)) : Except Unit (Log (Option Nat)))
theorem laterValues_3_eq : values later.1.regs.graph (facts 3) = laterValues_3 := by kernel_rfl
evaluate_def laterDepends := (.ok (depends later.1.regs.graph) : Except Unit (Log (Option Nat)))
theorem laterDepends_eq : depends later.1.regs.graph = laterDepends := by kernel_rfl

theorem laterValues_eq : (List.ofFn facts).map (values later.1.regs.graph) =
    [laterValues_0, laterValues_1, laterValues_2, laterValues_3] := by
  simp only [List.ofFn_succ, List.ofFn_zero, List.map_cons, List.map_nil]
  exact congrArg₂ _ laterValues_0_eq (congrArg₂ _ laterValues_1_eq (congrArg₂ _ laterValues_2_eq
    (congrArg₂ _ laterValues_3_eq rfl)))

theorem later_checked : check (List.ofFn facts) later.1.regs.graph later.2 later.1.interval 32768 [6] = true := by
  rw [check_eq laterValues_eq laterDepends_eq]
  kernel_rfl

end AMDGPU.Footprint.AttnFwd950
