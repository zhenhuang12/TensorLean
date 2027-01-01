import AMDGPU.Reconstruct.LoopedLdsParts
import AMDGPU.Reconstruct.Replay.BwdFusedLds942.Data

/-! The known values of the run of a pass of the first loop, for each wave. -/

namespace AMDGPU.Timeline.BwdFused942

open Symbolic Symbolic.Replay.Loops942

set_option maxRecDepth 1000000

evaluate_def again₁Log_0_0 := (.ok ((facts₁ 0).valuesFrom again₁.1.regs.graph 0 1016 .empty) :
  Except Unit (Log (Option Nat)))
evaluate_def again₁Log_0_1 := (.ok ((facts₁ 0).valuesFrom again₁.1.regs.graph 1016 1016 again₁Log_0_0) :
  Except Unit (Log (Option Nat)))
evaluate_def again₁Log_0 := (.ok ((facts₁ 0).valuesFrom again₁.1.regs.graph 2032 1015 again₁Log_0_1) :
  Except Unit (Log (Option Nat)))
theorem again₁Log_0_ran0 : (facts₁ 0).valuesFrom again₁.1.regs.graph 0 1016 .empty = again₁Log_0_0 := by
  kernel_rfl
theorem again₁Log_0_ran1 : (facts₁ 0).valuesFrom again₁.1.regs.graph 1016 1016 again₁Log_0_0 = again₁Log_0_1 := by
  kernel_rfl
theorem again₁Log_0_ran2 : (facts₁ 0).valuesFrom again₁.1.regs.graph 2032 1015 again₁Log_0_1 = again₁Log_0 := by
  kernel_rfl
theorem again₁Log_0_eq : (facts₁ 0).values again₁.1.regs.graph = again₁Log_0 :=
  Facts.values_of_parts (count := 3047) (by kernel_rfl)
    (Facts.valuesFrom_append (Facts.valuesFrom_append again₁Log_0_ran0 again₁Log_0_ran1 rfl rfl) again₁Log_0_ran2 rfl rfl)

evaluate_def again₁Log_1_0 := (.ok ((facts₁ 1).valuesFrom again₁.1.regs.graph 0 1016 .empty) :
  Except Unit (Log (Option Nat)))
evaluate_def again₁Log_1_1 := (.ok ((facts₁ 1).valuesFrom again₁.1.regs.graph 1016 1016 again₁Log_1_0) :
  Except Unit (Log (Option Nat)))
evaluate_def again₁Log_1 := (.ok ((facts₁ 1).valuesFrom again₁.1.regs.graph 2032 1015 again₁Log_1_1) :
  Except Unit (Log (Option Nat)))
theorem again₁Log_1_ran0 : (facts₁ 1).valuesFrom again₁.1.regs.graph 0 1016 .empty = again₁Log_1_0 := by
  kernel_rfl
theorem again₁Log_1_ran1 : (facts₁ 1).valuesFrom again₁.1.regs.graph 1016 1016 again₁Log_1_0 = again₁Log_1_1 := by
  kernel_rfl
theorem again₁Log_1_ran2 : (facts₁ 1).valuesFrom again₁.1.regs.graph 2032 1015 again₁Log_1_1 = again₁Log_1 := by
  kernel_rfl
theorem again₁Log_1_eq : (facts₁ 1).values again₁.1.regs.graph = again₁Log_1 :=
  Facts.values_of_parts (count := 3047) (by kernel_rfl)
    (Facts.valuesFrom_append (Facts.valuesFrom_append again₁Log_1_ran0 again₁Log_1_ran1 rfl rfl) again₁Log_1_ran2 rfl rfl)

evaluate_def again₁Log_2_0 := (.ok ((facts₁ 2).valuesFrom again₁.1.regs.graph 0 1016 .empty) :
  Except Unit (Log (Option Nat)))
evaluate_def again₁Log_2_1 := (.ok ((facts₁ 2).valuesFrom again₁.1.regs.graph 1016 1016 again₁Log_2_0) :
  Except Unit (Log (Option Nat)))
evaluate_def again₁Log_2 := (.ok ((facts₁ 2).valuesFrom again₁.1.regs.graph 2032 1015 again₁Log_2_1) :
  Except Unit (Log (Option Nat)))
theorem again₁Log_2_ran0 : (facts₁ 2).valuesFrom again₁.1.regs.graph 0 1016 .empty = again₁Log_2_0 := by
  kernel_rfl
theorem again₁Log_2_ran1 : (facts₁ 2).valuesFrom again₁.1.regs.graph 1016 1016 again₁Log_2_0 = again₁Log_2_1 := by
  kernel_rfl
theorem again₁Log_2_ran2 : (facts₁ 2).valuesFrom again₁.1.regs.graph 2032 1015 again₁Log_2_1 = again₁Log_2 := by
  kernel_rfl
theorem again₁Log_2_eq : (facts₁ 2).values again₁.1.regs.graph = again₁Log_2 :=
  Facts.values_of_parts (count := 3047) (by kernel_rfl)
    (Facts.valuesFrom_append (Facts.valuesFrom_append again₁Log_2_ran0 again₁Log_2_ran1 rfl rfl) again₁Log_2_ran2 rfl rfl)

evaluate_def again₁Log_3_0 := (.ok ((facts₁ 3).valuesFrom again₁.1.regs.graph 0 1016 .empty) :
  Except Unit (Log (Option Nat)))
evaluate_def again₁Log_3_1 := (.ok ((facts₁ 3).valuesFrom again₁.1.regs.graph 1016 1016 again₁Log_3_0) :
  Except Unit (Log (Option Nat)))
evaluate_def again₁Log_3 := (.ok ((facts₁ 3).valuesFrom again₁.1.regs.graph 2032 1015 again₁Log_3_1) :
  Except Unit (Log (Option Nat)))
theorem again₁Log_3_ran0 : (facts₁ 3).valuesFrom again₁.1.regs.graph 0 1016 .empty = again₁Log_3_0 := by
  kernel_rfl
theorem again₁Log_3_ran1 : (facts₁ 3).valuesFrom again₁.1.regs.graph 1016 1016 again₁Log_3_0 = again₁Log_3_1 := by
  kernel_rfl
theorem again₁Log_3_ran2 : (facts₁ 3).valuesFrom again₁.1.regs.graph 2032 1015 again₁Log_3_1 = again₁Log_3 := by
  kernel_rfl
theorem again₁Log_3_eq : (facts₁ 3).values again₁.1.regs.graph = again₁Log_3 :=
  Facts.values_of_parts (count := 3047) (by kernel_rfl)
    (Facts.valuesFrom_append (Facts.valuesFrom_append again₁Log_3_ran0 again₁Log_3_ran1 rfl rfl) again₁Log_3_ran2 rfl rfl)

def again₁Logs : Fin 4 → Log (Option Nat) := pick again₁Log_0 again₁Log_1 again₁Log_2 again₁Log_3

theorem again₁Logs_eq : (fun wave => (facts₁ wave).values again₁.1.regs.graph) = again₁Logs := by
  funext wave
  match wave with
  | 0 => exact again₁Log_0_eq
  | 1 => exact again₁Log_1_eq
  | 2 => exact again₁Log_2_eq
  | 3 => exact again₁Log_3_eq

/-- The run that leaves the loop has the same graph. -/
theorem exit₁Logs_eq : (fun wave => (facts₁ wave).values exit₁.1.regs.graph) = again₁Logs := by
  have same : exit₁.1.regs.graph = again₁.1.regs.graph := by kernel_rfl
  rw [same]
  exact again₁Logs_eq

end AMDGPU.Timeline.BwdFused942
