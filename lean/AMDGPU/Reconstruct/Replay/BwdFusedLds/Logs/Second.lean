import AMDGPU.Reconstruct.LoopedLdsParts
import AMDGPU.Reconstruct.Replay.BwdFusedLds.Data

/-! The known values of the run of a pass of the second loop, for each wave. -/

namespace AMDGPU.Timeline.BwdFused950

open Symbolic Symbolic.Replay.Loops950

set_option maxRecDepth 1000000

evaluate_def again₂Log_0_0 := (.ok ((facts₃ 0).valuesFrom again₂.1.regs.graph 0 745 .empty) :
  Except Unit (Log (Option Nat)))
evaluate_def again₂Log_0_1 := (.ok ((facts₃ 0).valuesFrom again₂.1.regs.graph 745 745 again₂Log_0_0) :
  Except Unit (Log (Option Nat)))
evaluate_def again₂Log_0 := (.ok ((facts₃ 0).valuesFrom again₂.1.regs.graph 1490 744 again₂Log_0_1) :
  Except Unit (Log (Option Nat)))
theorem again₂Log_0_ran0 : (facts₃ 0).valuesFrom again₂.1.regs.graph 0 745 .empty = again₂Log_0_0 := by
  kernel_rfl
theorem again₂Log_0_ran1 : (facts₃ 0).valuesFrom again₂.1.regs.graph 745 745 again₂Log_0_0 = again₂Log_0_1 := by
  kernel_rfl
theorem again₂Log_0_ran2 : (facts₃ 0).valuesFrom again₂.1.regs.graph 1490 744 again₂Log_0_1 = again₂Log_0 := by
  kernel_rfl
theorem again₂Log_0_eq : (facts₃ 0).values again₂.1.regs.graph = again₂Log_0 :=
  Facts.values_of_parts (count := 2234) (by kernel_rfl)
    (Facts.valuesFrom_append (Facts.valuesFrom_append again₂Log_0_ran0 again₂Log_0_ran1 rfl rfl) again₂Log_0_ran2 rfl rfl)

evaluate_def again₂Log_1_0 := (.ok ((facts₃ 1).valuesFrom again₂.1.regs.graph 0 745 .empty) :
  Except Unit (Log (Option Nat)))
evaluate_def again₂Log_1_1 := (.ok ((facts₃ 1).valuesFrom again₂.1.regs.graph 745 745 again₂Log_1_0) :
  Except Unit (Log (Option Nat)))
evaluate_def again₂Log_1 := (.ok ((facts₃ 1).valuesFrom again₂.1.regs.graph 1490 744 again₂Log_1_1) :
  Except Unit (Log (Option Nat)))
theorem again₂Log_1_ran0 : (facts₃ 1).valuesFrom again₂.1.regs.graph 0 745 .empty = again₂Log_1_0 := by
  kernel_rfl
theorem again₂Log_1_ran1 : (facts₃ 1).valuesFrom again₂.1.regs.graph 745 745 again₂Log_1_0 = again₂Log_1_1 := by
  kernel_rfl
theorem again₂Log_1_ran2 : (facts₃ 1).valuesFrom again₂.1.regs.graph 1490 744 again₂Log_1_1 = again₂Log_1 := by
  kernel_rfl
theorem again₂Log_1_eq : (facts₃ 1).values again₂.1.regs.graph = again₂Log_1 :=
  Facts.values_of_parts (count := 2234) (by kernel_rfl)
    (Facts.valuesFrom_append (Facts.valuesFrom_append again₂Log_1_ran0 again₂Log_1_ran1 rfl rfl) again₂Log_1_ran2 rfl rfl)

evaluate_def again₂Log_2_0 := (.ok ((facts₃ 2).valuesFrom again₂.1.regs.graph 0 745 .empty) :
  Except Unit (Log (Option Nat)))
evaluate_def again₂Log_2_1 := (.ok ((facts₃ 2).valuesFrom again₂.1.regs.graph 745 745 again₂Log_2_0) :
  Except Unit (Log (Option Nat)))
evaluate_def again₂Log_2 := (.ok ((facts₃ 2).valuesFrom again₂.1.regs.graph 1490 744 again₂Log_2_1) :
  Except Unit (Log (Option Nat)))
theorem again₂Log_2_ran0 : (facts₃ 2).valuesFrom again₂.1.regs.graph 0 745 .empty = again₂Log_2_0 := by
  kernel_rfl
theorem again₂Log_2_ran1 : (facts₃ 2).valuesFrom again₂.1.regs.graph 745 745 again₂Log_2_0 = again₂Log_2_1 := by
  kernel_rfl
theorem again₂Log_2_ran2 : (facts₃ 2).valuesFrom again₂.1.regs.graph 1490 744 again₂Log_2_1 = again₂Log_2 := by
  kernel_rfl
theorem again₂Log_2_eq : (facts₃ 2).values again₂.1.regs.graph = again₂Log_2 :=
  Facts.values_of_parts (count := 2234) (by kernel_rfl)
    (Facts.valuesFrom_append (Facts.valuesFrom_append again₂Log_2_ran0 again₂Log_2_ran1 rfl rfl) again₂Log_2_ran2 rfl rfl)

evaluate_def again₂Log_3_0 := (.ok ((facts₃ 3).valuesFrom again₂.1.regs.graph 0 745 .empty) :
  Except Unit (Log (Option Nat)))
evaluate_def again₂Log_3_1 := (.ok ((facts₃ 3).valuesFrom again₂.1.regs.graph 745 745 again₂Log_3_0) :
  Except Unit (Log (Option Nat)))
evaluate_def again₂Log_3 := (.ok ((facts₃ 3).valuesFrom again₂.1.regs.graph 1490 744 again₂Log_3_1) :
  Except Unit (Log (Option Nat)))
theorem again₂Log_3_ran0 : (facts₃ 3).valuesFrom again₂.1.regs.graph 0 745 .empty = again₂Log_3_0 := by
  kernel_rfl
theorem again₂Log_3_ran1 : (facts₃ 3).valuesFrom again₂.1.regs.graph 745 745 again₂Log_3_0 = again₂Log_3_1 := by
  kernel_rfl
theorem again₂Log_3_ran2 : (facts₃ 3).valuesFrom again₂.1.regs.graph 1490 744 again₂Log_3_1 = again₂Log_3 := by
  kernel_rfl
theorem again₂Log_3_eq : (facts₃ 3).values again₂.1.regs.graph = again₂Log_3 :=
  Facts.values_of_parts (count := 2234) (by kernel_rfl)
    (Facts.valuesFrom_append (Facts.valuesFrom_append again₂Log_3_ran0 again₂Log_3_ran1 rfl rfl) again₂Log_3_ran2 rfl rfl)

def again₂Logs : Fin 4 → Log (Option Nat) := pick again₂Log_0 again₂Log_1 again₂Log_2 again₂Log_3

theorem again₂Logs_eq : (fun wave => (facts₃ wave).values again₂.1.regs.graph) = again₂Logs := by
  funext wave
  match wave with
  | 0 => exact again₂Log_0_eq
  | 1 => exact again₂Log_1_eq
  | 2 => exact again₂Log_2_eq
  | 3 => exact again₂Log_3_eq

/-- The run that leaves the loop has the same graph. -/
theorem exit₂Logs_eq : (fun wave => (facts₃ wave).values exit₂.1.regs.graph) = again₂Logs := by
  have same : exit₂.1.regs.graph = again₂.1.regs.graph := by kernel_rfl
  rw [same]
  exact again₂Logs_eq

end AMDGPU.Timeline.BwdFused950
