import AMDGPU.Reconstruct.LoopedLdsParts
import AMDGPU.Reconstruct.Replay.BwdFusedLds942.Ways.Data

/-! The known values of the run after the first loop without queries, for each wave. -/

namespace AMDGPU.Timeline.BwdFused942

open Symbolic Symbolic.Replay.Loops942

set_option maxRecDepth 1000000

evaluate_def keysOnlyLog_0_0 := (.ok ((facts₂ 0).valuesFrom keysOnly.1.regs.graph 0 703 .empty) :
  Except Unit (Log (Option Nat)))
evaluate_def keysOnlyLog_0 := (.ok ((facts₂ 0).valuesFrom keysOnly.1.regs.graph 703 702 keysOnlyLog_0_0) :
  Except Unit (Log (Option Nat)))
theorem keysOnlyLog_0_ran0 : (facts₂ 0).valuesFrom keysOnly.1.regs.graph 0 703 .empty = keysOnlyLog_0_0 := by
  kernel_rfl
theorem keysOnlyLog_0_ran1 : (facts₂ 0).valuesFrom keysOnly.1.regs.graph 703 702 keysOnlyLog_0_0 = keysOnlyLog_0 := by
  kernel_rfl
theorem keysOnlyLog_0_eq : (facts₂ 0).values keysOnly.1.regs.graph = keysOnlyLog_0 :=
  Facts.values_of_parts (count := 1405) (by kernel_rfl)
    (Facts.valuesFrom_append keysOnlyLog_0_ran0 keysOnlyLog_0_ran1 rfl rfl)

evaluate_def keysOnlyLog_1_0 := (.ok ((facts₂ 1).valuesFrom keysOnly.1.regs.graph 0 703 .empty) :
  Except Unit (Log (Option Nat)))
evaluate_def keysOnlyLog_1 := (.ok ((facts₂ 1).valuesFrom keysOnly.1.regs.graph 703 702 keysOnlyLog_1_0) :
  Except Unit (Log (Option Nat)))
theorem keysOnlyLog_1_ran0 : (facts₂ 1).valuesFrom keysOnly.1.regs.graph 0 703 .empty = keysOnlyLog_1_0 := by
  kernel_rfl
theorem keysOnlyLog_1_ran1 : (facts₂ 1).valuesFrom keysOnly.1.regs.graph 703 702 keysOnlyLog_1_0 = keysOnlyLog_1 := by
  kernel_rfl
theorem keysOnlyLog_1_eq : (facts₂ 1).values keysOnly.1.regs.graph = keysOnlyLog_1 :=
  Facts.values_of_parts (count := 1405) (by kernel_rfl)
    (Facts.valuesFrom_append keysOnlyLog_1_ran0 keysOnlyLog_1_ran1 rfl rfl)

evaluate_def keysOnlyLog_2_0 := (.ok ((facts₂ 2).valuesFrom keysOnly.1.regs.graph 0 703 .empty) :
  Except Unit (Log (Option Nat)))
evaluate_def keysOnlyLog_2 := (.ok ((facts₂ 2).valuesFrom keysOnly.1.regs.graph 703 702 keysOnlyLog_2_0) :
  Except Unit (Log (Option Nat)))
theorem keysOnlyLog_2_ran0 : (facts₂ 2).valuesFrom keysOnly.1.regs.graph 0 703 .empty = keysOnlyLog_2_0 := by
  kernel_rfl
theorem keysOnlyLog_2_ran1 : (facts₂ 2).valuesFrom keysOnly.1.regs.graph 703 702 keysOnlyLog_2_0 = keysOnlyLog_2 := by
  kernel_rfl
theorem keysOnlyLog_2_eq : (facts₂ 2).values keysOnly.1.regs.graph = keysOnlyLog_2 :=
  Facts.values_of_parts (count := 1405) (by kernel_rfl)
    (Facts.valuesFrom_append keysOnlyLog_2_ran0 keysOnlyLog_2_ran1 rfl rfl)

evaluate_def keysOnlyLog_3_0 := (.ok ((facts₂ 3).valuesFrom keysOnly.1.regs.graph 0 703 .empty) :
  Except Unit (Log (Option Nat)))
evaluate_def keysOnlyLog_3 := (.ok ((facts₂ 3).valuesFrom keysOnly.1.regs.graph 703 702 keysOnlyLog_3_0) :
  Except Unit (Log (Option Nat)))
theorem keysOnlyLog_3_ran0 : (facts₂ 3).valuesFrom keysOnly.1.regs.graph 0 703 .empty = keysOnlyLog_3_0 := by
  kernel_rfl
theorem keysOnlyLog_3_ran1 : (facts₂ 3).valuesFrom keysOnly.1.regs.graph 703 702 keysOnlyLog_3_0 = keysOnlyLog_3 := by
  kernel_rfl
theorem keysOnlyLog_3_eq : (facts₂ 3).values keysOnly.1.regs.graph = keysOnlyLog_3 :=
  Facts.values_of_parts (count := 1405) (by kernel_rfl)
    (Facts.valuesFrom_append keysOnlyLog_3_ran0 keysOnlyLog_3_ran1 rfl rfl)

def keysOnlyLogs : Fin 4 → Log (Option Nat) := pick keysOnlyLog_0 keysOnlyLog_1 keysOnlyLog_2 keysOnlyLog_3

theorem keysOnlyLogs_eq : (fun wave => (facts₂ wave).values keysOnly.1.regs.graph) = keysOnlyLogs := by
  funext wave
  match wave with
  | 0 => exact keysOnlyLog_0_eq
  | 1 => exact keysOnlyLog_1_eq
  | 2 => exact keysOnlyLog_2_eq
  | 3 => exact keysOnlyLog_3_eq

end AMDGPU.Timeline.BwdFused942
