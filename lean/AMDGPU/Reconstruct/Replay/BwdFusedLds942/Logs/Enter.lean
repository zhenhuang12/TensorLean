import AMDGPU.Reconstruct.LoopedLdsParts
import AMDGPU.Reconstruct.Replay.BwdFusedLds942.Data

/-! The known values of the run before the first loop, for each wave. -/

namespace AMDGPU.Timeline.BwdFused942

open Symbolic Symbolic.Replay.Loops942

set_option maxRecDepth 1000000

evaluate_def enterLog_0_0 := (.ok ((facts₀ 0).valuesFrom enter.1.regs.graph 0 619 .empty) :
  Except Unit (Log (Option Nat)))
evaluate_def enterLog_0 := (.ok ((facts₀ 0).valuesFrom enter.1.regs.graph 619 619 enterLog_0_0) :
  Except Unit (Log (Option Nat)))
theorem enterLog_0_ran0 : (facts₀ 0).valuesFrom enter.1.regs.graph 0 619 .empty = enterLog_0_0 := by
  kernel_rfl
theorem enterLog_0_ran1 : (facts₀ 0).valuesFrom enter.1.regs.graph 619 619 enterLog_0_0 = enterLog_0 := by
  kernel_rfl
theorem enterLog_0_eq : (facts₀ 0).values enter.1.regs.graph = enterLog_0 :=
  Facts.values_of_parts (count := 1238) (by kernel_rfl)
    (Facts.valuesFrom_append enterLog_0_ran0 enterLog_0_ran1 rfl rfl)

evaluate_def enterLog_1_0 := (.ok ((facts₀ 1).valuesFrom enter.1.regs.graph 0 619 .empty) :
  Except Unit (Log (Option Nat)))
evaluate_def enterLog_1 := (.ok ((facts₀ 1).valuesFrom enter.1.regs.graph 619 619 enterLog_1_0) :
  Except Unit (Log (Option Nat)))
theorem enterLog_1_ran0 : (facts₀ 1).valuesFrom enter.1.regs.graph 0 619 .empty = enterLog_1_0 := by
  kernel_rfl
theorem enterLog_1_ran1 : (facts₀ 1).valuesFrom enter.1.regs.graph 619 619 enterLog_1_0 = enterLog_1 := by
  kernel_rfl
theorem enterLog_1_eq : (facts₀ 1).values enter.1.regs.graph = enterLog_1 :=
  Facts.values_of_parts (count := 1238) (by kernel_rfl)
    (Facts.valuesFrom_append enterLog_1_ran0 enterLog_1_ran1 rfl rfl)

evaluate_def enterLog_2_0 := (.ok ((facts₀ 2).valuesFrom enter.1.regs.graph 0 619 .empty) :
  Except Unit (Log (Option Nat)))
evaluate_def enterLog_2 := (.ok ((facts₀ 2).valuesFrom enter.1.regs.graph 619 619 enterLog_2_0) :
  Except Unit (Log (Option Nat)))
theorem enterLog_2_ran0 : (facts₀ 2).valuesFrom enter.1.regs.graph 0 619 .empty = enterLog_2_0 := by
  kernel_rfl
theorem enterLog_2_ran1 : (facts₀ 2).valuesFrom enter.1.regs.graph 619 619 enterLog_2_0 = enterLog_2 := by
  kernel_rfl
theorem enterLog_2_eq : (facts₀ 2).values enter.1.regs.graph = enterLog_2 :=
  Facts.values_of_parts (count := 1238) (by kernel_rfl)
    (Facts.valuesFrom_append enterLog_2_ran0 enterLog_2_ran1 rfl rfl)

evaluate_def enterLog_3_0 := (.ok ((facts₀ 3).valuesFrom enter.1.regs.graph 0 619 .empty) :
  Except Unit (Log (Option Nat)))
evaluate_def enterLog_3 := (.ok ((facts₀ 3).valuesFrom enter.1.regs.graph 619 619 enterLog_3_0) :
  Except Unit (Log (Option Nat)))
theorem enterLog_3_ran0 : (facts₀ 3).valuesFrom enter.1.regs.graph 0 619 .empty = enterLog_3_0 := by
  kernel_rfl
theorem enterLog_3_ran1 : (facts₀ 3).valuesFrom enter.1.regs.graph 619 619 enterLog_3_0 = enterLog_3 := by
  kernel_rfl
theorem enterLog_3_eq : (facts₀ 3).values enter.1.regs.graph = enterLog_3 :=
  Facts.values_of_parts (count := 1238) (by kernel_rfl)
    (Facts.valuesFrom_append enterLog_3_ran0 enterLog_3_ran1 rfl rfl)

def enterLogs : Fin 4 → Log (Option Nat) := pick enterLog_0 enterLog_1 enterLog_2 enterLog_3

theorem enterLogs_eq : (fun wave => (facts₀ wave).values enter.1.regs.graph) = enterLogs := by
  funext wave
  match wave with
  | 0 => exact enterLog_0_eq
  | 1 => exact enterLog_1_eq
  | 2 => exact enterLog_2_eq
  | 3 => exact enterLog_3_eq

end AMDGPU.Timeline.BwdFused942
