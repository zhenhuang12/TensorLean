import AMDGPU.Reconstruct.LoopedLdsParts
import AMDGPU.Reconstruct.Replay.BwdFusedLds942.Data

/-! The known values of the run between the loops, for each wave. -/

namespace AMDGPU.Timeline.BwdFused942

open Symbolic Symbolic.Replay.Loops942

set_option maxRecDepth 1000000

evaluate_def betweenLog_0_0 := (.ok ((facts₂ 0).valuesFrom between.1.regs.graph 0 1078 .empty) :
  Except Unit (Log (Option Nat)))
evaluate_def betweenLog_0 := (.ok ((facts₂ 0).valuesFrom between.1.regs.graph 1078 1077 betweenLog_0_0) :
  Except Unit (Log (Option Nat)))
theorem betweenLog_0_ran0 : (facts₂ 0).valuesFrom between.1.regs.graph 0 1078 .empty = betweenLog_0_0 := by
  kernel_rfl
theorem betweenLog_0_ran1 : (facts₂ 0).valuesFrom between.1.regs.graph 1078 1077 betweenLog_0_0 = betweenLog_0 := by
  kernel_rfl
theorem betweenLog_0_eq : (facts₂ 0).values between.1.regs.graph = betweenLog_0 :=
  Facts.values_of_parts (count := 2155) (by kernel_rfl)
    (Facts.valuesFrom_append betweenLog_0_ran0 betweenLog_0_ran1 rfl rfl)

evaluate_def betweenLog_1_0 := (.ok ((facts₂ 1).valuesFrom between.1.regs.graph 0 1078 .empty) :
  Except Unit (Log (Option Nat)))
evaluate_def betweenLog_1 := (.ok ((facts₂ 1).valuesFrom between.1.regs.graph 1078 1077 betweenLog_1_0) :
  Except Unit (Log (Option Nat)))
theorem betweenLog_1_ran0 : (facts₂ 1).valuesFrom between.1.regs.graph 0 1078 .empty = betweenLog_1_0 := by
  kernel_rfl
theorem betweenLog_1_ran1 : (facts₂ 1).valuesFrom between.1.regs.graph 1078 1077 betweenLog_1_0 = betweenLog_1 := by
  kernel_rfl
theorem betweenLog_1_eq : (facts₂ 1).values between.1.regs.graph = betweenLog_1 :=
  Facts.values_of_parts (count := 2155) (by kernel_rfl)
    (Facts.valuesFrom_append betweenLog_1_ran0 betweenLog_1_ran1 rfl rfl)

evaluate_def betweenLog_2_0 := (.ok ((facts₂ 2).valuesFrom between.1.regs.graph 0 1078 .empty) :
  Except Unit (Log (Option Nat)))
evaluate_def betweenLog_2 := (.ok ((facts₂ 2).valuesFrom between.1.regs.graph 1078 1077 betweenLog_2_0) :
  Except Unit (Log (Option Nat)))
theorem betweenLog_2_ran0 : (facts₂ 2).valuesFrom between.1.regs.graph 0 1078 .empty = betweenLog_2_0 := by
  kernel_rfl
theorem betweenLog_2_ran1 : (facts₂ 2).valuesFrom between.1.regs.graph 1078 1077 betweenLog_2_0 = betweenLog_2 := by
  kernel_rfl
theorem betweenLog_2_eq : (facts₂ 2).values between.1.regs.graph = betweenLog_2 :=
  Facts.values_of_parts (count := 2155) (by kernel_rfl)
    (Facts.valuesFrom_append betweenLog_2_ran0 betweenLog_2_ran1 rfl rfl)

evaluate_def betweenLog_3_0 := (.ok ((facts₂ 3).valuesFrom between.1.regs.graph 0 1078 .empty) :
  Except Unit (Log (Option Nat)))
evaluate_def betweenLog_3 := (.ok ((facts₂ 3).valuesFrom between.1.regs.graph 1078 1077 betweenLog_3_0) :
  Except Unit (Log (Option Nat)))
theorem betweenLog_3_ran0 : (facts₂ 3).valuesFrom between.1.regs.graph 0 1078 .empty = betweenLog_3_0 := by
  kernel_rfl
theorem betweenLog_3_ran1 : (facts₂ 3).valuesFrom between.1.regs.graph 1078 1077 betweenLog_3_0 = betweenLog_3 := by
  kernel_rfl
theorem betweenLog_3_eq : (facts₂ 3).values between.1.regs.graph = betweenLog_3 :=
  Facts.values_of_parts (count := 2155) (by kernel_rfl)
    (Facts.valuesFrom_append betweenLog_3_ran0 betweenLog_3_ran1 rfl rfl)

def betweenLogs : Fin 4 → Log (Option Nat) := pick betweenLog_0 betweenLog_1 betweenLog_2 betweenLog_3

theorem betweenLogs_eq : (fun wave => (facts₂ wave).values between.1.regs.graph) = betweenLogs := by
  funext wave
  match wave with
  | 0 => exact betweenLog_0_eq
  | 1 => exact betweenLog_1_eq
  | 2 => exact betweenLog_2_eq
  | 3 => exact betweenLog_3_eq

end AMDGPU.Timeline.BwdFused942
