import AMDGPU.Reconstruct.LoopedLdsParts
import AMDGPU.Reconstruct.Replay.BwdFusedLds942.Ways.Data

/-! The known values of the run without queries, for each wave. -/

namespace AMDGPU.Timeline.BwdFused942

open Symbolic Symbolic.Replay.Loops942

set_option maxRecDepth 1000000

evaluate_def noQueriesLog_0_0 := (.ok ((facts₀ 0).valuesFrom noQueries.1.regs.graph 0 910 .empty) :
  Except Unit (Log (Option Nat)))
evaluate_def noQueriesLog_0 := (.ok ((facts₀ 0).valuesFrom noQueries.1.regs.graph 910 909 noQueriesLog_0_0) :
  Except Unit (Log (Option Nat)))
theorem noQueriesLog_0_ran0 : (facts₀ 0).valuesFrom noQueries.1.regs.graph 0 910 .empty = noQueriesLog_0_0 := by
  kernel_rfl
theorem noQueriesLog_0_ran1 : (facts₀ 0).valuesFrom noQueries.1.regs.graph 910 909 noQueriesLog_0_0 = noQueriesLog_0 := by
  kernel_rfl
theorem noQueriesLog_0_eq : (facts₀ 0).values noQueries.1.regs.graph = noQueriesLog_0 :=
  Facts.values_of_parts (count := 1819) (by kernel_rfl)
    (Facts.valuesFrom_append noQueriesLog_0_ran0 noQueriesLog_0_ran1 rfl rfl)

evaluate_def noQueriesLog_1_0 := (.ok ((facts₀ 1).valuesFrom noQueries.1.regs.graph 0 910 .empty) :
  Except Unit (Log (Option Nat)))
evaluate_def noQueriesLog_1 := (.ok ((facts₀ 1).valuesFrom noQueries.1.regs.graph 910 909 noQueriesLog_1_0) :
  Except Unit (Log (Option Nat)))
theorem noQueriesLog_1_ran0 : (facts₀ 1).valuesFrom noQueries.1.regs.graph 0 910 .empty = noQueriesLog_1_0 := by
  kernel_rfl
theorem noQueriesLog_1_ran1 : (facts₀ 1).valuesFrom noQueries.1.regs.graph 910 909 noQueriesLog_1_0 = noQueriesLog_1 := by
  kernel_rfl
theorem noQueriesLog_1_eq : (facts₀ 1).values noQueries.1.regs.graph = noQueriesLog_1 :=
  Facts.values_of_parts (count := 1819) (by kernel_rfl)
    (Facts.valuesFrom_append noQueriesLog_1_ran0 noQueriesLog_1_ran1 rfl rfl)

evaluate_def noQueriesLog_2_0 := (.ok ((facts₀ 2).valuesFrom noQueries.1.regs.graph 0 910 .empty) :
  Except Unit (Log (Option Nat)))
evaluate_def noQueriesLog_2 := (.ok ((facts₀ 2).valuesFrom noQueries.1.regs.graph 910 909 noQueriesLog_2_0) :
  Except Unit (Log (Option Nat)))
theorem noQueriesLog_2_ran0 : (facts₀ 2).valuesFrom noQueries.1.regs.graph 0 910 .empty = noQueriesLog_2_0 := by
  kernel_rfl
theorem noQueriesLog_2_ran1 : (facts₀ 2).valuesFrom noQueries.1.regs.graph 910 909 noQueriesLog_2_0 = noQueriesLog_2 := by
  kernel_rfl
theorem noQueriesLog_2_eq : (facts₀ 2).values noQueries.1.regs.graph = noQueriesLog_2 :=
  Facts.values_of_parts (count := 1819) (by kernel_rfl)
    (Facts.valuesFrom_append noQueriesLog_2_ran0 noQueriesLog_2_ran1 rfl rfl)

evaluate_def noQueriesLog_3_0 := (.ok ((facts₀ 3).valuesFrom noQueries.1.regs.graph 0 910 .empty) :
  Except Unit (Log (Option Nat)))
evaluate_def noQueriesLog_3 := (.ok ((facts₀ 3).valuesFrom noQueries.1.regs.graph 910 909 noQueriesLog_3_0) :
  Except Unit (Log (Option Nat)))
theorem noQueriesLog_3_ran0 : (facts₀ 3).valuesFrom noQueries.1.regs.graph 0 910 .empty = noQueriesLog_3_0 := by
  kernel_rfl
theorem noQueriesLog_3_ran1 : (facts₀ 3).valuesFrom noQueries.1.regs.graph 910 909 noQueriesLog_3_0 = noQueriesLog_3 := by
  kernel_rfl
theorem noQueriesLog_3_eq : (facts₀ 3).values noQueries.1.regs.graph = noQueriesLog_3 :=
  Facts.values_of_parts (count := 1819) (by kernel_rfl)
    (Facts.valuesFrom_append noQueriesLog_3_ran0 noQueriesLog_3_ran1 rfl rfl)

def noQueriesLogs : Fin 4 → Log (Option Nat) := pick noQueriesLog_0 noQueriesLog_1 noQueriesLog_2 noQueriesLog_3

theorem noQueriesLogs_eq : (fun wave => (facts₀ wave).values noQueries.1.regs.graph) = noQueriesLogs := by
  funext wave
  match wave with
  | 0 => exact noQueriesLog_0_eq
  | 1 => exact noQueriesLog_1_eq
  | 2 => exact noQueriesLog_2_eq
  | 3 => exact noQueriesLog_3_eq

end AMDGPU.Timeline.BwdFused942
