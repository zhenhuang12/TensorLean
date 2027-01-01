import AMDGPU.Reconstruct.LoopedLdsParts
import AMDGPU.Reconstruct.Replay.BwdFusedLds.Ways.Data

/-! The known values of the run without queries, for each wave. -/

namespace AMDGPU.Timeline.BwdFused950

open Symbolic Symbolic.Replay.Loops950

set_option maxRecDepth 1000000

evaluate_def noQueriesLog_0 := (.ok ((facts₀ 0).valuesFrom noQueries.1.regs.graph 0 996 .empty) :
  Except Unit (Log (Option Nat)))
theorem noQueriesLog_0_ran0 : (facts₀ 0).valuesFrom noQueries.1.regs.graph 0 996 .empty = noQueriesLog_0 := by
  kernel_rfl
theorem noQueriesLog_0_eq : (facts₀ 0).values noQueries.1.regs.graph = noQueriesLog_0 :=
  Facts.values_of_parts (count := 996) (by kernel_rfl) noQueriesLog_0_ran0

evaluate_def noQueriesLog_1 := (.ok ((facts₀ 1).valuesFrom noQueries.1.regs.graph 0 996 .empty) :
  Except Unit (Log (Option Nat)))
theorem noQueriesLog_1_ran0 : (facts₀ 1).valuesFrom noQueries.1.regs.graph 0 996 .empty = noQueriesLog_1 := by
  kernel_rfl
theorem noQueriesLog_1_eq : (facts₀ 1).values noQueries.1.regs.graph = noQueriesLog_1 :=
  Facts.values_of_parts (count := 996) (by kernel_rfl) noQueriesLog_1_ran0

evaluate_def noQueriesLog_2 := (.ok ((facts₀ 2).valuesFrom noQueries.1.regs.graph 0 996 .empty) :
  Except Unit (Log (Option Nat)))
theorem noQueriesLog_2_ran0 : (facts₀ 2).valuesFrom noQueries.1.regs.graph 0 996 .empty = noQueriesLog_2 := by
  kernel_rfl
theorem noQueriesLog_2_eq : (facts₀ 2).values noQueries.1.regs.graph = noQueriesLog_2 :=
  Facts.values_of_parts (count := 996) (by kernel_rfl) noQueriesLog_2_ran0

evaluate_def noQueriesLog_3 := (.ok ((facts₀ 3).valuesFrom noQueries.1.regs.graph 0 996 .empty) :
  Except Unit (Log (Option Nat)))
theorem noQueriesLog_3_ran0 : (facts₀ 3).valuesFrom noQueries.1.regs.graph 0 996 .empty = noQueriesLog_3 := by
  kernel_rfl
theorem noQueriesLog_3_eq : (facts₀ 3).values noQueries.1.regs.graph = noQueriesLog_3 :=
  Facts.values_of_parts (count := 996) (by kernel_rfl) noQueriesLog_3_ran0

def noQueriesLogs : Fin 4 → Log (Option Nat) := pick noQueriesLog_0 noQueriesLog_1 noQueriesLog_2 noQueriesLog_3

theorem noQueriesLogs_eq : (fun wave => (facts₀ wave).values noQueries.1.regs.graph) = noQueriesLogs := by
  funext wave
  match wave with
  | 0 => exact noQueriesLog_0_eq
  | 1 => exact noQueriesLog_1_eq
  | 2 => exact noQueriesLog_2_eq
  | 3 => exact noQueriesLog_3_eq

end AMDGPU.Timeline.BwdFused950
