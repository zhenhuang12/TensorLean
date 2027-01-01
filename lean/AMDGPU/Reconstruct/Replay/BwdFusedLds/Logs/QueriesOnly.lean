import AMDGPU.Reconstruct.LoopedLdsParts
import AMDGPU.Reconstruct.Replay.BwdFusedLds.Ways.Data

/-! The known values of the run before the second loop without keys, for each wave. -/

namespace AMDGPU.Timeline.BwdFused950

open Symbolic Symbolic.Replay.Loops950

set_option maxRecDepth 1000000

evaluate_def queriesOnlyLog_0 := (.ok ((facts₀ 0).valuesFrom queriesOnly.1.regs.graph 0 1049 .empty) :
  Except Unit (Log (Option Nat)))
theorem queriesOnlyLog_0_ran0 : (facts₀ 0).valuesFrom queriesOnly.1.regs.graph 0 1049 .empty = queriesOnlyLog_0 := by
  kernel_rfl
theorem queriesOnlyLog_0_eq : (facts₀ 0).values queriesOnly.1.regs.graph = queriesOnlyLog_0 :=
  Facts.values_of_parts (count := 1049) (by kernel_rfl) queriesOnlyLog_0_ran0

evaluate_def queriesOnlyLog_1 := (.ok ((facts₀ 1).valuesFrom queriesOnly.1.regs.graph 0 1049 .empty) :
  Except Unit (Log (Option Nat)))
theorem queriesOnlyLog_1_ran0 : (facts₀ 1).valuesFrom queriesOnly.1.regs.graph 0 1049 .empty = queriesOnlyLog_1 := by
  kernel_rfl
theorem queriesOnlyLog_1_eq : (facts₀ 1).values queriesOnly.1.regs.graph = queriesOnlyLog_1 :=
  Facts.values_of_parts (count := 1049) (by kernel_rfl) queriesOnlyLog_1_ran0

evaluate_def queriesOnlyLog_2 := (.ok ((facts₀ 2).valuesFrom queriesOnly.1.regs.graph 0 1049 .empty) :
  Except Unit (Log (Option Nat)))
theorem queriesOnlyLog_2_ran0 : (facts₀ 2).valuesFrom queriesOnly.1.regs.graph 0 1049 .empty = queriesOnlyLog_2 := by
  kernel_rfl
theorem queriesOnlyLog_2_eq : (facts₀ 2).values queriesOnly.1.regs.graph = queriesOnlyLog_2 :=
  Facts.values_of_parts (count := 1049) (by kernel_rfl) queriesOnlyLog_2_ran0

evaluate_def queriesOnlyLog_3 := (.ok ((facts₀ 3).valuesFrom queriesOnly.1.regs.graph 0 1049 .empty) :
  Except Unit (Log (Option Nat)))
theorem queriesOnlyLog_3_ran0 : (facts₀ 3).valuesFrom queriesOnly.1.regs.graph 0 1049 .empty = queriesOnlyLog_3 := by
  kernel_rfl
theorem queriesOnlyLog_3_eq : (facts₀ 3).values queriesOnly.1.regs.graph = queriesOnlyLog_3 :=
  Facts.values_of_parts (count := 1049) (by kernel_rfl) queriesOnlyLog_3_ran0

def queriesOnlyLogs : Fin 4 → Log (Option Nat) := pick queriesOnlyLog_0 queriesOnlyLog_1 queriesOnlyLog_2 queriesOnlyLog_3

theorem queriesOnlyLogs_eq : (fun wave => (facts₀ wave).values queriesOnly.1.regs.graph) = queriesOnlyLogs := by
  funext wave
  match wave with
  | 0 => exact queriesOnlyLog_0_eq
  | 1 => exact queriesOnlyLog_1_eq
  | 2 => exact queriesOnlyLog_2_eq
  | 3 => exact queriesOnlyLog_3_eq

end AMDGPU.Timeline.BwdFused950
