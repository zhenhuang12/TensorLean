import AMDGPU.Reconstruct.LoopedLdsParts
import AMDGPU.Reconstruct.Replay.BwdFusedLds942.Ways.Data

/-! The known values of the run without keys, for each wave. -/

namespace AMDGPU.Timeline.BwdFused942

open Symbolic Symbolic.Replay.Loops942

set_option maxRecDepth 1000000

evaluate_def noKeysLog_0_0 := (.ok ((facts₀ 0).valuesFrom noKeys.1.regs.graph 0 596 .empty) :
  Except Unit (Log (Option Nat)))
evaluate_def noKeysLog_0 := (.ok ((facts₀ 0).valuesFrom noKeys.1.regs.graph 596 596 noKeysLog_0_0) :
  Except Unit (Log (Option Nat)))
theorem noKeysLog_0_ran0 : (facts₀ 0).valuesFrom noKeys.1.regs.graph 0 596 .empty = noKeysLog_0_0 := by
  kernel_rfl
theorem noKeysLog_0_ran1 : (facts₀ 0).valuesFrom noKeys.1.regs.graph 596 596 noKeysLog_0_0 = noKeysLog_0 := by
  kernel_rfl
theorem noKeysLog_0_eq : (facts₀ 0).values noKeys.1.regs.graph = noKeysLog_0 :=
  Facts.values_of_parts (count := 1192) (by kernel_rfl)
    (Facts.valuesFrom_append noKeysLog_0_ran0 noKeysLog_0_ran1 rfl rfl)

evaluate_def noKeysLog_1_0 := (.ok ((facts₀ 1).valuesFrom noKeys.1.regs.graph 0 596 .empty) :
  Except Unit (Log (Option Nat)))
evaluate_def noKeysLog_1 := (.ok ((facts₀ 1).valuesFrom noKeys.1.regs.graph 596 596 noKeysLog_1_0) :
  Except Unit (Log (Option Nat)))
theorem noKeysLog_1_ran0 : (facts₀ 1).valuesFrom noKeys.1.regs.graph 0 596 .empty = noKeysLog_1_0 := by
  kernel_rfl
theorem noKeysLog_1_ran1 : (facts₀ 1).valuesFrom noKeys.1.regs.graph 596 596 noKeysLog_1_0 = noKeysLog_1 := by
  kernel_rfl
theorem noKeysLog_1_eq : (facts₀ 1).values noKeys.1.regs.graph = noKeysLog_1 :=
  Facts.values_of_parts (count := 1192) (by kernel_rfl)
    (Facts.valuesFrom_append noKeysLog_1_ran0 noKeysLog_1_ran1 rfl rfl)

evaluate_def noKeysLog_2_0 := (.ok ((facts₀ 2).valuesFrom noKeys.1.regs.graph 0 596 .empty) :
  Except Unit (Log (Option Nat)))
evaluate_def noKeysLog_2 := (.ok ((facts₀ 2).valuesFrom noKeys.1.regs.graph 596 596 noKeysLog_2_0) :
  Except Unit (Log (Option Nat)))
theorem noKeysLog_2_ran0 : (facts₀ 2).valuesFrom noKeys.1.regs.graph 0 596 .empty = noKeysLog_2_0 := by
  kernel_rfl
theorem noKeysLog_2_ran1 : (facts₀ 2).valuesFrom noKeys.1.regs.graph 596 596 noKeysLog_2_0 = noKeysLog_2 := by
  kernel_rfl
theorem noKeysLog_2_eq : (facts₀ 2).values noKeys.1.regs.graph = noKeysLog_2 :=
  Facts.values_of_parts (count := 1192) (by kernel_rfl)
    (Facts.valuesFrom_append noKeysLog_2_ran0 noKeysLog_2_ran1 rfl rfl)

evaluate_def noKeysLog_3_0 := (.ok ((facts₀ 3).valuesFrom noKeys.1.regs.graph 0 596 .empty) :
  Except Unit (Log (Option Nat)))
evaluate_def noKeysLog_3 := (.ok ((facts₀ 3).valuesFrom noKeys.1.regs.graph 596 596 noKeysLog_3_0) :
  Except Unit (Log (Option Nat)))
theorem noKeysLog_3_ran0 : (facts₀ 3).valuesFrom noKeys.1.regs.graph 0 596 .empty = noKeysLog_3_0 := by
  kernel_rfl
theorem noKeysLog_3_ran1 : (facts₀ 3).valuesFrom noKeys.1.regs.graph 596 596 noKeysLog_3_0 = noKeysLog_3 := by
  kernel_rfl
theorem noKeysLog_3_eq : (facts₀ 3).values noKeys.1.regs.graph = noKeysLog_3 :=
  Facts.values_of_parts (count := 1192) (by kernel_rfl)
    (Facts.valuesFrom_append noKeysLog_3_ran0 noKeysLog_3_ran1 rfl rfl)

def noKeysLogs : Fin 4 → Log (Option Nat) := pick noKeysLog_0 noKeysLog_1 noKeysLog_2 noKeysLog_3

theorem noKeysLogs_eq : (fun wave => (facts₀ wave).values noKeys.1.regs.graph) = noKeysLogs := by
  funext wave
  match wave with
  | 0 => exact noKeysLog_0_eq
  | 1 => exact noKeysLog_1_eq
  | 2 => exact noKeysLog_2_eq
  | 3 => exact noKeysLog_3_eq

end AMDGPU.Timeline.BwdFused942
