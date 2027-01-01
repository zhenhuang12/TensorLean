import AMDGPU.Symbolic.Replay.BwdFused950First
import AMDGPU.Symbolic.Replay.BwdFused950Second

/-!
The last pass through a loop of the fused backward kernel of gfx950 does the same as the others, except that it leaves
the loop.
-/

namespace AMDGPU.Symbolic.Replay.Loops950

set_option maxRecDepth 1000000

theorem operations_plain (env : Env) (G : Graph) (events : List Event) :
    operations env G events = operations env G (events.filter (!·.isDecision)) := by
  unfold operations
  rw [List.filterMap_filter]
  congr 1
  funext event
  cases event <;> rfl

theorem exit₁_events : exit₁.2.filter (!·.isDecision) = again₁.2.filter (!·.isDecision) := by kernel_rfl
theorem exit₂_events : exit₂.2.filter (!·.isDecision) = again₂.2.filter (!·.isDecision) := by kernel_rfl

theorem exit₁_operations (env : Env) :
    operations env exit₁.1.regs.graph exit₁.2 = operations env again₁.1.regs.graph again₁.2 := by
  rw [exit₁_registers, operations_plain, exit₁_events, ← operations_plain]
theorem exit₂_operations (env : Env) :
    operations env exit₂.1.regs.graph exit₂.2 = operations env again₂.1.regs.graph again₂.2 := by
  rw [exit₂_registers, operations_plain, exit₂_events, ← operations_plain]

theorem exit₁_after (env : Env) : exit₁.1.after env = again₁.1.after env := by
  unfold SymPoint.after
  rw [exit₁_registers, exit₁_interval]
theorem exit₂_after (env : Env) : exit₂.1.after env = again₂.1.after env := by
  unfold SymPoint.after
  rw [exit₂_registers, exit₂_interval]

end AMDGPU.Symbolic.Replay.Loops950
