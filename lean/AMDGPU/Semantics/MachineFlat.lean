import AMDGPU.Semantics.MachineFlatSpec
import AMDGPU.Semantics.MachineBehaviour

/-! Proofs for flat memory operations. -/

namespace AMDGPU.Machine

theorem flat_window_expected : FlatWindowExpected := by
  intro r target addr offset
  simp only [Regs.locate, flatAddress]
  split_ifs with shared global
  · refine ⟨⟨nofun, fun ⟨other, _⟩ => absurd shared other⟩, ?_⟩
    rintro location ⟨⟩
    exact ⟨rfl, .inl ⟨shared, rfl, fun lane => by simp [Location.address]⟩⟩
  · refine ⟨⟨nofun, fun ⟨_, other⟩ => absurd global other⟩, ?_⟩
    rintro location ⟨⟩
    exact ⟨rfl, .inr ⟨global, rfl, fun lane => by simp [Location.address]⟩⟩
  · exact ⟨⟨fun _ => ⟨shared, global⟩, fun _ => rfl⟩, nofun⟩

theorem flat_effect_expected : FlatEffectExpected := by
  intro r target count data addr offset next location found
  have queue := ((flat_window_expected r target addr offset).2 location found).1
  constructor <;>
    simp only [Instr.effect, found, Location.issue, queue, Effect.memory.injEq, true_and,
      exists_eq_left'] <;> rfl

theorem flat_wait_expected : FlatWaitExpected := by
  refine ⟨fun w => ?_, fun w flat vm lgkm other => ?_, fun program w w' issue ended => ?_⟩
  · simp [Wave.waited, Wave.outstanding, and_assoc]
  · simp only [Wave.waited]
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    exact ⟨fun _ first second => absurd ⟨first, second⟩ other,
      fun _ first second => absurd ⟨first, second⟩ other⟩
  · have running := issue.running
    cases issue with
    | exit _ _ _ idle => exact (List.append_eq_nil_iff.mp idle).2
    | @memory _ _ queue => cases queue <;> simp_all [Wave.enqueue]
    | _ => simp_all

theorem flat_order_expected : FlatOrderExpected := by
  intro Group _ waves program m g i before op after split
  refine ⟨_, .completeFlat g i split (m.allows_coherent g op), ?_⟩
  rw [complete_self]
  exact ⟨rfl, rfl, rfl⟩

end AMDGPU.Machine
