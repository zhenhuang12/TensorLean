import AMDGPU.Symbolic.Contracts.ReadExpSpec
import AMDGPU.Symbolic.Replay.AttnFwd950

namespace AMDGPU.Symbolic.Contracts

theorem read_math_expected : ReadMathExpected := fun _ _ term => Term.eval_readMath term

theorem compiled_forms_expected : CompiledFormsExpected := by
  intro target x y m
  cases target <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Term.log2Term, Term.quotientTerm, Term.readMath, Term.unmask, Term.readNodes, Term.readRoot,
      Term.log2eMultiple, Term.isConst, Term.scaledOperand, Term.timesLn2]

theorem exp_base_rejected : ExpBaseRejected := by
  intro target x
  simp [Term.readMath, Term.unmask, Term.readNodes, Term.readRoot, Term.log2eMultiple]

open Replay.AttnFwd950 in
theorem writes_mem {select : Node → Bool} {id mask value old : Id} {node : Node}
    (written : graph.get id = some ⟨.lanes .select, [mask, value, old]⟩)
    (found : graph.get value = some node) (selected : select node = true) : id ∈ writes select := by
  unfold writes
  rw [List.mem_filter, List.mem_range]
  exact ⟨Graph.lt_size_of_get written, by rw [written]; dsimp only; rw [found]; exact selected⟩

open Replay.AttnFwd950 in
theorem captured_math_expected : CapturedMathExpected := by
  refine ⟨result.1, result.2, ran, finished, ?_⟩
  intro G reads' id mask value old written
  have same : ∀ id, reads' id = reads id := fun id => by
    change (graph.termTo graph.mathCuts 28 id).readMath = _
    rw [cuts_eq]; rfl
  simp only [same]
  refine ⟨fun target args found => ?_, fun target a b found factor => ?_, fun target args found => ?_⟩
  · have member := writes_mem (select := isExp) written found rfl
    rw [exps_eq] at member
    exact List.all_eq_true.mp exps_read id member
  · have member := writes_mem (select := isLog) written found (by
      change graph.const? a = _ ∨ graph.const? b = _ at factor
      simpa only [isLog, Bool.or_eq_true, beq_iff_eq] using factor)
    rw [logs_eq] at member
    exact List.all_eq_true.mp logs_read id member
  · have member := writes_mem (select := isQuotient) written found rfl
    rw [quotients_eq] at member
    exact List.all_eq_true.mp quotients_read id member

end AMDGPU.Symbolic.Contracts
