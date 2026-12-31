import AMDGPU.Lowering.Instr.NamedBarrierSpec
import AMDGPU.Lowering.Instr.ArriveRow

/-! Proofs for numbered barriers with a thread count. -/

namespace AMDGPU.Lowering.Rows

theorem Stands.arrive {state : Nat × BarRound} {p : Phase} (stands : Stands state p) (warp : Nat) :
    Stands (BarRound.arrive state warp) (p.arrive 1) := by
  obtain ⟨rounds, warps, count⟩ := state
  obtain ⟨number, pending, expected, tx⟩ := p
  obtain ⟨sameNumber, sameCount, samePending, noTx, ⟨open_, most, small⟩⟩ := stands
  simp only at sameNumber sameCount samePending noTx open_ most small
  subst noTx
  have finished : (({ warps := warps ++ [warp], count } : BarRound).done = true) ↔ pending = 1 := by
    simp only [BarRound.done, List.length_append, List.length_singleton, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      List.isEmpty_eq_false_iff, ne_eq, List.append_eq_nil_iff, List.cons_ne_self, and_false, not_false_eq_true, true_and]
    omega
  simp only [BarRound.arrive, finished, Phase.arrive, Phase.close, and_true, show pending - 1 = 0 ↔ pending = 1 by omega]
  split_ifs with last
  · exact ⟨by simpa using sameNumber, sameCount, by simp, rfl, ⟨by simp only; omega, le_refl _, small⟩⟩
  · exact ⟨sameNumber, sameCount, by simp only [List.length_append, List.length_singleton]; omega, rfl,
      ⟨by simp only; omega, by simp only; omega, small⟩⟩

theorem named_barrier_expected : NamedBarrierExpected := by
  refine ⟨fun count positive whole bound => ?_, fun state p warp stands => stands.arrive warp, fun state p number stands old done => ?_⟩
  · exact ⟨rfl, by simp only [Phase.init]; omega, by simp [Phase.init], rfl, ⟨by simp only [Phase.init]; omega, le_refl _,
      by simp only [Phase.init]; omega⟩⟩
  · refine lt_of_le_of_ne old fun equal => ?_
    rw [Phase.complete, stands.number, ← equal] at done
    simp at done

theorem named_arrivals_expected : NamedArrivalsExpected := by
  intro warps
  induction warps with
  | nil => exact fun _ _ stands => stands
  | cons warp rest step => exact fun state p stands => step _ _ (stands.arrive warp)

end AMDGPU.Lowering.Rows
