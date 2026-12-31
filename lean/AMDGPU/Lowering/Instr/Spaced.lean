import AMDGPU.Lowering.Instr.SpacedSpec

/-! Proofs for the inserted wait states. -/

namespace AMDGPU.Lowering.Rows

open Instr (requiredStates wellSpaced spacedAfter providedStates maxStates requiredStates_le)

theorem idle_nops (states : Nat) (small : states ≤ maxStates) :
    ∀ instr ∈ idle states, ∃ count ≤ 16, instr = .nop count := by
  intro instr member
  have : maxStates ≤ 32 := by decide
  unfold idle at member
  split_ifs at member
  · cases member
  · exact ⟨states, by omega, List.mem_singleton.mp member⟩
  · rcases List.mem_cons.mp member with rfl | member
    · exact ⟨16, le_rfl, rfl⟩
    · exact ⟨states - 16, by omega, List.mem_singleton.mp member⟩

/-- `s_nop` needs no wait state, whatever comes before it, and requires none after it. -/
theorem nop_free (target : Target) (instr : Instr) (states : Nat) :
    requiredStates target instr (.nop states) = 0 ∧ requiredStates target (.nop states) instr = 0 := by
  have empty : ∀ list : List Nat, Instr.meets list [] = false := fun list => by simp [Instr.meets]
  constructor
  · simp only [requiredStates, Instr.scalarRules, Instr.matrixRules, Instr.isValu, Instr.matrix?, Instr.vreads,
      Instr.vwrites, Instr.loadsLds, empty, Instr.when, Bool.false_and, Bool.and_false, Bool.false_eq_true, ite_false,
      List.foldl_cons, List.foldl_nil, Option.isSome_none]
    split <;> rfl
  · cases instr <;> rfl

theorem spacedAfter_of_le (target : Target) (first : Instr) (list : List Instr) :
    ∀ elapsed, (∀ second ∈ list, requiredStates target first second ≤ elapsed) →
      spacedAfter target first elapsed list = true := by
  induction list with
  | nil => intros; rfl
  | cons second rest step =>
    intro elapsed enough
    have here := enough second List.mem_cons_self
    have later := step (elapsed + second.providedStates) fun third member =>
      (enough third (List.mem_cons_of_mem _ member)).trans (Nat.le_add_right ..)
    simp [spacedAfter, here, later]

theorem spacedAfter_idle (target : Target) (first : Instr) (states elapsed : Nat) (list : List Instr) :
    spacedAfter target first (elapsed + states) list = true →
      spacedAfter target first elapsed (idle states ++ list) = true := by
  intro spaced
  have free := fun count => (nop_free target first count).1
  unfold idle
  split_ifs with zero small
  · simpa [zero] using spaced
  · simp [spacedAfter, free, providedStates, spaced]
  · have total : elapsed + 16 + (states - 16) = elapsed + states := by omega
    simp [spacedAfter, free, providedStates, total, spaced]

theorem wellSpaced_idle (target : Target) (states : Nat) (list : List Instr) :
    wellSpaced target list = true → wellSpaced target (idle states ++ list) = true := by
  intro spaced
  have free : ∀ count rest, spacedAfter target (.nop count) 0 rest = true := fun count rest =>
    spacedAfter_of_le _ _ _ _ fun second _ => (nop_free target second count).2.le
  unfold idle
  split_ifs <;> simp [wellSpaced, free, spaced]

theorem statesAfter_ge (target : Target) (first : Instr) (rest : List Instr) :
    ∀ second ∈ rest, requiredStates target first second ≤ statesAfter target first rest := by
  induction rest with
  | nil => simp
  | cons head rest step =>
    intro second member
    rcases List.mem_cons.mp member with rfl | member
    · exact Nat.le_max_left ..
    · exact (step second member).trans (Nat.le_max_right ..)

theorem statesAfter_le (target : Target) (first : Instr) (rest : List Instr) :
    statesAfter target first rest ≤ maxStates := by
  induction rest with
  | nil => exact Nat.zero_le _
  | cons head rest step => exact Nat.max_le.mpr ⟨requiredStates_le .., step⟩

theorem mem_padded (target : Target) (code : List Instr) :
    ∀ instr ∈ padded target code, instr ∈ code ∨ ∃ states ≤ 16, instr = .nop states := by
  induction code with
  | nil => simp [padded]
  | cons first rest step =>
    intro instr member
    rcases List.mem_cons.mp member with rfl | member
    · exact .inl List.mem_cons_self
    rcases List.mem_append.mp member with member | member
    · exact .inr (idle_nops _ (statesAfter_le ..) instr member)
    · exact (step instr member).imp_left (List.mem_cons_of_mem _)

theorem padded_spaced (target : Target) (code : List Instr) :
    wellSpaced target (padded target code) = true := by
  induction code with
  | nil => rfl
  | cons first rest step =>
    simp only [padded, wellSpaced, Bool.and_eq_true]
    refine ⟨spacedAfter_idle _ _ _ _ _ (spacedAfter_of_le _ _ _ _ fun second member => ?_),
      wellSpaced_idle _ _ _ step⟩
    rw [Nat.zero_add]
    rcases mem_padded target rest second member with member | ⟨states, _, rfl⟩
    · exact statesAfter_ge target first rest second member
    · exact (nop_free target first states).1.trans_le (Nat.zero_le _)

theorem run_idle (states : Nat) (r : Regs) : Run (idle states) r r := by
  have nop : ∀ count, Run [.nop count] r r := fun count => run_single (writes := []) fun _ => rfl
  unfold idle
  split_ifs
  · exact .nil r
  · exact nop _
  · exact (nop 16).append (nop _)

theorem padded_expected : PaddedExpected := by
  intro target code r r' run
  refine ⟨?_, padded_spaced target code, mem_padded target code⟩
  induction run with
  | nil r => exact .nil r
  | cons effect _ step => exact .cons effect ((run_idle ..).append step)

theorem joined_expected : JoinedExpected := by
  intro target before after spacedBefore spacedAfter'
  rw [List.append_assoc]
  induction before with
  | nil => exact wellSpaced_idle _ _ _ spacedAfter'
  | cons first rest step =>
    simp only [wellSpaced, Bool.and_eq_true] at spacedBefore
    simp only [List.cons_append, wellSpaced, Bool.and_eq_true]
    refine ⟨?_, step spacedBefore.2⟩
    have far : ∀ elapsed, spacedAfter target first elapsed rest = true →
        spacedAfter target first elapsed (rest ++ (idle maxStates ++ after)) = true := by
      generalize rest = list
      induction list with
      | nil =>
        intro elapsed _
        exact spacedAfter_idle _ _ _ _ _ (spacedAfter_of_le _ _ _ _ fun second _ =>
          (requiredStates_le target first second).trans (Nat.le_add_left ..))
      | cons second list ih =>
        intro elapsed spaced
        simp only [spacedAfter, List.cons_append, Bool.or_eq_true, Bool.and_eq_true] at spaced ⊢
        exact spaced.imp_right fun both => ⟨both.1, ih _ both.2⟩
    exact far 0 spacedBefore.1

end AMDGPU.Lowering.Rows
