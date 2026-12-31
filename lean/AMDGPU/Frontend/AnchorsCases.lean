import AMDGPU.Frontend.AnchorsSpec

/-! Registers of source variables are read only from a compilation with the captured code. -/

namespace AMDGPU.Frontend

theorem firstDifference_none : ∀ {found expected : List Nat} {word : Nat},
    firstDifference word found expected = none → found = expected := by
  intro found
  induction found with
  | nil => intro expected word same; cases expected with
    | nil => rfl
    | cons => cases same
  | cons first found ih =>
    intro expected word same
    cases expected with
    | nil => cases same
    | cons other expected =>
      simp only [firstDifference] at same
      split at same
      · rename_i equal; rw [equal, ih same]
      · cases same

/-- Each result of a successful `mapM` comes from an element. -/
theorem mapM_ok {α β : Type} {step : α → Result β} : ∀ {list : List α} {results : List β},
    list.mapM step = .ok results → ∀ result ∈ results, ∃ a ∈ list, step a = .ok result := by
  intro list
  induction list with
  | nil => intro results made; cases made; simp
  | cons first rest ih =>
    intro results made
    rw [List.mapM_cons] at made
    obtain ⟨own, here, made⟩ := Result.bind_ok made
    obtain ⟨later, tail, made⟩ := Result.bind_ok made
    cases made
    intro result member
    rcases List.mem_cons.1 member with rfl | member
    · exact ⟨first, List.mem_cons_self, here⟩
    · obtain ⟨a, inside, found⟩ := ih tail result member
      exact ⟨a, List.mem_cons_of_mem _ inside, found⟩

theorem heldRange_ok {k : Kernel} {name : String} {range result : HeldRange}
    (made : k.heldRange name range = .ok result) :
    result.start < result.stop ∧ result.stop ≤ k.words.length ∧
      ∀ part ∈ result.parts, ∀ place ∈ part.places, k.hasPlace place = true := by
  unfold Kernel.heldRange at made
  obtain ⟨_, inside, made⟩ := Result.bind_ok made
  obtain ⟨_, places, made⟩ := Result.bind_ok made
  simp only [File.computed_eq] at made
  cases made
  have inside := require_ok inside
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at inside
  refine ⟨by dsimp only; omega, by dsimp only; omega, fun part member => ?_⟩
  exact List.all_eq_true.1 (forM_require places part member)

theorem anchors_expected : AnchorsExpected := by
  intro k debug anchors made
  unfold Kernel.anchors at made
  obtain ⟨other, only, made⟩ := Result.bind_ok made
  obtain ⟨_, name, made⟩ := Result.bind_ok made
  obtain ⟨_, id, made⟩ := Result.bind_ok made
  split at made
  · cases made
  rename_i same
  obtain ⟨_, descriptor, made⟩ := Result.bind_ok made
  obtain ⟨found, _, made⟩ := Result.bind_ok made
  obtain ⟨_, count, made⟩ := Result.bind_ok made
  obtain ⟨held, checked, made⟩ := Result.bind_ok made
  cases made
  have descriptor := require_ok descriptor
  simp only [Bool.and_eq_true, beq_iff_eq] at descriptor
  refine ⟨⟨other, only, by simpa using require_ok name, by simpa using require_ok id,
    firstDifference_none same, descriptor.1, descriptor.2⟩, by simpa using require_ok count, ?_⟩
  intro anchor member range inside
  obtain ⟨_, _, step⟩ := mapM_ok checked anchor member
  obtain ⟨ranges, all, step⟩ := Result.bind_ok step
  cases step
  obtain ⟨_, _, own⟩ := mapM_ok all range inside
  exact heldRange_ok own

theorem held_at_expected : HeldAtExpected := by
  intro anchors name pc parts
  simp only [Anchors.heldAt, List.mem_flatMap, List.mem_filter, List.mem_map, beq_iff_eq,
    decide_eq_true_eq]
  constructor
  · rintro ⟨anchor, ⟨member, named⟩, range, ⟨inside, low, high⟩, same⟩
    exact ⟨anchor, member, named, range, inside, low, high, same⟩
  · rintro ⟨anchor, member, named, range, inside, low, high, same⟩
    exact ⟨anchor, ⟨member, named⟩, range, ⟨inside, low, high⟩, same⟩

set_option maxRecDepth 100000

set_option maxHeartbeats 4000000 in
theorem captured_anchors_expected : CapturedAnchorsExpected := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

set_option maxHeartbeats 4000000 in
theorem placed_variables_expected : PlacedVariablesExpected := by
  unfold PlacedVariablesExpected; decide +kernel

theorem other_code_rejected : OtherCodeRejected := by
  unfold OtherCodeRejected; decide +kernel

theorem wrong_variables_expected : WrongVariablesExpected := by
  unfold WrongVariablesExpected; decide +kernel

theorem unplaced_variable_rejected : UnplacedVariableRejected := by
  unfold UnplacedVariableRejected; decide +kernel

end AMDGPU.Frontend
