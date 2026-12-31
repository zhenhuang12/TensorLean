import AMDGPU.Frontend.LineInfoSpec

/-! Source locations are those of the line table and the inlined calls. -/

namespace AMDGPU.Frontend

/-- Prepending a row moves the pairs of consecutive rows by one. -/
theorem pairs_cons {first second : File.LineRow} {rest : List File.LineRow} {start stop : Nat}
    {place : Location} :
    (∃ (i : Nat) (next : Option Location), (first :: second :: rest)[i]? = some (start, some place) ∧
        (first :: second :: rest)[i + 1]? = some (stop, next)) ↔
      (first = (start, some place) ∧ second.1 = stop) ∨
      ∃ (i : Nat) (next : Option Location), (second :: rest)[i]? = some (start, some place) ∧
        (second :: rest)[i + 1]? = some (stop, next) := by
  constructor
  · rintro ⟨i, next, here, after⟩
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at here
      simp only [Nat.zero_add, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at after
      exact .inl ⟨here, by rw [after]⟩
    | succ i => exact .inr ⟨i, next, by simpa using here, by simpa using after⟩
  · rintro (⟨rfl, rfl⟩ | ⟨i, next, here, after⟩)
    · exact ⟨0, second.2, rfl, rfl⟩
    · exact ⟨i + 1, next, by simpa using here, by simpa using after⟩

theorem ranges_expected : RangesExpected := by
  intro rows
  induction rows with
  | nil => intro ranges found range; cases found; simp
  | cons first rest ih =>
    intro ranges found range
    obtain ⟨start, _ | place⟩ := first
    · have later : File.rangesOf rest = .ok ranges := by simpa [File.rangesOf] using found
      rw [ih _ later]
      cases rest with
      | nil => simp
      | cons second rest => rw [pairs_cons]; simp
    · cases rest with
      | nil => cases found
      | cons second rest =>
        obtain ⟨stop, next⟩ := second
        unfold File.rangesOf at found
        obtain ⟨_, ordered, found⟩ := Result.bind_ok found
        obtain ⟨later, tail, found⟩ := Result.bind_ok found
        have ordered : start ≤ stop := of_decide_eq_true (require_ok ordered)
        rw [pairs_cons, and_or_left]
        have known := ih _ tail range
        by_cases same : start = stop
        · rw [ite_eq_left same] at found
          cases found
          rw [known]
          refine ⟨.inr, fun h => h.resolve_left ?_⟩
          rintro ⟨less, own, last⟩
          cases own
          dsimp only at last
          omega
        · rw [ite_eq_right same] at found
          cases found
          rw [List.mem_cons, known]
          refine or_congr_left ⟨?_, ?_⟩
          · rintro rfl
            exact ⟨by dsimp only; omega, rfl, rfl⟩
          · rintro ⟨_, own, last⟩
            obtain ⟨_, _, _⟩ := range
            cases own
            cases last
            rfl

theorem location_expected : LocationExpected := by
  intro info address
  refine ⟨fun place found => ?_, fun range member low high => ?_⟩
  · obtain ⟨range, first, rfl⟩ := Option.map_eq_some_iff.1 found
    have inside : range.start ≤ address ∧ address < range.stop := by
      simpa using List.find?_some first
    exact ⟨range, List.mem_of_find?_eq_some first, inside.1, inside.2, rfl⟩
  · rw [LineInfo.location, Option.isSome_map, List.find?_isSome]
    exact ⟨range, member, decide_eq_true ⟨low, high⟩⟩

theorem sites_expected : SitesExpected := by
  intro info address place
  simp only [LineInfo.sites, List.mem_reverse, List.mem_map, List.mem_filter, List.any_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨call, ⟨member, inside⟩, same⟩; exact ⟨call, member, same, inside⟩
  · rintro ⟨call, member, same, inside⟩; exact ⟨call, ⟨member, inside⟩, same⟩

theorem words_at_line_expected : WordsAtLineExpected := by
  intro k info place pc
  simp [Kernel.wordsAtLine]

set_option maxRecDepth 100000

set_option maxHeartbeats 4000000 in
theorem captured_lines_expected : CapturedLinesExpected := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem captured_calls_expected : CapturedCallsExpected := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

set_option maxHeartbeats 4000000 in
theorem wrong_lines_expected : WrongLinesExpected := by
  unfold WrongLinesExpected; decide +kernel

end AMDGPU.Frontend
