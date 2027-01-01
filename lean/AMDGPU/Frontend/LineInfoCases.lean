import AMDGPU.Frontend.LineInfoSpec
import AMDGPU.Frontend.Stages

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

theorem mem_chain {info : LineInfo} {address : Nat} {place : Location}
    (member : place ∈ info.chain address) :
    info.location address = some place ∨ place ∈ info.sites address := by
  unfold LineInfo.chain at member
  split at member
  · rename_i own here
    rcases List.mem_cons.1 member with rfl | member
    · exact .inl here
    · exact .inr member
  · cases member

theorem mem_wordsFrom {k : Kernel} {info : LineInfo} {test : Location → Bool} {pc : Nat} :
    pc ∈ k.wordsFrom info test ↔ pc < k.words.length ∧
      ∃ place ∈ info.chain (k.addressOf pc), test place = true := by
  simp only [Kernel.wordsFrom, List.mem_filter, List.mem_range, Bool.and_eq_true, List.any_eq_true,
    decide_eq_true_eq]
  refine and_congr_right fun _ => ⟨And.right, fun found => ⟨?_, found⟩⟩
  obtain ⟨place, member, passes⟩ := found
  rcases mem_chain member with here | site
  · obtain ⟨range, known, low, high, rfl⟩ := (location_expected _ _).1 _ here
    exact ⟨(range.start, range.stop), List.mem_append_left _
      (List.mem_map_of_mem (List.mem_filter.2 ⟨known, passes⟩)), low, high⟩
  · obtain ⟨call, known, rfl, range, inside, low, high⟩ := (sites_expected _ _ _).1 site
    exact ⟨range, List.mem_append_right _
      (List.mem_flatMap.2 ⟨call, List.mem_filter.2 ⟨known, passes⟩, inside⟩), low, high⟩

theorem words_at_line_expected : WordsAtLineExpected := by
  intro k info place pc
  rw [Kernel.wordsAtLine, mem_wordsFrom]
  refine and_congr_right fun _ => ⟨?_, fun member => ⟨place, member, by simp⟩⟩
  rintro ⟨⟨file, line⟩, member, same⟩
  simp only [Bool.and_eq_true, beq_iff_eq] at same
  obtain ⟨rfl, rfl⟩ := same
  exact member

set_option maxRecDepth 100000
set_option Elab.async false
set_option maxHeartbeats 8000000

theorem captured_lines_expected : CapturedLinesExpected := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem captured_calls_expected : CapturedCallsExpected := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem wrong_lines_expected : WrongLinesExpected := by
  decide_each [WrongLinesExpected, capturedDebug]

end AMDGPU.Frontend
