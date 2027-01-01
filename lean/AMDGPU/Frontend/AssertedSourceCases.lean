import AMDGPU.Frontend.AssertedSourceSpec
import AMDGPU.Frontend.SourceAssertsCases

/-! The captured source is recovered from an annotated copy, line by line. -/

namespace AMDGPU.Frontend

theorem recoverSource_ok {name : String} {annotated source : List Line} {marked : List Mark}
    (found : recoverSource name annotated = .ok (source, marked)) :
    marks name 1 0 annotated = .ok marked ∧ unannotated annotated marked = source := by
  unfold recoverSource at found
  obtain ⟨_, marking, found⟩ := Result.bind_ok found
  cases found
  exact ⟨marking, rfl⟩

theorem trimLeft_blank (blanks rest : Line) (blank : ∀ char ∈ blanks, char.isWhitespace = true) :
    trimLeft (blanks ++ rest) = trimLeft rest := List.dropWhile_append_of_pos blank

theorem trimLeft_split (line : Line) :
    ∃ blanks, line = blanks ++ trimLeft line ∧ ∀ char ∈ blanks, char.isWhitespace = true :=
  ⟨line.takeWhile Char.isWhitespace, List.takeWhile_append_dropWhile.symm, fun _ member =>
    List.all_eq_true.1 List.all_takeWhile _ member⟩

theorem isComment_iff (line : Line) : isComment line = true ↔ CommentLine line := by
  constructor
  · intro comment
    obtain ⟨blanks, same, blank⟩ := trimLeft_split line
    unfold isComment at comment
    cases shape : trimLeft line with
    | nil => rw [shape] at comment; cases comment
    | cons char rest =>
      rw [shape] at comment same
      obtain rfl : char = '#' := by simpa using comment
      exact ⟨blanks, rest, same, blank⟩
  · rintro ⟨blanks, rest, rfl, blank⟩
    rw [isComment, trimLeft_blank _ _ blank]
    rfl

theorem startsAssert_iff (line : Line) : startsAssert line = true ↔ AssertLine line := by
  unfold startsAssert
  rw [Bool.and_eq_true, isComment_iff, List.isPrefixOf_iff_prefix]
  constructor
  · rintro ⟨⟨blanks, text, rfl, blank⟩, starts⟩
    rw [commentText, trimLeft_blank _ _ blank] at starts
    change assertStart <+: trimLeft text at starts
    obtain ⟨more, same, white⟩ := trimLeft_split text
    obtain ⟨rest, ends⟩ := starts
    exact ⟨blanks, more, rest, by rw [List.append_assoc, show "TENSORLEAN_ASSERT".toList = assertStart from rfl, ends,
      ← same], blank, white⟩
  · rintro ⟨blanks, more, rest, rfl, blank, white⟩
    refine ⟨⟨blanks, _, rfl, blank⟩, rest, ?_⟩
    rw [commentText, trimLeft_blank _ _ blank]
    change _ = trimLeft (more ++ _ ++ rest)
    rw [List.append_assoc, trimLeft_blank _ _ white]
    rfl

theorem marks_expected : MarksExpected := by
  intro name number
  simp only [← isComment_iff, ← startsAssert_iff, Bool.not_eq_true]
  refine ⟨rfl, fun depth inside => ?_, fun line rest => ⟨fun plain => ?_, fun depth inside => ?_⟩⟩
  · obtain ⟨depth, rfl⟩ := Nat.exists_eq_add_of_lt inside
    rw [Nat.zero_add]; rfl
  · simp only [marks, plain]
    cases marks name (number + 1) 0 rest <;> rfl
  · have assertion : (decide (depth = 0) && !startsAssert line) = false := by
      rcases inside with starts | inside
      · simp [starts]
      · simp [show depth ≠ 0 by omega]
    have whole : marks name number depth (line :: rest) = (do
        if decide (depth = 0) && !startsAssert line then
          return .source :: (← marks name (number + 1) 0 rest)
        require (isComment line) s!"{name}:{number}: an assertion continues on comment lines only"
        let text := if depth = 0 then (trimLeft (commentText line)).drop assertStart.length
          else commentText line
        require (depth != 0 || (trimLeft text).head? == some '(')
          s!"{name}:{number}: TENSORLEAN_ASSERT without its arguments"
        let (after, behind) := closing depth text
        require ((trim behind).isEmpty) s!"{name}:{number}: text behind the assertion"
        return (if depth = 0 then .first else .more) :: (← marks name (number + 1) after rest)) := by
      cases depth <;> rfl
    rw [whole, assertion]
    dsimp only
    rw [show "TENSORLEAN_ASSERT".length = assertStart.length from rfl]
    generalize (if depth = 0 then (trimLeft (commentText line)).drop assertStart.length
      else commentText line) = text
    refine ⟨fun code => ?_, fun comment => ⟨fun first other => ?_, fun opened => ⟨fun more => ?_,
      fun closed => ?_⟩⟩⟩
    · rw [code]; rfl
    · have bad : (depth != 0 || (trimLeft text).head? == some '(') = false := by simp [first, other]
      rw [comment, bad]; rfl
    all_goals
      have good : (depth != 0 || (trimLeft text).head? == some '(') = true := by
        rcases opened with inside | opened
        · simp [show depth ≠ 0 by omega]
        · simp [opened]
      rw [comment, good]
    · have bad : (trim (closing depth text).2).isEmpty = false := by
        cases same : trim (closing depth text).2
        · exact absurd same more
        · rfl
      change (require (trim (closing depth text).2).isEmpty _ >>= _) = _
      rw [bad]; rfl
    · change (require (trim (closing depth text).2).isEmpty _ >>= _) = _
      rw [closed]
      change (marks _ _ (closing depth text).1 rest >>= _) = _
      cases marks name (number + 1) (closing depth text).1 rest <;> rfl

theorem recover_complete_expected : RecoverCompleteExpected := by
  intro name annotated
  have whole : recoverSource name annotated =
      (marks name 1 0 annotated).map (fun marked => (unannotated annotated marked, marked)) := by
    unfold recoverSource
    cases marks name 1 0 annotated <;> rfl
  refine ⟨whole, fun message failed source => ?_⟩
  rw [whole] at failed
  unfold readSourceAsserts
  cases made : marks name 1 0 annotated with
  | error => rw [made] at failed; cases failed; rfl
  | ok => rw [made] at failed; cases failed

theorem unannotated_cons (line : Line) (mark : Mark) (lines : List Line) (marked : List Mark) :
    unannotated (line :: lines) (mark :: marked) =
      if mark = .source then line :: unannotated lines marked else unannotated lines marked := by
  cases mark <;> rfl

theorem unannotated_length : ∀ {lines : List Line} {marked : List Mark},
    marked.length = lines.length →
      (unannotated lines marked).length = marked.countP (· = .source) := by
  intro lines
  induction lines with
  | nil => intro marked same; cases marked with
    | nil => rfl
    | cons => cases same
  | cons line lines ih =>
    intro marked same
    cases marked with
    | nil => cases same
    | cons mark marked =>
      have := ih (Nat.succ.inj same)
      rw [unannotated_cons]
      cases mark <;> simp [this]

/-- Source line `i` of the copy comes after the source lines before it. -/
theorem unannotated_line : ∀ {lines : List Line} {marked : List Mark} {i : Nat},
    marked[i]? = some .source → marked.length = lines.length →
      (unannotated lines marked)[(marked.take i).countP (· = .source)]? = lines[i]? := by
  intro lines
  induction lines with
  | nil => intro marked i here same; cases marked <;> cases same; cases here
  | cons line lines ih =>
    intro marked i here same
    cases marked with
    | nil => cases same
    | cons mark marked =>
      rw [unannotated_cons]
      cases i with
      | zero => cases here; rfl
      | succ i =>
        have := ih (i := i) here (Nat.succ.inj same)
        cases mark <;> simpa using this

/-- Every number up to the count of source lines is reached at one of them. -/
theorem source_reached : ∀ {marked : List Mark} {number : Nat},
    number < marked.countP (· = .source) →
      ∃ i, marked[i]? = some .source ∧ (marked.take i).countP (· = .source) = number := by
  intro marked
  induction marked with
  | nil => intro number small; cases small
  | cons mark marked ih =>
    intro number small
    by_cases own : mark = .source
    · subst own
      cases number with
      | zero => exact ⟨0, rfl, rfl⟩
      | succ number =>
        obtain ⟨i, here, count⟩ := ih (number := number) (by simpa using small)
        exact ⟨i + 1, here, by simpa using count⟩
    · obtain ⟨i, here, count⟩ := ih (number := number) (by simpa [own] using small)
      exact ⟨i + 1, here, by simpa [own] using count⟩

/-- The number of a source line counts the line itself and those before it. -/
theorem sourceLine_eq {marked : List Mark} {i : Nat} (here : marked[i]? = some .source) :
    sourceLine marked (i + 1) = some ((marked.take i).countP (· = .source) + 1) := by
  simp [sourceLine, here, List.take_add_one]

theorem recover_expected : RecoverExpected := by
  intro name annotated source marked found
  obtain ⟨marking, rfl⟩ := recoverSource_ok found
  obtain ⟨length, comments⟩ := marks_lines marking
  refine ⟨length, fun i line mark here marked other => (isComment_iff line).1 (comments i line mark here marked other),
    unannotated_length length, fun other asserts read => ?_⟩
  obtain ⟨again, marked', same, _⟩ := readSourceAsserts_ok read
  rw [marking] at marked'
  cases marked'
  exact same.symm

theorem plain_expected : PlainExpected := by
  intro name lines plain
  simp only [← startsAssert_iff, Bool.not_eq_true] at plain
  have marking : ∀ (lines : List Line) number, (∀ line ∈ lines, startsAssert line = false) →
      marks name number 0 lines = .ok (lines.map fun _ => .source) := by
    intro lines
    induction lines with
    | nil => intro number _; rfl
    | cons line lines ih =>
      intro number plain
      unfold marks
      rw [ih _ fun line member => plain line (List.mem_cons_of_mem _ member)]
      simp [plain line List.mem_cons_self]
  have kept : ∀ lines : List Line, unannotated lines (lines.map fun _ => .source) = lines := by
    intro lines
    induction lines with
    | nil => rfl
    | cons line lines ih => rw [List.map_cons, unannotated_cons, ih]; rfl
  have same : ∀ (lines : List Line) number, firstChange number lines lines = none := by
    intro lines
    induction lines with
    | nil => intro _; rfl
    | cons line lines ih => intro number; simp [firstChange, ih]
  have none_ : ∀ (rest source : List Line) number count, assertsFrom name source number count
      (rest.zip (rest.map fun _ => .source)) = .ok [] := by
    intro rest
    induction rest with
    | nil => intro _ _ _; rfl
    | cons line rest ih => intro source number count; exact ih source _ _
  unfold readSourceAsserts
  rw [marking lines 1 plain]
  change (match firstChange 1 (unannotated lines (lines.map fun _ => .source)) lines with
    | some line => _
    | none => assertsFrom name lines 1 0 (lines.zip (lines.map fun _ => .source))) = _
  rw [kept, same, none_]

theorem source_line_expected : SourceLineExpected := by
  intro name annotated source marked found
  obtain ⟨marking, rfl⟩ := recoverSource_ok found
  obtain ⟨length, _⟩ := marks_lines marking
  refine ⟨fun line number mapped => ?_, fun number positive small => ?_⟩
  · have kept := mapped
    unfold sourceLine at mapped
    split at mapped
    · cases mapped
    · rename_i other
      simp only [not_or, ne_eq, not_not] at other
      obtain ⟨i, rfl⟩ : ∃ i, line = i + 1 := ⟨line - 1, by omega⟩
      have here : marked[i]? = some .source := other.2
      have number_ := (sourceLine_eq here).symm.trans kept
      cases number_
      have at_ := unannotated_line here length
      refine ⟨by omega, by simpa using at_, ?_⟩
      obtain ⟨inside, _⟩ := List.getElem?_eq_some_iff.1 here
      rw [List.getElem?_eq_getElem (show i < annotated.length by omega)] at at_
      exact (List.getElem?_eq_some_iff.1 at_).1
  · rw [unannotated_length length] at small
    obtain ⟨i, here, count⟩ := source_reached (marked := marked) (number := number - 1) (by omega)
    exact ⟨i + 1, by rw [sourceLine_eq here, count]; congr 1; omega⟩

theorem example_lines_expected : ExampleLinesExpected := by
  unfold ExampleLinesExpected; decide +kernel

theorem wrong_recovers_expected : WrongRecoversExpected := by
  unfold WrongRecoversExpected; decide +kernel

theorem wrong_copies_expected : WrongCopiesExpected := by
  unfold WrongCopiesExpected; decide +kernel

end AMDGPU.Frontend
