import AMDGPU.Frontend.AssertedSource
import AMDGPU.Frontend.SourceAssertsSpec

/-!
Expected relation of an annotated copy to the captured source, the counterpart of
`Frontend/AssertedPtx.lean`. No proofs are imported.
-/

namespace AMDGPU.Frontend

/-- A comment line: the first character that is no white space is `#`. -/
def CommentLine (line : Line) : Prop :=
  ∃ blanks rest : List Char, line = blanks ++ '#' :: rest ∧ ∀ char ∈ blanks, char.isWhitespace = true

/-- The first line of an assertion: a comment line whose text starts with `TENSORLEAN_ASSERT`. -/
def AssertLine (line : Line) : Prop :=
  ∃ blanks more rest : List Char, line = blanks ++ '#' :: (more ++ "TENSORLEAN_ASSERT".toList ++ rest) ∧
    (∀ char ∈ blanks, char.isWhitespace = true) ∧ ∀ char ∈ more, char.isWhitespace = true

/-- Only comment lines are taken out of the copy, and `readSourceAsserts` compares the captured source
with exactly what is left. -/
def RecoverExpected : Prop :=
  ∀ (name : String) (annotated source : List Line) (marked : List Mark),
    recoverSource name annotated = .ok (source, marked) →
    marked.length = annotated.length ∧
    (∀ (i : Nat) (line : Line) (mark : Mark), annotated[i]? = some line → marked[i]? = some mark →
      mark ≠ .source → CommentLine line) ∧
    source.length = marked.countP (· = .source) ∧
    ∀ other asserts, readSourceAsserts name other annotated = .ok asserts → other = source

/-- What a line of the copy is, and what is wrong with it, from the first line on. `depth` parentheses of an
assertion are open. Every copy is covered, so one that has none of these faults is recovered, and a fault is
reported with the number of its line. -/
def MarksExpected : Prop :=
  ∀ (name : String) (number : Nat),
    marks name number 0 [] = .ok [] ∧
    (∀ depth, 0 < depth → marks name number depth [] =
      .error s!"{name}:{number}: assertion without its closing parenthesis") ∧
    ∀ (line : Line) (rest : List Line),
      (¬AssertLine line →
        marks name number 0 (line :: rest) = (marks name (number + 1) 0 rest).map (.source :: ·)) ∧
      ∀ depth, AssertLine line ∨ 0 < depth →
        let result := marks name number depth (line :: rest)
        let text := if depth = 0 then (trimLeft (commentText line)).drop "TENSORLEAN_ASSERT".length
          else commentText line
        let (after, behind) := closing depth text
        let mark : Mark := if depth = 0 then .first else .more
        (¬CommentLine line →
          result = .error s!"{name}:{number}: an assertion continues on comment lines only") ∧
        (CommentLine line →
          (depth = 0 → (trimLeft text).head? ≠ some '(' →
            result = .error s!"{name}:{number}: TENSORLEAN_ASSERT without its arguments") ∧
          ((0 < depth ∨ (trimLeft text).head? = some '(') →
            (trim behind ≠ [] → result = .error s!"{name}:{number}: text behind the assertion") ∧
            (trim behind = [] → result = (marks name (number + 1) after rest).map (mark :: ·))))

/-- The source is recovered from every copy whose lines have no such fault, with or without assertions, and
otherwise the fault is what is said. `readSourceAsserts` says the same of the copy. -/
def RecoverCompleteExpected : Prop :=
  ∀ (name : String) (annotated : List Line),
    recoverSource name annotated =
      (marks name 1 0 annotated).map (fun marked => (unannotated annotated marked, marked)) ∧
    ∀ message, recoverSource name annotated = .error message →
      ∀ source, readSourceAsserts name source annotated = .error message

/-- A copy without assertions is its own source. -/
def PlainExpected : Prop :=
  ∀ (name : String) (lines : List Line), (∀ line ∈ lines, ¬AssertLine line) →
    readSourceAsserts name lines lines = .ok []

/-- Lines map back to equal lines, and every line of the captured source is the image of one. -/
def SourceLineExpected : Prop :=
  ∀ (name : String) (annotated source : List Line) (marked : List Mark),
    recoverSource name annotated = .ok (source, marked) →
    (∀ line number, sourceLine marked line = some number →
      0 < number ∧ source[number - 1]? = annotated[line - 1]? ∧ number ≤ source.length) ∧
    ∀ number, 0 < number → number ≤ source.length → ∃ line, sourceLine marked line = some number

/-- The example's lines, the assertions on lines 3, 6 and 7 left out. -/
def ExampleLinesExpected : Prop :=
  (recoverSource "bwd.py" annotatedExample).map (·.1) = .ok sourceExample ∧
  (recoverSource "bwd.py" annotatedExample).map (fun (_, marked) =>
      (List.range 14).map (sourceLine marked)) =
    .ok [none, some 1, some 2, none, some 3, some 4, none, none, some 5, some 6, some 7, some 8,
      some 9, none]

/-- What is said of the example with line `number` replaced. -/
def recoverMessage (number : Nat) (line : String) : Option String :=
  errorOf (recoverSource "bwd.py" (annotatedExample.set (number - 1) line.toList))

/-- An assertion that goes on in code, even in code with a comment behind it, has no arguments, has text behind it or is not closed is rejected at
its line, and a copy without assertions is recovered. -/
def WrongRecoversExpected : Prop :=
  recoverMessage 3 "    # TENSORLEAN_ASSERT(hid < (2" =
    some "bwd.py:5: an assertion continues on comment lines only" ∧
  errorOf (recoverSource "bwd.py" ["# TENSORLEAN_ASSERT(x,".toList, "y = 2  # z)".toList, "w = 1".toList]) =
    some "bwd.py:2: an assertion continues on comment lines only" ∧
  recoverMessage 3 "    # TENSORLEAN_ASSERT" =
    some "bwd.py:3: TENSORLEAN_ASSERT without its arguments" ∧
  recoverMessage 7 "    #     tensorlean.rlimit(3)) and more" =
    some "bwd.py:7: text behind the assertion" ∧
  recoverMessage 12 "    # TENSORLEAN_ASSERT(hid" =
    some "bwd.py:13: assertion without its closing parenthesis" ∧
  recoverSource "bwd.py" sourceExample = .ok (sourceExample, sourceExample.map fun _ => .source)

/-- An edit of any source line of the copy is rejected at that line. -/
def WrongCopiesExpected : Prop :=
  ∀ entry ∈ [(1, 1), (2, 2), (4, 3), (5, 4), (8, 5), (9, 6), (10, 7), (11, 8), (12, 9)],
    let (line, number) := entry
    exampleMessage line "    delta = 0" =
      some s!"bwd.py:{number}: the copy differs from the captured source at this line"

end AMDGPU.Frontend
