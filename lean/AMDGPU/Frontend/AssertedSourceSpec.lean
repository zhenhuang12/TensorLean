import AMDGPU.Frontend.AssertedSource
import AMDGPU.Frontend.SourceAssertsSpec

/-!
Expected relation of an annotated copy to the captured source, the counterpart of
`Frontend/AssertedPtx.lean`. No proofs are imported.
-/

namespace AMDGPU.Frontend

/-- Only comment lines are taken out of the copy, and `readSourceAsserts` compares the captured source
with exactly what is left. -/
def RecoverExpected : Prop :=
  ∀ (name : String) (annotated source : List Line) (marked : List Mark),
    recoverSource name annotated = .ok (source, marked) →
    marked.length = annotated.length ∧
    (∀ (i : Nat) (line : Line) (mark : Mark), annotated[i]? = some line → marked[i]? = some mark →
      mark ≠ .source → isComment line = true) ∧
    source.length = marked.countP (· = .source) ∧
    ∀ other asserts, readSourceAsserts name other annotated = .ok asserts → other = source

/-- A copy without assertions is its own source. -/
def PlainExpected : Prop :=
  ∀ (name : String) (lines : List Line), (∀ line ∈ lines, startsAssert line = false) →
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

/-- An edit of any source line of the copy is rejected at that line. -/
def WrongCopiesExpected : Prop :=
  ∀ entry ∈ [(1, 1), (2, 2), (4, 3), (5, 4), (8, 5), (9, 6), (10, 7), (11, 8), (12, 9)],
    let (line, number) := entry
    exampleMessage line "    delta = 0" =
      some s!"bwd.py:{number}: the copy differs from the captured source at this line"

end AMDGPU.Frontend
