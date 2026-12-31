import AMDGPU.Frontend.SourceAsserts

/-!
The annotated copy of a source file against the captured one, the counterpart of
`Frontend/AssertedPtx.lean`. A CUDA assertion is code, so PTX is compiled from the annotated file and
compared. A Triton assertion is a comment in a copy that is never compiled. The code object is the
captured one, and it remains to recover the captured source from the copy and to map the lines.
-/

namespace AMDGPU.Frontend

/-- The captured source of an annotated copy, and what each line of the copy is. -/
def recoverSource (name : String) (annotated : List Line) : Result (List Line × List Mark) := do
  let marked ← marks name 1 0 annotated
  return (unannotated annotated marked, marked)

/-- The number in the captured source of line `line` of the copy, none for a line of an assertion. -/
def sourceLine (marked : List Mark) (line : Nat) : Option Nat :=
  if line = 0 ∨ marked[line - 1]? ≠ some .source then none
  else some ((marked.take line).countP (· = .source))

end AMDGPU.Frontend
