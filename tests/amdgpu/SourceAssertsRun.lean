import AMDGPU.Frontend

/-!
Read the assertions of an annotated copy of a source file, and print for each one the line it is on,
the first and last line of its statement, and its claim. `test_source_asserts.py` runs this.
-/

open AMDGPU.Frontend

def linesOf (path : String) : IO (List Line) := do
  return (← IO.FS.readFile path).splitOn "\n" |>.map (·.toList)

def main : List String → IO UInt32
  | [name, source, annotated] => do
    match readSourceAsserts name (← linesOf source) (← linesOf annotated) with
    | .ok asserts =>
      for a in asserts do
        IO.println s!"{a.line} {a.before} {a.beforeLast} {a.claim.show}"
      return 0
    | .error message =>
      IO.println message
      return 1
  | _ => return 2
