import AMDGPU.Frontend.DecodeMode
import AMDGPU.Semantics.WaitStates

/-! Print decoded instructions.

`program <target> <words>` prints a file of hexadecimal code words, one instruction per line, then the offsets that lack a required wait state. `modes <file>` reads lines
`<target> <mode> <words>` and prints the error or the number of instructions and missing wait states of each. `cases <file>` decodes every line `<target> <words>` of a file
separately and prints one line for each. -/

open AMDGPU

def targetOf : String → IO Target
  | "gfx950" => pure .gfx950
  | "gfx942" => pure .gfx942
  | name => throw (.userError s!"unknown target {name}")

def fields (text : String) : List String :=
  ((text.split Char.isWhitespace).toList.map (·.toString)).filter (· ≠ "")

def hexadecimal (word : String) : Nat :=
  let digit (value : Nat) (character : Char) : Nat :=
    16 * value + (if character.isDigit then character.toNat - 48 else character.toLower.toNat - 87)
  word.foldl digit 0

def render (instr : Instr) : String := (repr instr).pretty (width := 100000)

def decodeCase (line : String) : IO String := do
  match fields line with
  | [] => throw (.userError "empty case")
  | name :: words =>
    let target ← targetOf name
    match Decode.code target (words.map hexadecimal) with
    | .error message => return s!"error: {message}"
    | .ok ⟨entries⟩ => return "; ".intercalate (entries.filterMap fun entry =>
        entry.map fun (instr, size) => s!"{size} {render instr}")

def main : List String → IO UInt32
  | ["program", name, path] => do
    let target ← targetOf name
    match Decode.code target ((fields (← IO.FS.readFile path)).map hexadecimal) with
    | .error message =>
      IO.println s!"error: {message}"
      return 1
    | .ok ⟨entries⟩ =>
      let mut offset := 0
      for entry in entries do
        if let some (instr, size) := entry then
          IO.println s!"{offset} {size} {render instr}"
        offset := offset + 1
      let missing := Instr.unspaced target (Decode.program entries) entries.length
      IO.println s!"missing wait states: {missing}"
      return 0
  | ["modes", path] => do
    for line in ← IO.FS.lines path do
      let name :: mode :: words := fields line | throw (.userError "expected a target, a mode and words")
      let target ← targetOf name
      match Decode.codeInMode target (hexadecimal mode) (words.map hexadecimal) with
      | .error message => IO.println s!"error: {message}"
      | .ok entries =>
        let missing := Instr.unspaced target (Decode.program entries) entries.length
        IO.println s!"{(entries.filterMap id).length} instructions, missing wait states: {missing}"
    return 0
  | ["cases", path] => do
    for line in ← IO.FS.lines path do
      IO.println (← decodeCase line)
    return 0
  | _ => throw (.userError "expected: program <target> <words>, modes <file>, or cases <file>")
