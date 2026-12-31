import AMDGPU.Frontend.Decode
import AMDGPU.Semantics.WaitStates

/-! Print the decoded instructions of a file of hexadecimal code words, one per line, then the
offsets that lack a required wait state.
Usage: `lean --run DecodeDump.lean <gfx950|gfx942> <words>`. -/

open AMDGPU

def main : List String → IO UInt32
  | [name, path] => do
    let target : Target ← match name with
      | "gfx950" => pure .gfx950
      | "gfx942" => pure .gfx942
      | _ => throw (.userError s!"unknown target {name}")
    let digit (value : Nat) (character : Char) : Nat :=
      16 * value + (if character.isDigit then character.toNat - 48 else character.toLower.toNat - 87)
    let text ← IO.FS.readFile path
    let words := ((text.split Char.isWhitespace).toList.map (·.toString)).filter (· ≠ "")
      |>.map fun word => word.foldl digit 0
    match Decode.code target words with
    | .error message =>
      IO.println s!"error: {message}"
      return 1
    | .ok entries =>
      let mut offset := 0
      for entry in entries do
        if let some (instr, size) := entry then
          IO.println s!"{offset} {size} {(repr instr).pretty (width := 100000)}"
        offset := offset + 1
      let missing := Instr.unspaced target (Decode.program entries) entries.length
      IO.println s!"missing wait states: {missing}"
      return 0
  | _ => throw (.userError "expected a target and a file of words")
