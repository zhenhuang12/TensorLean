import AMDGPU.Frontend.CodeObject

/-!
The MessagePack values that code object metadata uses. Floating point, binary and extension values do
not occur in it and are rejected, as are keys that are not strings, repeated keys and truncated input.
A map keeps the offset of each key for diagnostics.
-/

namespace AMDGPU.Frontend

inductive Value where
  | null
  | bool (value : Bool)
  | int (value : Int)
  | text (value : String)
  | array (items : List Value)
  | map (entries : List (String × Nat × Value))

namespace File

/-- The text in `count` bytes at `offset`. -/
def textAt (file : File) (offset count : Nat) : Result String := do
  let bytes := (← file.slice offset count).bytes
  require (bytes.all (· < 128)) s!"byte {offset}: not an ASCII string"
  return String.ofList (bytes.map Char.ofNat)

/-- The big-endian number in `count` bytes. -/
def bigEndian (file : File) (offset count : Nat) : Result Nat := do
  let bytes := (← file.slice offset count).bytes
  return bytes.foldl (fun value byte => 256 * value + byte) 0

/-- What the first byte of a value announces. The numbers are the offset after the head, and a count. -/
inductive Head where
  | value (value : Value)
  | text (count : Nat)
  | array (count : Nat)
  | map (count : Nat)

def head (file : File) (offset : Nat) : Result (Head × Nat) := do
  let tag ← file.read offset 1
  let next := offset + 1
  let sized (width : Nat) (make : Nat → Head) : Result (Head × Nat) :=
    return (make (← file.bigEndian next width), next + width)
  let signed (width value : Nat) : Head :=
    .value (.int (if value < 2 ^ (8 * width - 1) then value else (value : Int) - 2 ^ (8 * width)))
  if tag < 0x80 then return (.value (.int tag), next)
  else if tag < 0x90 then return (.map (tag - 0x80), next)
  else if tag < 0xa0 then return (.array (tag - 0x90), next)
  else if tag < 0xc0 then return (.text (tag - 0xa0), next)
  else if 0xe0 ≤ tag then return (.value (.int ((tag : Int) - 256)), next)
  else match tag with
    | 0xc0 => return (.value .null, next)
    | 0xc2 => return (.value (.bool false), next)
    | 0xc3 => return (.value (.bool true), next)
    | 0xcc => sized 1 fun value => .value (.int value)
    | 0xcd => sized 2 fun value => .value (.int value)
    | 0xce => sized 4 fun value => .value (.int value)
    | 0xcf => sized 8 fun value => .value (.int value)
    | 0xd0 => sized 1 (signed 1)
    | 0xd1 => sized 2 (signed 2)
    | 0xd2 => sized 4 (signed 4)
    | 0xd3 => sized 8 (signed 8)
    | 0xd9 => sized 1 .text
    | 0xda => sized 2 .text
    | 0xdb => sized 4 .text
    | 0xdc => sized 2 .array
    | 0xdd => sized 4 .array
    | 0xde => sized 2 .map
    | 0xdf => sized 4 .map
    | tag => .error s!"byte {offset}: metadata of unsupported type {tag}"

mutual
  /-- The value at `offset` and the offset after it. Each value takes a byte, so the size of the file
  bounds `fuel`. -/
  def value (file : File) : (fuel offset : Nat) → Result (Value × Nat)
    | 0, offset => .error s!"byte {offset}: metadata nested too deeply"
    | fuel + 1, offset => do
      let (head, next) ← file.head offset
      match head with
      | .value value => return (value, next)
      | .text count => return (.text (← file.textAt next count), next + count)
      | .array count =>
        let (items, stop) ← file.items fuel count next
        return (.array items, stop)
      | .map count =>
        let (entries, stop) ← file.entries fuel count next
        return (.map entries, stop)

  def items (file : File) : (fuel count offset : Nat) → Result (List Value × Nat)
    | _, 0, offset => .ok ([], offset)
    | 0, _ + 1, offset => .error s!"byte {offset}: metadata nested too deeply"
    | fuel + 1, count + 1, offset => do
      let (first, next) ← file.value fuel offset
      let (rest, stop) ← file.items fuel count next
      return (first :: rest, stop)

  def entries (file : File) : (fuel count offset : Nat) → Result (List (String × Nat × Value) × Nat)
    | _, 0, offset => .ok ([], offset)
    | 0, _ + 1, offset => .error s!"byte {offset}: metadata nested too deeply"
    | fuel + 1, count + 1, offset => do
      let (key, next) ← file.value fuel offset
      let .text name := key | .error s!"byte {offset}: metadata key that is not a string"
      let (first, next) ← file.value fuel next
      let (rest, stop) ← file.entries fuel count next
      require (rest.all (·.1 != name)) s!"byte {offset}: repeated metadata key {name}"
      return ((name, offset, first) :: rest, stop)
end

end File

end AMDGPU.Frontend
