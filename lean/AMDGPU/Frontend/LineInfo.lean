import AMDGPU.Frontend.Kernel

/-!
Source locations of a kernel's instructions, from the DWARF 4 sections a Triton code object carries:
`.debug_line` gives the file and line of each instruction, `.debug_info` and `.debug_ranges` the call
sites it is inlined at. This is what `.loc` and `inlined_at` give for PTX. A code object without
`.debug_line` has no locations. A malformed or unsupported table is an error.
-/

namespace AMDGPU.Frontend

/-- A source file, by its name, and a line. -/
abbrev Location := String × Nat

/-- Code at addresses `start` to `stop - 1` comes from `location`. -/
structure LineRange where
  start : Nat
  stop : Nat
  location : Location
  deriving DecidableEq, Repr

/-- The code in `ranges` is inlined at `site`. `depth` is its nesting. -/
structure InlinedCall where
  depth : Nat
  ranges : List (Nat × Nat)
  site : Location
  deriving DecidableEq, Repr

structure LineInfo where
  ranges : List LineRange := []
  calls : List InlinedCall := []
  deriving DecidableEq, Repr

namespace File

/-- `next value`, with `value` computed before `next` goes on. Without it, the kernel would compute an
address or line again at each use. -/
def computed {α : Type} (value : Nat) (next : Nat → α) : α :=
  match value with
  | 0 => next 0
  | value + 1 => next (value + 1)

theorem computed_eq {α : Type} (value : Nat) (next : Nat → α) : computed value next = next value := by
  cases value <;> rfl

/-- An unsigned LEB128 number and the offset after it. -/
def uleb (file : File) : (fuel offset : Nat) → Result (Nat × Nat)
  | 0, offset => .error s!"byte {offset}: LEB128 number too long"
  | fuel + 1, offset => do
    let byte ← file.read offset 1
    if byte < 128 then return (byte, offset + 1)
    let (rest, next) ← file.uleb fuel (offset + 1)
    return (byte - 128 + 128 * rest, next)

def unsigned (file : File) (offset : Nat) : Result (Nat × Nat) := file.uleb 10 offset

/-- A signed LEB128 number and the offset after it. -/
def signed (file : File) (offset : Nat) : Result (Int × Nat) := do
  let (value, next) ← file.unsigned offset
  let limit := 2 ^ (7 * (next - offset))
  return (if 2 * value < limit then value else (value : Int) - limit, next)

/-- A string that ends with a zero byte, and the offset after it. -/
def cstring (file : File) (offset : Nat) : Result (String × Nat) := do
  let bytes ← file.terminated file.size 4096 offset
  return (String.ofList (bytes.map Char.ofNat), offset + bytes.length + 1)

/-- Strings up to an empty one, and the offset after it. -/
def cstrings (file : File) : (fuel offset : Nat) → Result (List String × Nat)
  | 0, offset => .error s!"byte {offset}: string list without an end"
  | fuel + 1, offset => do
    let (first, next) ← file.cstring offset
    if first.isEmpty then return ([], next)
    let (rest, stop) ← file.cstrings fuel next
    return (first :: rest, stop)

/-- The last part of a path. -/
def lastPart (path : String) : String :=
  String.ofList (path.toList.reverse.takeWhile (· != '/')).reverse

/-- The names in a line table's file list, and the offset after it. -/
def fileNames (file : File) : (fuel offset : Nat) → Result (List String × Nat)
  | 0, offset => .error s!"byte {offset}: file list without an end"
  | fuel + 1, offset => do
    let (name, next) ← file.cstring offset
    if name.isEmpty then return ([], next)
    let (_, next) ← file.unsigned next
    let (_, next) ← file.unsigned next
    let (_, next) ← file.unsigned next
    let (rest, stop) ← file.fileNames fuel next
    return (lastPart name :: rest, stop)

/-- The constants of a line number program. -/
structure LineHeader where
  codeStep : Nat
  lineBase : Int
  lineRange : Nat
  opcodeBase : Nat
  files : List String

/-- The registers of the line number machine that locations depend on. -/
structure LineState where
  address : Nat := 0
  fileIndex : Nat := 1
  line : Int := 1

/-- A row of the table, or the end of a sequence. -/
abbrev LineRow := Nat × Option Location

def LineHeader.row (header : LineHeader) (offset : Nat) (state : LineState) : Result LineRow := do
  let some name := header.files[state.fileIndex - 1]? | .error s!"byte {offset}: no file {state.fileIndex}"
  require (0 < state.fileIndex) s!"byte {offset}: no file 0"
  match state.line with
  | .ofNat line => computed state.address fun address => computed line fun line =>
    return (address, some (name, line))
  | _ => .error s!"byte {offset}: negative line"

/-- Run the line number program up to `stop` (DWARF 4, section 6.2.5). -/
def lineRows (file : File) (header : LineHeader) (stop : Nat) :
    (fuel offset : Nat) → LineState → Result (List LineRow)
  | 0, offset, _ => .error s!"byte {offset}: line table without an end"
  | fuel + 1, offset, state =>
    if offset = stop then
      require (state.address == 0) s!"byte {offset}: line sequence without an end" >>= fun _ => .ok []
    else do
      require (offset < stop) s!"byte {offset}: line table past its end"
      let opcode ← file.read offset 1
      let next := offset + 1
      let continue_ := file.lineRows header stop fuel
      let advance (count : Nat) : Nat := state.address + header.codeStep * count
      if header.opcodeBase ≤ opcode then
        let adjusted := opcode - header.opcodeBase
        let state := { state with
          address := advance (adjusted / header.lineRange)
          line := state.line + header.lineBase + (adjusted % header.lineRange : Nat) }
        return (← header.row offset state) :: (← continue_ next state)
      match opcode with
      | 0 =>
        let (size, next) ← file.unsigned next
        let after := next + size
        match ← file.read next 1, size with
        | 1, 1 => computed state.address fun address => return (address, none) :: (← continue_ after {})
        | 2, 9 => continue_ after { state with address := ← file.read (next + 1) 8 }
        | 4, _ => continue_ after state
        | code, _ => .error s!"byte {next}: extended line opcode {code} of {size} bytes"
      | 1 => return (← header.row offset state) :: (← continue_ next state)
      | 2 =>
        let (count, next) ← file.unsigned next
        continue_ next { state with address := advance count }
      | 3 =>
        let (lines, next) ← file.signed next
        continue_ next { state with line := state.line + lines }
      | 4 =>
        let (index, next) ← file.unsigned next
        continue_ next { state with fileIndex := index }
      | 5 | 12 => continue_ (← file.unsigned next).2 state
      | 6 | 7 | 10 | 11 => continue_ next state
      | 8 => continue_ next { state with
          address := advance ((255 - header.opcodeBase) / header.lineRange) }
      | 9 => continue_ (next + 2) { state with address := state.address + (← file.read next 2) }
      | _ => .error s!"byte {offset}: line opcode {opcode}"

/-- The code between each row and the next one. Addresses may not decrease. -/
def rangesOf : List LineRow → Result (List LineRange)
  | (start, some location) :: (stop, next) :: rest => do
    require (start ≤ stop) s!"address {start}: line table out of order"
    let later ← rangesOf ((stop, next) :: rest)
    return if start = stop then later else { start, stop, location } :: later
  | (_, none) :: rest => rangesOf rest
  | [(start, some _)] => .error s!"address {start}: line sequence without an end"
  | [] => .ok []

/-- The line table of the one compilation unit, and its files. -/
def lineTable (file : File) (table : Section) : Result (List LineRange × List String) := do
  let start := table.offset
  let stop := start + 4 + (← file.read start 4)
  require (stop == start + table.size) s!"byte {start}: more than one line table"
  file.expect (start + 4) 2 4 "DWARF line table version"
  let program := start + 10 + (← file.read (start + 6) 4)
  let lineBase ← file.read (start + 13) 1
  let lineRange ← file.read (start + 14) 1
  let opcodeBase ← file.read (start + 15) 1
  file.expect (start + 11) 1 1 "operations per instruction"
  -- operand counts of the standard opcodes 1 to 12
  file.expect (start + 15) 13 0x0100000100000001010101000d "standard line opcodes"
  require (0 < lineRange) s!"byte {start + 14}: line range 0"
  let (_, next) ← file.cstrings 256 (start + 28)
  let (files, next) ← file.fileNames 256 next
  require (next == program) s!"byte {next}: line program expected at byte {program}"
  let header : LineHeader :=
    { codeStep := ← file.read (start + 10) 1
      lineBase := if lineBase < 128 then lineBase else (lineBase : Int) - 256
      lineRange, opcodeBase, files }
  return (← rangesOf (← file.lineRows header stop table.size program {}), files)

/-! ### Inlined calls -/

/-- What a kind of debugging entry contains: its tag, whether it has children, attributes, forms. -/
structure Abbreviation where
  code : Nat
  tag : Nat
  children : Bool
  fields : List (Nat × Nat)

def abbreviationFields (file : File) : (fuel offset : Nat) → Result (List (Nat × Nat) × Nat)
  | 0, offset => .error s!"byte {offset}: abbreviation without an end"
  | fuel + 1, offset => do
    let (attr, next) ← file.unsigned offset
    let (form, next) ← file.unsigned next
    if attr = 0 ∧ form = 0 then return ([], next)
    let (rest, stop) ← file.abbreviationFields fuel next
    return ((attr, form) :: rest, stop)

def abbreviations (file : File) : (fuel offset : Nat) → Result (List Abbreviation)
  | 0, offset => .error s!"byte {offset}: abbreviations without an end"
  | fuel + 1, offset => do
    let (code, next) ← file.unsigned offset
    if code = 0 then return []
    let (tag, next) ← file.unsigned next
    let children ← file.read next 1
    let (fields, next) ← file.abbreviationFields 64 (next + 1)
    return { code, tag, children := children == 1, fields } :: (← file.abbreviations fuel next)

/-- An attribute's number, zero for strings and expressions, and the offset after it. -/
def formValue (file : File) (offset : Nat) : (form : Nat) → Result (Nat × Nat)
  | 0x01 | 0x07 => return (← file.read offset 8, offset + 8)
  | 0x05 => return (← file.read offset 2, offset + 2)
  | 0x06 | 0x0e | 0x13 | 0x17 => return (← file.read offset 4, offset + 4)
  | 0x0b | 0x0c => return (← file.read offset 1, offset + 1)
  | 0x0f => file.unsigned offset
  | 0x08 => return (0, (← file.cstring offset).2)
  | 0x18 => do
    let (size, next) ← file.unsigned offset
    return (0, next + size)
  | 0x19 => .ok (1, offset)
  | form => .error s!"byte {offset}: debugging attribute of form {form}"

/-- The attributes of an entry with their forms, and the offset after them. -/
def attributes (file : File) :
    List (Nat × Nat) → (offset : Nat) → Result (List (Nat × Nat × Nat) × Nat)
  | [], offset => .ok ([], offset)
  | (attr, form) :: rest, offset => do
    let (value, next) ← file.formValue offset form
    let (values, stop) ← file.attributes rest next
    return ((attr, form, value) :: values, stop)

/-- Address ranges of `.debug_ranges`, relative to the unit's first address. -/
def addressRanges (file : File) (base : Nat) : (fuel offset : Nat) → Result (List (Nat × Nat))
  | 0, offset => .error s!"byte {offset}: range list without an end"
  | fuel + 1, offset => do
    let start ← file.read offset 8
    let stop ← file.read (offset + 8) 8
    if start = 0 ∧ stop = 0 then return []
    require (start ≤ stop) s!"byte {offset}: address range out of order"
    let later ← file.addressRanges base fuel (offset + 16)
    computed (base + start) fun first => computed (base + stop) fun last =>
      return (first, last) :: later

/-- What `inlinedCalls` needs besides the entries. -/
structure UnitContext where
  kinds : List Abbreviation
  files : List String
  rangesAt : Nat
  base : Nat
  stop : Nat

def inlinedCall (file : File) (unit : UnitContext) (offset depth : Nat)
    (values : List (Nat × Nat × Nat)) : Result InlinedCall := do
  let get (attr : Nat) : Option (Nat × Nat) := values.lookup attr
  let ranges ← match get 0x55, get 0x11, get 0x12 with
    | some (_, list), none, none => file.addressRanges unit.base file.size (unit.rangesAt + list)
    -- a constant `DW_AT_high_pc` is a length
    | none, some (_, low), some (form, high) =>
      computed low fun first => computed (if form = 0x01 then high else low + high) fun last =>
        .ok [(first, last)]
    | _, _, _ => .error s!"byte {offset}: inlined call without its addresses"
  match get 0x58, get 0x59 with
  | some (_, index + 1), some (_, line) =>
    let some name := unit.files[index]? | .error s!"byte {offset}: no file {index + 1}"
    computed line fun line => return { depth, ranges, site := (name, line) }
  | _, _ => .error s!"byte {offset}: inlined call without its place"

/-- The inlined calls among the entries from `offset` on, in the order of the entries. -/
def inlinedCalls (file : File) (unit : UnitContext) :
    (fuel offset depth : Nat) → Result (List InlinedCall)
  | 0, offset, _ => .error s!"byte {offset}: debugging entries without an end"
  | fuel + 1, offset, depth =>
    if offset = unit.stop then .ok [] else do
      let (code, next) ← file.unsigned offset
      if code = 0 then return ← file.inlinedCalls unit fuel next (depth - 1)
      let some kind := unit.kinds.find? (·.code == code)
        | .error s!"byte {offset}: unknown debugging entry {code}"
      let (values, next) ← file.attributes kind.fields next
      let rest ← file.inlinedCalls unit fuel next (if kind.children then depth + 1 else depth)
      if kind.tag = 0x1d then return (← file.inlinedCall unit offset depth values) :: rest
      return rest

def callsOf (file : File) (sections : List Section) (files : List String) :
    Result (List InlinedCall) := do
  let info ← section_ sections ".debug_info"
  let kindsAt ← section_ sections ".debug_abbrev"
  let start := info.offset
  let stop := start + 4 + (← file.read start 4)
  require (stop == start + info.size) s!"byte {start}: more than one compilation unit"
  file.expect (start + 4) 2 4 "DWARF version"
  file.expect (start + 6) 4 0 "abbreviation offset"
  file.expect (start + 10) 1 8 "address size"
  let kinds ← file.abbreviations 256 kindsAt.offset
  -- the unit itself comes first, and its first address is the base of the range lists
  let (code, next) ← file.unsigned (start + 11)
  let some kind := kinds.find? (·.code == code) | .error s!"byte {start + 11}: unknown debugging entry {code}"
  let (values, _) ← file.attributes kind.fields next
  let some (_, base) := values.lookup 0x11 | .error s!"byte {start + 11}: unit without its first address"
  let rangesAt := match section_ sections ".debug_ranges" with
    | .ok found => found.offset
    | .error _ => file.size
  file.inlinedCalls { kinds, files, rangesAt, base, stop } info.size (start + 11) 0

/-- The source locations of the file's code. -/
def lineInfo (file : File) : Result LineInfo := do
  let sections ← file.sections
  match sections.find? (·.name == ".debug_line") with
  | none => return {}
  | some table =>
    let (ranges, files) ← file.lineTable table
    return { ranges, calls := ← file.callsOf sections files }

end File

namespace LineInfo

/-- The location of the code at an address. -/
def location (info : LineInfo) (address : Nat) : Option Location :=
  (info.ranges.find? fun r => decide (r.start ≤ address ∧ address < r.stop)).map (·.location)

/-- The call sites the code at an address is inlined at, the innermost first. -/
def sites (info : LineInfo) (address : Nat) : List Location :=
  ((info.calls.filter fun call =>
    call.ranges.any fun (start, stop) => decide (start ≤ address ∧ address < stop)).map
      (·.site)).reverse

/-- The location of the code at an address and then its call sites, the innermost first. -/
def chain (info : LineInfo) (address : Nat) : List Location :=
  match info.location address with
  | some location => location :: info.sites address
  | none => []

/-- Code at an address outside these ranges has no place that passes `test`. -/
def rangesFrom (info : LineInfo) (test : Location → Bool) : List (Nat × Nat) :=
  (info.ranges.filter fun range => test range.location).map (fun range => (range.start, range.stop)) ++
    (info.calls.filter fun call => test call.site).flatMap (·.ranges)

end LineInfo

namespace Kernel

/-- Virtual address of the instruction at word `pc`. -/
def addressOf (k : Kernel) (pc : Nat) : Nat := k.address + 4 * pc

/-- The words of the kernel whose location, or a call site they are inlined at, passes `test`. The
ranges come first because looking up every word in the whole table takes long. -/
def wordsFrom (k : Kernel) (info : LineInfo) (test : Location → Bool) : List Nat :=
  let ranges := info.rangesFrom test
  (List.range k.words.length).filter fun pc =>
    let address := k.addressOf pc
    ranges.any (fun (start, stop) => decide (start ≤ address ∧ address < stop)) &&
      (info.chain address).any test

/-- The words of the kernel whose code comes from line `line` of the source file `file`, there or
inlined. -/
def wordsAtLine (k : Kernel) (info : LineInfo) (place : Location) : List Nat :=
  k.wordsFrom info fun (file, line) => line == place.2 && file == place.1

end Kernel

end AMDGPU.Frontend
