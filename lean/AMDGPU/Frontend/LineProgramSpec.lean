import AMDGPU.Frontend.KernelBytesSpec
import AMDGPU.Frontend.LineInfo

/-!
What the bytes of the DWARF 4 sections must be for the source locations to be read. The operations of a line
number program and the forms of an attribute are written out here a second time, so a reader that accepts
another operation or form contradicts them. No proofs are imported.
-/

namespace AMDGPU.Frontend

open Bytes

/-! ### Numbers and strings -/

/-- `value` is the unsigned LEB128 number at `offset`, and `next` the offset behind it. -/
inductive UnsignedAt (file : File) : (offset value next : Nat) → Prop
  | last {offset : Nat} (small : file.field offset 1 < 128) :
      UnsignedAt file offset (file.field offset 1) (offset + 1)
  | more {offset rest next : Nat} (large : 128 ≤ file.field offset 1)
      (later : UnsignedAt file (offset + 1) rest next) :
      UnsignedAt file offset (file.field offset 1 - 128 + 128 * rest) next

/-- The signed number has the same bytes. The highest bit of its `7 * (next - offset)` ones is the sign. -/
def SignedAt (file : File) (offset : Nat) (value : ℤ) (next : Nat) : Prop :=
  ∃ bits, UnsignedAt file offset bits next ∧
    value = if 2 * bits < 2 ^ (7 * (next - offset)) then (bits : ℤ) else bits - 2 ^ (7 * (next - offset))

/-- Strings with zero bytes behind them, up to an empty one. -/
inductive StringsAt (file : File) : (offset next : Nat) → Prop
  | done {offset : Nat} (empty : NameAt file offset []) : StringsAt file offset (offset + 1)
  | more {offset next : Nat} {name : List Char} (here : NameAt file offset name) (some_ : name ≠ [])
      (later : StringsAt file (offset + name.length + 1) next) : StringsAt file offset next

/-- The file list: each entry is a path, of which the last part counts, and three numbers. -/
inductive FilesAt (file : File) : (offset : Nat) → List String → (next : Nat) → Prop
  | done {offset : Nat} (empty : NameAt file offset []) : FilesAt file offset [] (offset + 1)
  | more {offset a b c directory time size next : Nat} {folder : List Char} {name : String}
      {names : List String} (here : NameAt file offset (folder ++ name.toList))
      (some_ : folder ++ name.toList ≠ []) (last : '/' ∉ name.toList)
      (whole : folder = [] ∨ folder.getLast? = some '/')
      (first : UnsignedAt file (offset + (folder ++ name.toList).length + 1) directory a)
      (second : UnsignedAt file a time b) (third : UnsignedAt file b size c)
      (later : FilesAt file c names next) : FilesAt file offset (name :: names) next

/-! ### The line number program -/

/-- The row that `state` appends: the address with a file of the list, which counts from 1, and a line. -/
def RowIs (header : File.LineHeader) (state : File.LineState) (row : File.LineRow) : Prop :=
  ∃ index name, ∃ line : Nat, state.fileIndex = index + 1 ∧ header.files[index]? = some name ∧
    state.line = line ∧ row = (state.address, some (name, line))

/-- The rows of the operations from `offset` to `stop` (DWARF 4, sections 6.2.5.1 to 6.2.5.3). A sequence
ends before the program does. `DW_LNE_define_file`, the extended opcode 3, is none of the operations. -/
inductive LineRun (file : File) (header : File.LineHeader) (stop : Nat) :
    (offset : Nat) → File.LineState → List File.LineRow → Prop
  | done {state : File.LineState} (ended : state.address = 0) : LineRun file header stop stop state []
  | special {offset : Nat} {state : File.LineState} {row : File.LineRow} {rows : List File.LineRow}
      (inside : offset < stop) (large : header.opcodeBase ≤ file.field offset 1)
      (own : RowIs header { state with
          address := state.address +
            header.codeStep * ((file.field offset 1 - header.opcodeBase) / header.lineRange)
          line := state.line + header.lineBase +
            ((file.field offset 1 - header.opcodeBase) % header.lineRange : Nat) } row)
      (later : LineRun file header stop (offset + 1) { state with
          address := state.address +
            header.codeStep * ((file.field offset 1 - header.opcodeBase) / header.lineRange)
          line := state.line + header.lineBase +
            ((file.field offset 1 - header.opcodeBase) % header.lineRange : Nat) } rows) :
      LineRun file header stop offset state (row :: rows)
  | copy {offset : Nat} {state : File.LineState} {row : File.LineRow} {rows : List File.LineRow}
      (inside : offset < stop) (small : 1 < header.opcodeBase) (code : file.field offset 1 = 1)
      (own : RowIs header state row) (later : LineRun file header stop (offset + 1) state rows) :
      LineRun file header stop offset state (row :: rows)
  | advanceAddress {offset count next : Nat} {state : File.LineState} {rows : List File.LineRow}
      (inside : offset < stop) (small : 2 < header.opcodeBase) (code : file.field offset 1 = 2)
      (operand : UnsignedAt file (offset + 1) count next)
      (later : LineRun file header stop next
        { state with address := state.address + header.codeStep * count } rows) :
      LineRun file header stop offset state rows
  | advanceLine {offset next : Nat} {lines : ℤ} {state : File.LineState} {rows : List File.LineRow}
      (inside : offset < stop) (small : 3 < header.opcodeBase) (code : file.field offset 1 = 3)
      (operand : SignedAt file (offset + 1) lines next)
      (later : LineRun file header stop next { state with line := state.line + lines } rows) :
      LineRun file header stop offset state rows
  | setFile {offset index next : Nat} {state : File.LineState} {rows : List File.LineRow}
      (inside : offset < stop) (small : 4 < header.opcodeBase) (code : file.field offset 1 = 4)
      (operand : UnsignedAt file (offset + 1) index next)
      (later : LineRun file header stop next { state with fileIndex := index } rows) :
      LineRun file header stop offset state rows
  /-- `DW_LNS_set_column` and `DW_LNS_set_isa` -/
  | skipOperand {offset operand next : Nat} {state : File.LineState} {rows : List File.LineRow}
      (inside : offset < stop) (small : file.field offset 1 < header.opcodeBase)
      (code : file.field offset 1 = 5 ∨ file.field offset 1 = 12)
      (skipped : UnsignedAt file (offset + 1) operand next)
      (later : LineRun file header stop next state rows) : LineRun file header stop offset state rows
  /-- `DW_LNS_negate_stmt`, `set_basic_block`, `set_prologue_end` and `set_epilogue_begin` -/
  | flag {offset : Nat} {state : File.LineState} {rows : List File.LineRow}
      (inside : offset < stop) (small : file.field offset 1 < header.opcodeBase)
      (code : file.field offset 1 ∈ [6, 7, 10, 11])
      (later : LineRun file header stop (offset + 1) state rows) :
      LineRun file header stop offset state rows
  | constantAddress {offset : Nat} {state : File.LineState} {rows : List File.LineRow}
      (inside : offset < stop) (small : 8 < header.opcodeBase) (code : file.field offset 1 = 8)
      (later : LineRun file header stop (offset + 1) { state with address := state.address +
        header.codeStep * ((255 - header.opcodeBase) / header.lineRange) } rows) :
      LineRun file header stop offset state rows
  | fixedAddress {offset : Nat} {state : File.LineState} {rows : List File.LineRow}
      (inside : offset < stop) (small : 9 < header.opcodeBase) (code : file.field offset 1 = 9)
      (later : LineRun file header stop (offset + 3)
        { state with address := state.address + file.field (offset + 1) 2 } rows) :
      LineRun file header stop offset state rows
  | endSequence {offset next : Nat} {state : File.LineState} {rows : List File.LineRow}
      (inside : offset < stop) (small : 0 < header.opcodeBase) (code : file.field offset 1 = 0)
      (size : UnsignedAt file (offset + 1) 1 next) (extended : file.field next 1 = 1)
      (later : LineRun file header stop (next + 1) {} rows) :
      LineRun file header stop offset state ((state.address, none) :: rows)
  | setAddress {offset next : Nat} {state : File.LineState} {rows : List File.LineRow}
      (inside : offset < stop) (small : 0 < header.opcodeBase) (code : file.field offset 1 = 0)
      (size : UnsignedAt file (offset + 1) 9 next) (extended : file.field next 1 = 2)
      (later : LineRun file header stop (next + 9)
        { state with address := file.field (next + 1) 8 } rows) :
      LineRun file header stop offset state rows
  /-- `DW_LNE_set_discriminator` -/
  | discriminator {offset count next : Nat} {state : File.LineState} {rows : List File.LineRow}
      (inside : offset < stop) (small : 0 < header.opcodeBase) (code : file.field offset 1 = 0)
      (size : UnsignedAt file (offset + 1) count next) (extended : file.field next 1 = 4)
      (later : LineRun file header stop (next + count) state rows) :
      LineRun file header stop offset state rows

def LineProgramExpected : Prop :=
  ∀ (file : File) (header : File.LineHeader) (stop fuel offset : Nat) (state : File.LineState)
    (rows : List File.LineRow), file.lineRows header stop fuel offset state = .ok rows →
      LineRun file header stop offset state rows

/-- Number of operands of the standard opcodes 1 to 12, `standard_opcode_lengths`. -/
def standardOperands : List Nat := [0, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 1]

/-- The one line table of the section: its length is that of the section, its version 4, and every instruction
is one operation. The opcode base is 13 with the standard operand counts. The directories, the files and
then the program follow. -/
def LineTableExpected : Prop :=
  ∀ (file : File) (table : Section) (ranges : List LineRange) (files : List String),
    file.lineTable table = .ok (ranges, files) →
    let start := table.offset
    let base := file.field (start + 13) 1
    let program := start + 10 + file.field (start + 6) 4
    let header : File.LineHeader :=
      { codeStep := file.field (start + 10) 1, lineBase := if base < 128 then (base : ℤ) else base - 256
        lineRange := file.field (start + 14) 1, opcodeBase := 13, files }
    file.field start 4 + 4 = table.size ∧ file.field (start + 4) 2 = 4 ∧ file.field (start + 11) 1 = 1 ∧
    0 < header.lineRange ∧ file.field (start + 15) 1 = 13 ∧
    (∀ index operands, standardOperands[index]? = some operands →
      file.field (start + 16 + index) 1 = operands) ∧
    (∃ names, StringsAt file (start + 28) names ∧ FilesAt file names files program) ∧
    ∃ rows, LineRun file header (start + table.size) program {} rows ∧ File.rangesOf rows = .ok ranges

/-! ### Debugging entries -/

/-- Forms whose value is a number of fixed width: `DW_FORM_addr`, `data2`, `data4`, `data8`, `data1`, `flag`,
`strp`, `ref4` and `sec_offset`. -/
def fixedForms : List (Nat × Nat) :=
  [(0x01, 8), (0x05, 2), (0x06, 4), (0x07, 8), (0x0b, 1), (0x0c, 1), (0x0e, 4), (0x13, 4), (0x17, 4)]

/-- The value of an attribute of `form` at `offset`, and the offset behind it. `DW_FORM_udata` is a LEB128
number, `flag_present` has no bytes. The strings and expressions, `string` and `exprloc`, give 0. -/
def FormIs (file : File) (offset form value next : Nat) : Prop :=
  (∃ width, (form, width) ∈ fixedForms ∧ value = file.field offset width ∧ next = offset + width) ∨
  form = 0x0f ∧ UnsignedAt file offset value next ∨
  form = 0x19 ∧ value = 1 ∧ next = offset ∨
  form = 0x08 ∧ value = 0 ∧ (∃ text, NameAt file offset text ∧ next = offset + text.length + 1) ∨
  form = 0x18 ∧ value = 0 ∧ ∃ size after, UnsignedAt file offset size after ∧ next = after + size

def AttributeFormsExpected : Prop :=
  ∀ (file : File) (offset form value next : Nat), file.formValue offset form = .ok (value, next) →
    FormIs file offset form value next

/-- The inlined calls come from the one compilation unit of `.debug_info`: its length is that of the section,
its version 4, its abbreviations are the first ones of `.debug_abbrev`, and addresses have 8 bytes. -/
def UnitExpected : Prop :=
  ∀ (file : File) (sections : List Section) (files : List String) (calls : List InlinedCall),
    file.callsOf sections files = .ok calls →
    ∃ info, sections.filter (·.name = ".debug_info") = [info] ∧
      file.field info.offset 4 + 4 = info.size ∧ file.field (info.offset + 4) 2 = 4 ∧
      file.field (info.offset + 6) 4 = 0 ∧ file.field (info.offset + 10) 1 = 8

end AMDGPU.Frontend
