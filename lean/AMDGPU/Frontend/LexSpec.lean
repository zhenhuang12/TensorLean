import AMDGPU.Frontend.Captures
import AMDGPU.Frontend.Elf
import Batteries.Lean.Except

/-!
Expected reading of a code object's bytes, the counterpart of `Frontend/Lex.lean`, which turns PTX text
into tokens. The numbers come from the bytes in little-endian order, nothing is read past the end, and
the containers of the captured files are those `llvm-readelf` lists. No proofs are imported.
-/

namespace AMDGPU.Frontend

/-- A field is its bytes, the first one least significant. -/
def FieldExpected : Prop :=
  ∀ (file : File) (offset count : Nat), file.field offset 0 = 0 ∧
    file.field offset (count + 1) = file.field offset 1 + 256 * file.field (offset + 1) count

/-- Reading succeeds exactly inside the file, and gives the field. -/
def ReadExpected : Prop :=
  ∀ (file : File) (offset count value : Nat), file.read offset count = .ok value ↔
    offset + count ≤ file.size ∧ value = file.field offset count

/-- The lists of all bytes and all words are the fields in order. -/
def ListsExpected : Prop :=
  ∀ file : File,
    file.bytes.length = file.size ∧ file.words.length = file.size / 4 ∧
    (∀ i < file.size, file.bytes[i]? = some (file.field i 1)) ∧
    ∀ i < file.size / 4, file.words[i]? = some (file.field (4 * i) 4)

/-- Slicing succeeds exactly inside the file, also for no bytes, and gives a file of `count` bytes with the
fields of the whole one, shifted. -/
def SliceExpected : Prop :=
  ∀ (file part : File) (offset count : Nat), file.slice offset count = .ok part ↔
    offset + count ≤ file.size ∧ part.size = count ∧ part.bits < 2 ^ (8 * count) ∧
    ∀ start width, start + width ≤ count → part.field start width = file.field (offset + start) width

/-- An edit changes the bytes it names and no others, so a rejected edit is rejected for them. -/
def PatchExpected : Prop :=
  ∀ (file : File) (offset count value : Nat),
    (file.patch offset count value).size = file.size ∧
    (file.patch offset count value).field offset count = value % 2 ^ (8 * count) ∧
    ∀ start width, start + width ≤ offset ∨ offset + count ≤ start →
      (file.patch offset count value).field start width = file.field start width

/-! ### The captured files -/

structure CapturedFile where
  file : File
  target : Target
  size : Nat
  /-- offset and size of `.note`, `.rodata`, `.text` and `.debug_line` -/
  places : List (Nat × Nat)

def capturedFiles : List CapturedFile :=
  [⟨Captures.attnFwd950, .gfx950, 16880,
      [(0x200, 0x770), (0xa40, 0x40), (0xb00, 0x21c0), (0x319f, 0x80e)]⟩,
    ⟨Captures.bwdPreprocess950, .gfx950, 7336,
      [(0x200, 0x448), (0x700, 0x40), (0x800, 0x880), (0x1264, 0x1f4)]⟩,
    ⟨Captures.bwdNoncausal950, .gfx950, 24368,
      [(0x200, 0x9dc), (0xcc0, 0x40), (0xd00, 0x3cc0), (0x4cfc, 0x9cb)]⟩,
    ⟨Captures.attnFwd942, .gfx942, 19528,
      [(0x200, 0x774), (0xa40, 0x40), (0xb00, 0x2e40), (0x3c88, 0x779)]⟩,
    ⟨Captures.bwdPreprocess942, .gfx942, 7472,
      [(0x200, 0x448), (0x700, 0x40), (0x800, 0x840), (0x12aa, 0x235)]⟩,
    ⟨Captures.bwdNoncausal942, .gfx942, 31000,
      [(0x200, 0x9dc), (0xcc0, 0x40), (0xd00, 0x5440), (0x6465, 0xc44)]⟩]

def placesOf (file : File) : Result (List (Nat × Nat)) := do
  let sections ← file.sections
  [".note", ".rodata", ".text", ".debug_line"].mapM fun name =>
    return ((← File.section_ sections name).offset, (← File.section_ sections name).size)

/-- Every capture is for its target, in either mode of XNACK and SRAM ECC (`e_flags` 0x54f and 0x54c). -/
def CapturedFilesExpected : Prop :=
  ∀ entry ∈ capturedFiles, entry.file.size = entry.size ∧
    entry.file.target = .ok { target := entry.target, xnack := none, sramecc := none } ∧
    placesOf entry.file = .ok entry.places

/-! ### Wrong files -/

/-- What the reader says of a file's header after an edit of `count` bytes at `offset`. -/
def headerMessage (file : File) (offset count value : Nat) : Option String :=
  errorOf (file.patch offset count value).target

/-- Another container, class, byte order, ABI, version or machine, an unknown processor, an unknown
flag and a file that ends early are rejected with the byte. Processors 63 and 64 are
`gfx90a` and `gfx940`. -/
def WrongFilesExpected : Prop :=
  ∀ entry ∈ capturedFiles, let file := entry.file
    headerMessage file 0 1 0 = some "byte 0: ELF magic is 1179403520, expected 1179403647" ∧
    headerMessage file 4 1 1 = some "byte 4: ELF class is 1, expected 2" ∧
    headerMessage file 5 1 2 = some "byte 5: byte order is 2, expected 1" ∧
    headerMessage file 7 1 0 = some "byte 7: OS ABI is 0, expected 64" ∧
    headerMessage file 8 1 2 = some "byte 8: code object ABI version is 2, expected 3 or 4" ∧
    headerMessage file 18 2 190 = some "byte 18: e_machine is 190, expected 224" ∧
    headerMessage file 48 1 0x3f = some "byte 48: unknown processor 63 in e_flags" ∧
    headerMessage file 48 1 0x40 = some "byte 48: unknown processor 64 in e_flags" ∧
    headerMessage file 49 1 0x15 = some s!"byte 48: unknown bits in e_flags {
      file.field 48 1 + 256 * 0x15}" ∧
    headerMessage file 49 1 0 = some "byte 48: xnack mode 0 in e_flags" ∧
    errorOf (file.truncate 40).target = some "byte 52: 2 bytes read past the end of the file (40 bytes)" ∧
    errorOf (file.truncate 2000).sections = some
      s!"byte {file.field 40 8 + 64 * file.field 62 2 + 24}: 8 bytes read past the end of the file \
        (2000 bytes)"

end AMDGPU.Frontend
