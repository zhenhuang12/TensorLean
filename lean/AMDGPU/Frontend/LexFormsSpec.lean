import AMDGPU.Frontend.KernelBytesSpec

/-!
What a file must be for its header, sections and segments to be read, said about its bytes. The tables of the
accepted forms are written out here a second time, so a reader that accepts another form contradicts them. No
proofs are imported.
-/

namespace AMDGPU.Frontend

open Bytes

/-- Offset, width and value of the header fields that have one value: `EI_MAG`, `EI_CLASS`, `EI_DATA`,
`EI_VERSION`, `EI_OSABI`, `e_type`, `e_machine`, `e_version`, `e_entry`, `e_ehsize`, `e_phentsize` and
`e_shentsize`. -/
def headerFields : List (Nat × Nat × Nat) :=
  [(0, 4, 0x464c457f), (4, 1, 2), (5, 1, 1), (6, 1, 1), (7, 1, 64), (16, 2, 3), (18, 2, 224), (20, 4, 1),
    (24, 8, 0), (52, 2, 64), (54, 2, 56), (58, 2, 64)]

/-- The header is read exactly if these fields have their values, `EI_ABIVERSION` is 3 or 4, for the code
object versions 5 and 6, and `e_flags` is that of the target. -/
def HeaderExpected : Prop :=
  ∀ (file : File) (id : TargetId), file.target = .ok id ↔
    60 ≤ file.size ∧ (∀ entry ∈ headerFields, file.field entry.1 entry.2.1 = entry.2.2) ∧
    (file.field 8 1 = 3 ∨ file.field 8 1 = 4) ∧ TargetIs file id

/-- Name, type and flags that a section may have together. Flag 1 is writable, 2 allocated, 4 executable,
0x10 merged and 0x20 strings. -/
def SectionForm (name : String) (kind flags : Nat) : Prop :=
  (name, kind, flags) ∈ [("", 0, 0),
    (".text", 1, 2 + 4), (".rodata", 1, 2), (".rodata", 1, 2 + 0x30), (".eh_frame", 1, 2), (".bss", 8, 1 + 2),
    (".note", 7, 2), (".dynamic", 6, 1 + 2), (".dynsym", 11, 2), (".dynstr", 3, 2), (".hash", 5, 2),
    (".gnu.hash", 0x6ffffff6, 2), (".relro_padding", 8, 1 + 2),
    (".symtab", 2, 0), (".strtab", 3, 0), (".shstrtab", 3, 0), (".comment", 1, 0x30),
    (".AMDGPU.csdata", 1, 0), (".AMDGPU.gpr_maximums", 1, 0)] ∨
  (∃ rest, name = ".debug_" ++ rest) ∧ kind = 1 ∧ (flags = 0 ∨ flags = 0x30)

/-- The check of one section accepts exactly these forms. A section that is not allocated has no address. -/
def SectionCheckExpected : Prop :=
  ∀ s : Section, s.check = .ok () ↔
    SectionForm s.name s.kind s.flags ∧ (s.flags / 2 % 2 = 1 ∨ s.address = 0)

/-- If the sections of a file are read, every section header of the file is among them, in order, with the
fields of its bytes. All have a form above and names of their own, and end inside the file unless they occupy
no bytes of it. -/
def SectionFormsExpected : Prop :=
  ∀ (file : File) (sections : List Section), file.sections = .ok sections →
    sections.length = file.field 60 2 ∧ (sections.Pairwise fun a b => a.name ≠ b.name) ∧
    ∀ index s, sections[index]? = some s → let header := sectionHeader file index
      NameAt file (sectionName file index) s.name.toList ∧
      s = { name := s.name, kind := file.field (header + 4) 4, flags := file.field (header + 8) 8
            address := file.field (header + 16) 8, offset := file.field (header + 24) 8
            size := file.field (header + 32) 8, link := file.field (header + 40) 4
            info := file.field (header + 44) 4, entry := file.field (header + 56) 8, header } ∧
      SectionForm s.name s.kind s.flags ∧ (s.flags / 2 % 2 = 1 ∨ s.address = 0) ∧
      (s.kind = 8 ∨ s.offset + s.size ≤ file.size)

/-- Type and flags that a segment may have together. Flag 1 is executable, 2 writable and 4 readable. -/
def segmentPairs : List (Nat × Nat) :=
  [(1, 4), (1, 4 + 1), (1, 4 + 2), (2, 4 + 2), (4, 4), (6, 4), (0x6474e551, 4 + 2), (0x6474e552, 4)]

/-- If the segments of a file are read, every program header of the file is among them, in order, with the
fields of its bytes and a form above. Their bytes are inside the file, and loaded ones follow each other in
memory. -/
def SegmentFormsExpected : Prop :=
  ∀ (file : File) (segments : List Segment), file.segments = .ok segments →
    segments.length = file.field 56 2 ∧
    ((segments.filter (·.kind = 1)).Pairwise fun a b => a.address + a.memory ≤ b.address) ∧
    ∀ index s, segments[index]? = some s → let header := file.field 32 8 + 56 * index
      s = { kind := file.field header 4, flags := file.field (header + 4) 4
            offset := file.field (header + 8) 8, address := file.field (header + 16) 8
            size := file.field (header + 32) 8, memory := file.field (header + 40) 8, header } ∧
      (s.kind, s.flags) ∈ segmentPairs ∧ s.offset + s.size ≤ file.size ∧ s.size ≤ s.memory

end AMDGPU.Frontend
