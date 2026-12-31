import AMDGPU.Frontend.Elf

/-!
Global memory of a loaded code object, the counterpart of `layout` and `initGlobal` in
`Frontend/Kernel.lean`. The loader puts the loaded segments at one distance from their addresses. A
byte that the file holds has its value there, and the rest of a segment is zero. The official code
objects have variables only in `.bss` and no relocations, so this is all of the initial memory. The
decoder accepts no instruction that forms the address of a variable, so accepted code does not use
them.
-/

namespace AMDGPU.Frontend

/-- A variable in global memory, which starts as zero. -/
structure GlobalVariable where
  name : String
  address : Nat
  size : Nat
  deriving DecidableEq, Repr

/-- The variables, in the order of the symbol table. -/
def Container.variables (c : Container) : List GlobalVariable :=
  (c.symbols.filter fun s => s.kind == 1 && !File.isDescriptorName s.name).map fun s =>
    { name := s.name, address := s.address, size := s.size }

/-- The byte that the loaded code object has at a virtual address, none outside its segments. -/
def File.initialByte (file : File) (segments : List Segment) (address : Nat) : Option Nat :=
  (segments.find? fun s => File.isLoad s &&
      decide (s.address ≤ address ∧ address < s.address + s.memory)).map fun s =>
    if address < s.address + s.size then file.field (s.offset + (address - s.address)) 1 else 0

end AMDGPU.Frontend
