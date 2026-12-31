import AMDGPU.Frontend.Captures
import AMDGPU.Frontend.Kernel
import AMDGPU.Frontend.Memory

/-!
Expected layout of a loaded code object, the counterpart of the layout of global variables in
`Frontend/Kernel.lean`. PTX declares variables with initial values and leaves the layout to the
driver. Here the linker has made the layout, and the statements say what each address holds at first.
No proofs are imported.
-/

namespace AMDGPU.Frontend

/-- Each loaded section has at its addresses the bytes that the file has at its offset, or zeros if it has
no bytes in the file. The loaded sections do not overlap. -/
def LoadedSectionsExpected : Prop :=
  ∀ (file : File) (c : Container), file.container = .ok c →
    (∀ s ∈ c.sections, s.flags / 2 % 2 = 1 → ∀ i < s.size,
      file.initialByte c.segments (s.address + i) =
        some (if s.kind = 8 then 0 else file.field (s.offset + i) 1)) ∧
    (c.sections.filter fun s => s.flags / 2 % 2 = 1).Pairwise fun a b => a.address + a.size ≤ b.address

/-- Every variable is a named object in `.bss` and starts as zeros. No other symbol shares a byte with it,
so neither another variable nor a kernel or a descriptor does. -/
def VariablesExpected : Prop :=
  ∀ (file : File) (c : Container), file.container = .ok c → ∀ v ∈ c.variables,
    0 < v.size ∧ (∀ i < v.size, file.initialByte c.segments (v.address + i) = some 0) ∧
    (∃ s ∈ c.sections, s.name = ".bss" ∧ s.address ≤ v.address ∧
      v.address + v.size ≤ s.address + s.size) ∧
    ∃ own ∈ c.symbols, own.name = v.name ∧ own.address = v.address ∧ own.size = v.size ∧
      ∀ other ∈ c.symbols, other.name ≠ v.name →
        other.address + other.size ≤ v.address ∨ v.address + v.size ≤ other.address

/-- Two kernels of one file have no word of code in common, and what one of them loads does not depend on
which others the file has: both agree about the target. -/
def KernelsApartExpected : Prop :=
  ∀ (file : File) (first second : String) (a b : Kernel), file.kernel first = .ok a →
    file.kernel second = .ok b → first ≠ second →
    a.id = b.id ∧ (a.address + 4 * a.words.length ≤ b.address ∨ b.address + 4 * b.words.length ≤ a.address) ∧
    (a.offset + 4 * a.words.length ≤ b.offset ∨ b.offset + 4 * b.words.length ≤ a.offset)

end AMDGPU.Frontend
