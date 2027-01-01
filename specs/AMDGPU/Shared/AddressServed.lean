import Mathlib.Data.Int.Notation

/-!
The launches whose buffers lie below `2^48` (`docs/amdgpu/differences/address-space.md`). A buffer resource of gfx942
and gfx950 has a base address of 48 bits, and the PTX specifications allow 64-bit addresses.
-/

namespace AMDGPU.Shared

/-- A buffer of a launch: its first byte and its size in bytes. -/
structure Placement where
  address : ℤ
  bytes : ℤ

/-- Each buffer starts below `2^48`. -/
def StartsBelow48 (buffers : List Placement) : Prop :=
  ∀ buffer ∈ buffers, 0 ≤ buffer.address ∧ buffer.address < 2 ^ 48

/-- Each buffer ends at `2^48` or below. -/
def EndsBelow48 (buffers : List Placement) : Prop :=
  ∀ buffer ∈ buffers, 0 ≤ buffer.address ∧ buffer.address + buffer.bytes ≤ 2 ^ 48

end AMDGPU.Shared
