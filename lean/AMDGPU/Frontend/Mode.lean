/-!
The `MODE` register (CDNA3 and CDNA4 ISA, section 6.4) at the start of a wave. The decoder and the launch
interface both use it, so that a program is decoded in the mode in which its descriptor starts it.
-/

namespace AMDGPU.Decode

/-- The `MODE` register: rounding in bits 0 to 3, denormals of binary32 in 4 and 5 and of the other formats in
6 and 7, `DX10_CLAMP` in 8, `IEEE` in 9 and `FP16_OVFL` in 23. -/
abbrev Mode := Nat

namespace Mode

/-- Denormals kept, rounding to nearest even, `DX10_CLAMP` and `IEEE`. -/
def standard : Mode := 0x3f0

/-- `COMPUTE_PGM_RSRC1` of a kernel descriptor (LLVM AMDGPU usage): `FLOAT_ROUND_MODE_32`, `_16_64`,
`FLOAT_DENORM_MODE_32` and `_16_64` from bit 12, `ENABLE_DX10_CLAMP` in 21, `ENABLE_IEEE_MODE` in 23 and
`FP16_OVFL` in 26. -/
def ofDescriptor (rsrc1 : Nat) : Mode :=
  let field (low width : Nat) : Nat := rsrc1 >>> low % 2 ^ width
  field 12 8 + 2 ^ 8 * field 21 1 + 2 ^ 9 * field 23 1 + 2 ^ 23 * field 26 1

end Mode

end AMDGPU.Decode
