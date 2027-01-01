import AMDGPU.Semantics.Float64Value
import AMDGPU.Target

/-!
Results the ISA manuals leave open. `device` is opaque, so nothing can be proved about these
values without a hypothesis that states what is assumed. `AMDGPU.Semantics.Accuracy` defines the
hypotheses. The targets have separate values, because nothing says that they agree.
-/

namespace AMDGPU

abbrev Half := BitVec 16

/-- The 8-bit formats of matrix products. Their encodings differ between the targets. -/
inductive Fp8Kind | fp8 | bf8
  deriving DecidableEq, Repr

/-- The formats of the factors of a matrix product. `f32Flush` are binary32 factors in a mode that flushes
their denormals. -/
inductive MatrixFormat | f32 | f32Flush | f16 | bf16 | fp8 (a b : Fp8Kind) | i8
  deriving DecidableEq, Repr

/-- One element of a product of signed bytes, added to a 32-bit integer. The carry out is dropped (section 7.1.2
of the CDNA4 manual). -/
def byteDot (pairs : List (Word × Word)) (addend : Word) : Word :=
  pairs.foldl (fun sum pair => sum + (pair.1.setWidth 8).signExtend 32 * (pair.2.setWidth 8).signExtend 32) addend

/-- The operations whose NaN results `Device.nan` chooses. -/
inductive FloatOp
  | add | mul | fma | negate | max | min | max3 | ldexp | divScale | divFmas (scale : Bool) | divFixup
  | floor | ceil | trunc | rndne | cvtF32F16 | cvtF32Bf16 | cvtF32F64 | cvtF32Fp8 | dsAdd | subrev | maximum3
  deriving DecidableEq, Repr

/-- Binary16 operations. -/
inductive F16Op | add | mul | fma | min | max
  deriving DecidableEq, Repr

/-- Whether a binary16 code is a NaN. -/
def Half.isNaN16 (bits : Half) : Bool := decide (0x7c00 < (bits &&& 0x7fff).toNat)

structure Device where
  /-- The NaN that an operation returns for its operands, where its result is a NaN. -/
  nan : FloatOp → List Word → {bits : Word // F32.decode bits = .nan}
  /-- The BF16 code that `V_CVT_PK_BF16_F32` returns for a NaN. -/
  nanBf16 : Word → {bits : Half // F32.decode (bits ++ (0 : Half)) = .nan}
  /-- The binary16 code that `V_CVT_F16_F32` returns for a NaN. -/
  nanF16 : Word → {bits : Half // Half.isNaN16 bits}
  /-- What `V_PACK_B32_F16` returns for a signaling NaN. The manual copies the operand, gfx942 makes it quiet. -/
  nanPack : Half → {bits : Half // Half.isNaN16 bits}
  /-- The NaN of a binary16 operation. -/
  nanHalf : F16Op → List Half → {bits : Half // Half.isNaN16 bits}
  /-- The upper half of the register after `V_ADD_F16` and the other binary16 operations with two operands, given
  that half before. The manual does not mention it. -/
  f16Other : Half → Half
  /-- The NaN of a binary64 operation, and of a conversion to binary32. -/
  nan64 : F64Op → List Double → {bits : Double // F64.decode bits = .nan}
  nan64To32 : Double → {bits : Word // F32.decode bits = .nan}
  /-- `V_RCP_F64`, documented as accurate to 2^29 ULP, and `V_DIV_SCALE_F64`, `V_DIV_FMAS_F64` and
  `V_DIV_FIXUP_F64` beyond ordinary operands, where their pseudocode has the gaps of the binary32 one. -/
  recip64 : Double → Double
  /-- `V_SQRT_F64` and `V_RSQ_F64`, documented as accurate to 2^29 ULP. -/
  squareRoot64 : Double → Double
  reciprocalSquareRoot64 : Double → Double
  division64 : F64Op → List Double → Double × Bool
  /-- `V_EXP_F32`, `V_LOG_F32`, `V_RCP_F32`, `V_SQRT_F32` and `V_RSQ_F32`, documented as 1 ULP with denormals flushed. -/
  exp2 : Word → Word
  log2 : Word → Word
  recip : Word → Word
  squareRoot : Word → Word
  reciprocalSquareRoot : Word → Word
  /-- `V_RCP_IFLAG_F32`, for integer division. The manual gives no accuracy. -/
  recipInteger : Word → Word
  /-- The upper half of the register that `V_BITOP3_B16` writes. The manual only describes the lower one. -/
  bitop3Other : Word → Word → Word → Half
  /-- `V_DIV_SCALE_F32` of a value, denominator and numerator where the pseudocode is unclear or a
  device does something else. -/
  divScale : Word → Word → Word → Word × Bool
  /-- `V_DIV_FMAS_F32` with `VCC` set, or with a denormal sum, which the manual allows to be flushed.
  The manual scales by 2^32. Both devices scale the exact sum by 2^64 or 2^-64 and round once. -/
  divFmas : (scale : Bool) → Word → Word → Word → Word
  /-- `UNDERFLOW_F32` of `V_DIV_FIXUP_F32`, which the manual does not define. -/
  divUnderflow : (negative : Bool) → Word
  /-- `V_DIV_FIXUP_F32` of a NaN and an ordinary denominator and numerator. The pseudocode keeps the
  NaN, both devices return an infinity. -/
  divFixupNaN : Word → Word → Word → Word
  /-- Whether an operation whose binary32 denormals are flushed returns zero although the result with denormals
  is the smallest normal number. The manual does not say on which side of rounding it tests. Both devices
  return zero if rounding to 24 bits with an unbounded exponent stays below that number. -/
  tiny : FloatOp → List Word → Bool
  /-- `V_DIV_SCALE_F32`, `V_DIV_FMAS_F32` and `V_DIV_FIXUP_F32` with binary32 denormals flushed, where an
  operand or the result is denormal. -/
  divFlushed : FloatOp → List Word → Word × Bool
  /-- One element of a BF16 matrix product: the factor pairs in order of `k`, and the addend. The
  manual promises fused multiply-add, but not the order in which the matrix core adds. -/
  dot : List (Half × Half) → Word → Word
  /-- The same for the formats of `Instr.matrix`, on codes extended with zeros. -/
  matrix : MatrixFormat → List (Word × Word) → Word → Word
  /-- Integer products are exact and do not depend on `MODE` (CDNA3 section 7.3, CDNA4 section 7.4). -/
  matrixBytes : matrix .i8 = byteDot
  /-- The same with `FP16_OVFL` set, which replaces infinities that result from overflow. The manual does not say
  what happens to one that comes from an operand, or after which additions the test is made. -/
  clampedMatrix : MatrixFormat → List (Word × Word) → Word → Word
  /-- An element of a product with block scales: the factor pairs, the two scales of every 32 pairs, and the
  addend. `clamp` is `FP16_OVFL`. -/
  scaledMatrix : (clamp : Bool) → MatrixFormat → List (Word × Word) → List (Word × Word) → Word → Word
  /-- What `V_CVT_PK_BF16_F32` returns with `FP16_OVFL` set for a number that rounds beyond the finite range. The
  manual names only FP16. gfx950 returns the largest finite value. -/
  bf16Overflow : (negative : Bool) → Half
  /-- Whether gfx950 returns the negative NaN of FP8 for a binary32 operand. -/
  fp8NanNegative : Word → Bool
  /-- Whether gfx950 returns the negative NaN of BF8 for a binary32 operand, and the bits of its fraction. -/
  bf8NaN : Word → {code : BitVec 8 // 0x7c < (code &&& 0x7f).toNat}
  /-- `V_CVT_PK_FP8_F32` of an infinity with `FP16_OVFL` set. Table 33 of the CDNA4 manual asks for the largest
  finite value. Both devices return a NaN. -/
  fp8Infinity : (negative : Bool) → BitVec 8
  /-- The same for `V_CVT_PK_BF8_F32`. -/
  bf8Infinity : (negative : Bool) → BitVec 8
  /-- The lane and 16-bit item that `DS_READ_B64_TR_B16` moves to an item of a lane. The manual only
  says that the data is transposed. -/
  transpose16 : Fin 64 → Fin 4 → Fin 64 × Fin 4
  /-- The same for the bytes of `DS_READ_B64_TR_B8`. -/
  transpose8 : Fin 64 → Fin 8 → Fin 64 × Fin 8
  /-- What a D16 load leaves in the other half of its register, given that half before the load. The
  manual says that it is preserved. LLVM does not rely on that when SRAM ECC is on, and both devices then
  clear it. -/
  d16Other : Half → Half
  /-- `ADD_F32` as an atomic operation outside LDS. Section 10.3.1 says that it flushes denormals, but
  not whether that covers operands and what sign remains. Both devices keep denormals. -/
  atomicAdd : Word → Word → Word
  /-- One half of `BUFFER_ATOMIC_PK_ADD_BF16`. The manual gives neither the rounding nor the denormals. -/
  atomicAddBf16 : Half → Half → Half
  /-- Whether the range check of a raw buffer adds the scalar offset. The formula in section 9.1.5.1 leaves it
  out, both devices add it. -/
  scalarOffsetChecked : Bool
  /-- `SCC` after `S_MAX_I32` or `S_MAX_U32` of equal operands. The manual sets it, both devices clear it. -/
  maxTie : Bool
  /-- The upper halves of the addresses in the shared and the private aperture of flat memory. -/
  sharedBase : Word
  privateBase : Word

instance : Inhabited Device where
  default :=
    { nan := fun _ _ => ⟨F32.canonicalNaN, by simp [F32.decode, F32.canonicalNaN]⟩
      nanBf16 := fun _ => ⟨0x7fc0, by simp [F32.decode]⟩
      nanF16 := fun _ => ⟨0x7e00, by decide⟩
      nanPack := fun _ => ⟨0x7e00, by decide⟩
      nanHalf := fun _ _ => ⟨0x7e00, by decide⟩, f16Other := id
      bf8NaN := fun _ => ⟨0x7e, by decide⟩, bf8Infinity := fun _ => 0
      exp2 := id, log2 := id, recip := id, squareRoot := id, reciprocalSquareRoot := id
      recipInteger := id, bitop3Other := fun _ _ _ => 0, divScale := fun value _ _ => (value, false)
      divFmas := fun _ value _ _ => value, divUnderflow := fun _ => 0
      nan64 := fun _ _ => ⟨F64.canonicalNaN, by simp [F64.decode, F64.exponent, F64.canonicalNaN]⟩
      nan64To32 := fun _ => ⟨F32.canonicalNaN, by simp [F32.decode, F32.canonicalNaN]⟩
      recip64 := id, squareRoot64 := id, reciprocalSquareRoot64 := id
      division64 := fun _ _ => (0, false)
      divFixupNaN := fun value _ _ => value, tiny := fun _ _ => false, divFlushed := fun _ _ => (0, false)
      dot := fun _ addend => addend, matrix := fun format => match format with | .i8 => byteDot | _ => fun _ addend => addend
      matrixBytes := rfl, clampedMatrix := fun _ _ addend => addend, scaledMatrix := fun _ _ _ _ addend => addend
      bf16Overflow := fun negative => if negative then 0xff7f else 0x7f7f, fp8NanNegative := fun _ => false, fp8Infinity := fun _ => 0
      transpose16 := fun lane item => (lane, item), transpose8 := fun lane item => (lane, item)
      d16Other := id, atomicAdd := fun _ data => data, atomicAddBf16 := fun _ data => data, scalarOffsetChecked := true, maxTie := false, sharedBase := 1, privateBase := 2 }

opaque device : Target → Device

end AMDGPU
