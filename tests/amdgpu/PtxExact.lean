import AMDGPU.Lowering.Instr.ExactValue
import AMDGPU.Lowering.Instr.FloatRowsSpec
import PtxSem.Semantics.WarpStep

/-!
Results of PTX float instructions that no code of their format has, and what later instructions make of them. Each theorem gives the
value of `PtxSem` for the exact number and that of the AMDGPU semantics for the code of the rounded one. They are the examples of
`docs/amdgpu/differences/exact-values.md`.
-/

open PtxSem.Semantics (ExtReal Val FP.add FP.bin FP.clampFinite FP.elem FP.fma FP.ofVal FP.setp FP.toBits FP.toInt)

namespace AMDGPU.Lowering.Rows.PtxExact

def line (x : ℚ) : ExtReal ℚ := (x : ExtReal ℚ)

/-- `1 * 1 + 2⁻²⁴`, which rounds to 1. -/
def sum : ExtReal ℚ := line (1 + 1 / 2 ^ 24)

/-- The middle of 2 and the `f32` number below it, which rounds to 2. -/
def belowTwo : ExtReal ℚ := line (2 - 1 / 2 ^ 24)

/-- A quarter of the smallest `f32` number, which rounds to 0. -/
def tiny : ExtReal ℚ := line (1 / 2 ^ 151)

theorem sum_rounds : FP.fma (line 1) (line 1) (line (1 / 2 ^ 24)) = some sum ∧ FP.toBits .fp32 sum = none ∧
    F32.addValue (F32.exactMul (F32.decode 0x3f800000) (F32.decode 0x3f800000)) (F32.decode 0x33800000) = 0x3f800000 := by
  decide +kernel

/-- `fsetp`. -/
theorem compare_differs : FP.setp .gt false .f32 false (.num .fp32 sum) (.num .fp32 (line 1)) = some true ∧
    FloatCompare.gt.result false 0x3f800000 0x3f800000 = false := by
  decide +kernel

/-- `fmax3`. -/
theorem largest_differs : (FP.bin .max sum (line 1)).bind (FP.bin .max · (line 0)) = some sum ∧
    F32.max3 .gfx950 0x3f800000 0x3f800000 0 = 0x3f800000 ∧ F32.max3 .gfx942 0x3f800000 0x3f800000 0 = 0x3f800000 := by
  decide +kernel

/-- `cvt` to an integer, upwards. -/
theorem integer_differs : FP.toInt .rp false .w32 sum = 2 ∧ FP.toInt .rp false .w32 (line 1) = 1 := by
  decide +kernel

/-- `cvtToF8x2` and then `cvtFromF8x2`: `17 / 16` as `e4m3` and `9 / 8` as `e5m2` stay in PTX and have the code of 1 in a register. -/
theorem bytes_differ : FP.ofVal .e4m3fn (.num .e4m3fn (FP.clampFinite .e4m3fn (line (17 / 16)))) = some (line (17 / 16)) ∧
    FP.ofVal .e4m3fn (.int 0x38) = some (line 1) ∧ Spec.Numerics.FloatFormat.e4m3fn.round (17 / 16 : ℚ) = 1 ∧
    FP.ofVal .e5m2 (.num .e5m2 (FP.clampFinite .e5m2 (line (9 / 8)))) = some (line (9 / 8)) ∧
    FP.ofVal .e5m2 (.int 0x3c) = some (line 1) ∧ Spec.Numerics.FloatFormat.e5m2.round (9 / 8 : ℚ) = 1 := by
  decide +kernel

/-- Two additions in a row: `1 + 2⁻²⁴ - 1` is `2⁻²⁴` in PTX. The register holds 1 after the first one, so the second gives 0, although
`2⁻²⁴` has a code. -/
theorem sums_differ : (FP.add (line 1) (line (1 / 2 ^ 24))).bind (FP.add · (line (-1))) = some (line (1 / 2 ^ 24)) ∧
    F32.addValue (F32.decode (F32.addValue (F32.decode 0x3f800000) (F32.decode 0x33800000))) (F32.decode 0xbf800000) = 0 := by
  decide +kernel

/-- `setp` on the bits of a float: an exact number above 0 is not 0 in PTX, and its code is. -/
theorem bits_differ : PtxSem.Semantics.floatCodeCmp .eq ⟨.b, .w32⟩ (.num .fp32 tiny) (.int 0) = some false ∧
    Spec.Numerics.FloatFormat.fp32.round (1 / 2 ^ 151 : ℚ) = 0 := by
  decide +kernel

/-- `setp`, `bfe`, `shr` and `and` on the exponent of a number that rounds to the next power of two. PTX reads that of 1, whose field
is 127, and the code `0x40000000` has 128. -/
theorem exponent_differs : Spec.Numerics.FloatFormat.fp32.round (2 - 1 / 2 ^ 24 : ℚ) = 2 ∧ F32.order (F32.decode 0x40000000) = some (Line.number 2) ∧
    PtxSem.Semantics.floatCodeCmp .ge ⟨.u, .w32⟩ (.num .fp32 belowTwo) (.int 0x40000000) = some false ∧
    (PtxSem.Semantics.floatBfe ⟨.u, .w32⟩ (.num .fp32 belowTwo) 23 8).bind (·.bits? .w32) = some 127 ∧
    (PtxSem.Semantics.floatShr false .w32 (.num .fp32 belowTwo) 23).bind (·.bits? .w32) = some 127 ∧
    PtxSem.Semantics.signExpBits .fp32 (2 - 1 / 2 ^ 24 : ℚ) = 0x3f800000 ∧
    PtxSem.Semantics.bfe ⟨.u, .w32⟩ 0x40000000 23 8 = 128 := by
  decide +kernel

/-- `-1 * 0 + -0` is 0 in PTX, with the bits of +0, and -0 in a register. -/
theorem zero_differs : FP.fma (line (-1)) (line 0) (line 0) = some (line 0) ∧ FP.toBits .fp32 (line 0) = some 0 ∧
    F32.addValue (F32.exactMul (F32.decode 0xbf800000) (F32.decode 0)) (F32.decode 0x80000000) = 0x80000000 := by
  decide +kernel

end AMDGPU.Lowering.Rows.PtxExact

#print axioms AMDGPU.Lowering.Rows.PtxExact.sum_rounds
#print axioms AMDGPU.Lowering.Rows.PtxExact.compare_differs
#print axioms AMDGPU.Lowering.Rows.PtxExact.largest_differs
#print axioms AMDGPU.Lowering.Rows.PtxExact.integer_differs
#print axioms AMDGPU.Lowering.Rows.PtxExact.bytes_differ
#print axioms AMDGPU.Lowering.Rows.PtxExact.sums_differ
#print axioms AMDGPU.Lowering.Rows.PtxExact.bits_differ
#print axioms AMDGPU.Lowering.Rows.PtxExact.exponent_differs
#print axioms AMDGPU.Lowering.Rows.PtxExact.zero_differs
