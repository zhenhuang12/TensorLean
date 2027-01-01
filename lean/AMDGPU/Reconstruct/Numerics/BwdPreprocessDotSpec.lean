import AMDGPU.Frontend.DecodeMode
import AMDGPU.Reconstruct.Numerics.DotProductSpec
import Spec.Numerics.InputRange
import Mathlib.Algebra.BigOperators.Fin

/-!
The 128-term dot products of AITER's gfx950 `_bwd_preprocess` (code object capture `9367e91f…`),
code offsets `0x1A5C` to `0x1C0C`.

Each row of 16 lanes computes two sums over its lanes and 8 bf16 products per lane. `v[2:5]` and
`v[6:9]` hold the operands of the first, `v[10:13]` and `v[14:17]` those of the second. The
results are in `v2` and `v3` of every lane of the row.

The statements are about register effects, from a state in which the loads into `v2` to `v17` are
complete. That the `s_waitcnt` instructions in the block establish this belongs to the machine.
-/

namespace AMDGPU.Reconstruct.Numerics.BwdPreprocess

open Spec.Numerics

def words : List Nat := [
  0x262604ff, 0xffff0000, 0x24240490, 0xbf8c0f72, 0x262a0cff, 0xffff0000, 0x24280c90, 0x262e06ff,
  0xffff0000, 0x242c0690, 0x26060eff, 0xffff0000, 0x24040e90, 0x260e08ff, 0xffff0000, 0x240c0890,
  0x26360aff, 0xffff0000, 0x24340a90, 0x260a12ff, 0xffff0000, 0x24081290, 0x263210ff, 0xffff0000,
  0x24301090, 0xd3b14002, 0x18020516, 0xd3b14004, 0x1802091a, 0xbf8c0f71, 0x261214ff, 0xffff0000,
  0x24101490, 0xbf8c0f70, 0x262e1cff, 0xffff0000, 0x242c1c90, 0x263616ff, 0xffff0000, 0x24341690,
  0x26161eff, 0xffff0000, 0x24141e90, 0x261e18ff, 0xffff0000, 0x241c1890, 0x263a1aff, 0xffff0000,
  0x24381a90, 0x261a22ff, 0xffff0000, 0x24182290, 0xd3b1400a, 0x1802151a, 0x263620ff, 0xffff0000,
  0x24342090, 0xd3b1400c, 0x1802191c, 0xd3b04002, 0x1c0a2912, 0xd3b04004, 0x1c123106, 0xd3b04006,
  0x1c32350e, 0xd3b24002, 0x18020902, 0xd3b04004, 0x1c2a2d08, 0xbf800000, 0xd3b24004, 0x18020d04,
  0x7e0c0302, 0x7e0e0304, 0x7e080303, 0xd3b24002, 0x18020906, 0xbf800001, 0x7e0802fa, 0xff092802,
  0x7e0a02fa, 0xff092803, 0xd3b24002, 0x18020902, 0xbf800001, 0x7e0802fa, 0xff094102, 0x7e0a02fa,
  0xff094103, 0xbf800000, 0x7e0802fa, 0xff081b04, 0x7e0a02fa, 0xff081b05, 0xd3b24002, 0x18020902,
  0xbf800001, 0x7e0802fa, 0xff084e02, 0x7e0a02fa, 0xff084e03, 0xd3b24002, 0x18020902, 0xbf800001,
  0x7e0802fa, 0xff08b102, 0x7e0a02fa, 0xff08b103, 0xd3b24002, 0x18020902]

/-- The block, decoded from its words. An undecodable word gives no instructions. -/
def code : List Instr :=
  match Decode.codeInMode .gfx950 .standard words with
  | .ok entries => entries.filterMap fun entry => entry.map Prod.fst
  | .error _ => []

/-- Register effects of straight-line code. Waits have none. Anything else is refused. -/
def run : List Instr → Regs → Option Regs
  | [], regs => some regs
  | instr :: rest, regs =>
    match instr.effect regs 0 with
    | .regs writes _ => run rest (regs.setAll writes)
    | .wait _ _ => run rest regs
    | _ => none

/-- Every word of the block decodes, and the block runs without memory or control effects. -/
def CodeExpected : Prop :=
  (Decode.codeInMode .gfx950 .standard words).toOption.isSome ∧ code.length = 69 ∧ ∀ regs, (run code regs).isSome

def lane (row : Fin 4) (column : Fin 16) : Fin 64 := ⟨16 * row + column, by omega⟩

/-- A bf16 element of a register pair of the block: the low or high half of a word. -/
def half (high : Bool) (word : Word) : BitVec 16 :=
  if high then word.extractLsb' 16 16 else word.extractLsb' 0 16

/-- The number of a finite bf16 code. -/
def bf16Number? (bits : BitVec 16) : Option ℚ :=
  match F32.decodeBf16 bits with
  | .finite negative magnitude => some (F32.signed negative magnitude)
  | _ => none

/-- The operands of the sum whose first register is `base`: 2 for `v2`, 10 for `v3`. -/
structure Inputs (regs : Regs) (base : VReg) (row : Fin 4) where
  left : Fin 16 → Fin 4 → Bool → ℚ
  right : Fin 16 → Fin 4 → Bool → ℚ
  left_eq : ∀ column (k : Fin 4) high,
    bf16Number? (half high (regs.vgpr (base + k.val))[lane row column]) = some (left column k high)
  right_eq : ∀ column (k : Fin 4) high,
    bf16Number? (half high (regs.vgpr (base + 4 + k.val))[lane row column]) =
      some (right column k high)

namespace Inputs

variable {regs : Regs} {base : VReg} {row : Fin 4} (inputs : Inputs regs base row)

/-- The dot product the block is to compute. -/
def dot : ℚ := ∑ column, ∑ k, ∑ high, inputs.left column k high * inputs.right column k high

def magnitude : ℚ :=
  ∑ column, ∑ k, ∑ high, |inputs.left column k high * inputs.right column k high|

end Inputs

/-- The register that receives the sum of the operands at `base`. -/
def resultReg (second : Bool) : VReg := if second then 3 else 2
def operandBase (second : Bool) : VReg := if second then 10 else 2

/-- Eight roundings lie between a product and the result. -/
def growth : ℚ := (1 + unit32) ^ 8

/-- For finite operands and no overflow of the products' magnitudes, both results in every lane of
a fully active row are within the forward bound of the exact dot product. -/
def DotErrorExpected : Prop :=
  ∀ (regs after : Regs) (row : Fin 4), (∀ column, regs.exec[lane row column] = true) →
    run code regs = some after → ∀ (second : Bool) (inputs : Inputs regs (operandBase second) row),
    F32.NoOverflow (growth * inputs.magnitude + growth * 128 * eta32) → ∀ column, ∃ result,
      F32.number? (after.vgpr (resultReg second))[lane row column] = some result ∧
      |result - inputs.dot| ≤ (growth - 1) * inputs.magnitude + growth * 128 * eta32

/-- The bound the PTX certificate of `flash_bwd_dot_do_o_kernel` (`d091f5de45`, estimate `d_20`)
proves for the same 128-term dot product before its scaling by 1. -/
def ptxRelative : ℚ := 2 ^ (-24 : ℤ)
def ptxAbsolute : ℚ := 415615562809387 * 2 ^ (-57 : ℤ)

/-- With operands within the specification's input range the results are finite and the error is at
most `9/4000`, without a relative term. -/
def SpecRangeErrorExpected : Prop :=
  ∀ (regs after : Regs) (row : Fin 4), (∀ column, regs.exec[lane row column] = true) →
    run code regs = some after → ∀ (second : Bool) (inputs : Inputs regs (operandBase second) row),
    (∀ column k high, |inputs.left column k high| ≤ sigmaRange ∧
      |inputs.right column k high| ≤ sigmaRange) → ∀ column, ∃ result,
      F32.number? (after.vgpr (resultReg second))[lane row column] = some result ∧
      |result - inputs.dot| ≤ 9 / 4000

/-- That bound is stronger than the PTX one at every exact value. -/
def StrongerThanPtxExpected : Prop :=
  ∀ exact : ℚ, 9 / 4000 < ptxRelative * |exact| + ptxAbsolute

end AMDGPU.Reconstruct.Numerics.BwdPreprocess
