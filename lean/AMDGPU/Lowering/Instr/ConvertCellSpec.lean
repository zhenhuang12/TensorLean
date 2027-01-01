import AMDGPU.Lowering.Instr.StraightSpec

/-!
`cvt` between all integer types of PTX, from and to registers that may be wider than the types. PTX takes the low bits of the source
register, reads them by the source type, reduces the integer to the width of the result type, and extends it by that type to the
register. `tests/amdgpu/PtxFloat.lean` compares this with PTX.
-/

namespace AMDGPU.Lowering.Rows

inductive IntegerWidth | w8 | w16 | w32 | w64 | w128
  deriving DecidableEq, Repr

def IntegerWidth.bits : IntegerWidth → Nat | .w8 => 8 | .w16 => 16 | .w32 => 32 | .w64 => 64 | .w128 => 128

/-- VGPRs of a register. -/
def IntegerWidth.regs : IntegerWidth → Nat | .w8 | .w16 | .w32 => 1 | .w64 => 2 | .w128 => 4

structure IntegerKind where
  signed : Bool
  width : IntegerWidth
  deriving DecidableEq, Repr

/-- The integer that the low bits of `value` are. -/
def IntegerKind.read (kind : IntegerKind) (value : ℤ) : ℤ :=
  let low := value % 2 ^ kind.width.bits
  if kind.signed ∧ 2 ^ (kind.width.bits - 1) ≤ low then low - 2 ^ kind.width.bits else low

/-- The unsigned value of consecutive words, the low one first. -/
def joinWords (words : List Nat) : ℤ := words.foldr (fun word rest => word + 2 ^ 32 * rest) 0

/-- The low words of an integer in two's complement. -/
def splitWords (count : Nat) (z : ℤ) : List Nat := (List.range count).map fun k => (z / 2 ^ (32 * k) % 2 ^ 32).toNat

/-- Word `k` of a value of `kind` that is extended to more words. `word` gives its words, and `top` the last one after extension. -/
def extendStep (kind : IntegerKind) (word : Nat → Arg) (top : Arg) (k : Nat) : Step :=
  if 32 * k < kind.width.bits then
    match kind.width with
    | .w8 => if kind.signed then .op3 .bfeI32 (word k) (.lit 0) (.lit 8) else .op2 .and (.lit 0xff) (word k)
    | .w16 => if kind.signed then .op3 .bfeI32 (word k) (.lit 0) (.lit 16) else .op2 .and (.lit 0xffff) (word k)
    | _ => .op1 .mov (word k)
  else if kind.signed then .op2 .ashrrev (.lit 31) top else .op1 .mov (.lit 0)

/-- The source is extended by its type to the `count` words of the result, and its low bits again by the type of the result. -/
def convertCell (source result : IntegerKind) (count : Nat) : Code where
  steps := (List.range count).map (extendStep source .src (.tmp (source.width.regs - 1))) ++
    (List.range count).map (extendStep result .tmp (.tmp (count + result.width.regs - 1)))
  words := (List.range count).map fun k => .tmp (count + k)

/-- All words of the destination, in every active lane. Inactive lanes keep them. The operand may be the destination. -/
def ConvertCellExpected : Prop :=
  ∀ (source result : IntegerKind) (held target : IntegerWidth), source.width.bits ≤ held.bits → result.width.bits ≤ target.bits →
    Implements (convertCell source result target.regs) (List.replicate held.regs .w32) 0 (List.replicate target.regs .w32) fun words _ =>
      some (splitWords target.regs (result.read (source.read (joinWords words))), [])

end AMDGPU.Lowering.Rows
