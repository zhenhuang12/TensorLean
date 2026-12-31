import AMDGPU.Symbolic.ValueEval

/-!
Expected exact values of operations. On numbers they are the operations of real arithmetic, and a pair of
bf16 values keeps both exact values until it is taken apart.
-/

namespace AMDGPU.Symbolic.Contracts

/-- An operand with an exact binary32 value. -/
def number (bits : Word) (value : ℝ) : Word × ExactWord :=
  (bits, { ExactWord.ofBits bits with word := .finite value })

/-- Sums, products and conversions on numbers, without rounding. -/
def ExactArithmeticExpected : Prop := ∀ (target : AMDGPU.Target) (a b c : Word) (x y z : ℝ),
  LaneOp.exact (.fadd target) [number a x, number b y] = some (.finite (x + y)) ∧
  LaneOp.exact (.fmul target) [number a x, number b y] = some (.finite (x * y)) ∧
  LaneOp.exact (.ffma target) [number a x, number b y, number c z] = some (.finite (x * y + z)) ∧
  LaneOp.exact (.neg target) [number a x] = some (.finite (-x)) ∧
  LaneOp.exact (.fop2 target .ldexp) [number a x, number b y] = some (.finite (x * 2 ^ b.toInt)) ∧
  LaneOp.exact .clamp [number a x] = some (.finite (max 0 (min x 1))) ∧
  LaneOp.exact (.fop1 target .cvtF32I32) [number a x] = some (.finite a.toInt) ∧
  LaneOp.exact (.fop1 target .cvtF32U32) [number a x] = some (.finite a.toNat)

/-- The maximum and minimum of two numbers, unless an operand is a signaling NaN. -/
def ExactMaximumExpected : Prop := ∀ (target : AMDGPU.Target) (a b : Word) (x y : ℝ),
  F32.isSignaling a = false → F32.isSignaling b = false →
    LaneOp.exact (.fop2 target .max) [number a x, number b y] = some (.finite (max x y)) ∧
    LaneOp.exact (.fop2 target .min) [number a x, number b y] = some (.finite (min x y))

/-- The functions that the compiler builds from several instructions, with a natural logarithm. -/
def ExactFunctionsExpected : Prop := ∀ (target : AMDGPU.Target) (a b : Word) (x y : ℝ),
  LaneOp.exact (.math target .exp) [number a x] = some (.finite (Real.exp x)) ∧
  (0 < x → LaneOp.exact (.math target .log) [number a x] = some (.finite (Real.log x)) ∧
    LaneOp.exact (.math target .logAdd) [number a x, number b y] = some (.finite (Real.log x + y)) ∧
    LaneOp.exact (.math target .log2) [number a x] = some (.finite (Real.logb 2 x))) ∧
  (y ≠ 0 → LaneOp.exact (.math target .quotient) [number a x, number b y] = some (.finite (x / y)))

/-- The approximate instructions, read exactly. -/
def ExactInstructionsExpected : Prop := ∀ (target : AMDGPU.Target) (a : Word) (x : ℝ),
  LaneOp.exact (.approx target .exp) [number a x] = some (.finite (2 ^ x)) ∧
  (0 < x → LaneOp.exact (.approx target .log) [number a x] = some (.finite (Real.logb 2 x))) ∧
  (x ≠ 0 → LaneOp.exact (.approx target .rcp) [number a x] = some (.finite (1 / x))) ∧
  (0 ≤ x → LaneOp.exact (.approx target .sqrt) [number a x] = some (.finite (Real.sqrt x))) ∧
  (0 < x → LaneOp.exact (.approx target .rsq) [number a x] = some (.finite (1 / Real.sqrt x)))

/-- A packed pair of conversions holds the two exact values, and both ways to widen a half give its
value back. -/
def PackingExpected : Prop := ∀ (env : Env) (target : AMDGPU.Target) (a b sixteen mask : Reading)
    (lane : Fin 64), sixteen.bits lane = 16 → mask.bits lane = 0xffff0000 →
  let bits := (Op.lanes (.vop2 (.cvtPkBf16 target))).eval env [a.bits, b.bits]
  let packed : Reading := ⟨bits, (Op.lanes (.vop2 (.cvtPkBf16 target))).exact env [a, b]⟩
  (packed.exact lane).low = (a.exact lane).word ∧ (packed.exact lane).high = (b.exact lane).word ∧
  ((Op.lanes (.bin .shl)).exact env [packed, sixteen] lane).word = (a.exact lane).word ∧
  ((Op.lanes (.bin .and)).exact env [packed, mask] lane).word = (b.exact lane).word

/-- A matrix product is the sum of the products of its factors and the addend. -/
def ExactDotExpected : Prop := ∀ (pairs : List (ℝ × ℝ)) (addend : ℝ),
  Exact.dot (pairs.map fun pair => (.finite pair.1, .finite pair.2)) (.finite addend) =
    .finite ((pairs.map fun pair => pair.1 * pair.2).sum + addend)

end AMDGPU.Symbolic.Contracts
