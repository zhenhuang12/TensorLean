import AMDGPU.Lowering.Instr.HalfOrderSpec

/-!
`min.xorsign.abs`: the smaller magnitude, with the product of the signs. The sequences select one of the two codes and
replace its sign bit, so nothing is rounded.
-/

namespace AMDGPU.Lowering.Rows

open F32 (order decode)

def signOf : Value → Bool
  | .nan => false
  | .inf negative | .finite negative _ => negative

/-- `value` is `min.xorsign.abs` of `a` and `b`. PTX leaves a NaN undefined. -/
def SmallerMagnitude (a b value : Value) : Prop :=
  ∀ p q, order (magnitudeValue a) = some p → order (magnitudeValue b) = some q →
    order (magnitudeValue value) = some (p ⊓ q) ∧ signOf value = (signOf a ^^ signOf b)

/-- The bits of `magnitude` outside `sign`, and the sign bits of `a` and `b` combined. -/
def withSign {width : Nat} (sign magnitude a b : BitVec width) : BitVec width :=
  ~~~sign &&& magnitude ||| sign &&& (a ^^^ b)

/-- `.f32`. -/
def smallerMagnitude : Code :=
  { steps := [.op2 .and (.lit 0x7fffffff) (.src 0), .op2 .and (.lit 0x7fffffff) (.src 1), .cmp .gtF32 (.tmp 0) (.tmp 1),
      .select (.src 0) (.src 1) (.tmp 0), .op2 .xor (.src 0) (.src 1), .op3 .bfi (.lit 0x7fffffff) (.tmp 2) (.tmp 3)]
    words := [.tmp 4] }

def SmallerMagnitudeExpected : Prop :=
  ∃ result : Word → Word → Word,
    Implements smallerMagnitude [.w32, .w32] 0 [.w32] (fun operands _ =>
      some ([(result (BitVec.ofNat 32 (operands.getD 0 0)) (BitVec.ofNat 32 (operands.getD 1 0))).toNat], [])) ∧
    ∀ a b, SmallerMagnitude (decode a) (decode b) (decode (result a b))

/-- The code with the smaller magnitude, for the widened numbers `x` and `y`. Its result is the third word. -/
def smallerSteps (x y : Arg) (word mask : Nat) : List Step :=
  [.op2 .and (.lit 0x7fffffff) x, .op2 .and (.lit 0x7fffffff) y, .cmp .gtF32 (.tmp word) (.tmp (word + 1)),
    .select (.src 0) (.src 1) (.tmp mask)]

def smallerHalf : Code :=
  { steps := smallerSteps (.src 2) (.src 3) 0 0 ++
      [.op2 .xor (.src 0) (.src 1), .op3 .bfi (.lit 0x7fff7fff) (.tmp 2) (.tmp 3)]
    words := [.tmp 4] }

def smallerHalves : Code :=
  { steps := smallerSteps (.src 2) (.src 3) 0 0 ++ (smallerSteps (.src 4) (.src 5) 3 1 ++
      [.op3 .bfi (.lit 0xffff) (.tmp 2) (.tmp 5), .op2 .xor (.src 0) (.src 1), .op3 .bfi (.lit 0x7fff7fff) (.tmp 6) (.tmp 7)])
    words := [.tmp 8] }

/-- `.f16` and `.bf16`, and both halves of `.f16x2` and `.bf16x2`. -/
def SmallerHalfExpected : Prop :=
  ∀ element : Element, element = .f16 ∨ element = .bf16 → ∃ result : Word → Word → Bool → Half,
    HalfImplements element smallerHalf [.w16] (fun a b => ([(result a b false).toNat], [])) ∧
    HalfImplements element smallerHalves [.w32] (fun a b => ([(result a b true ++ result a b false : Word).toNat], [])) ∧
    ∀ a b high, SmallerMagnitude (halfValue element a high) (halfValue element b high) (element.value ((0 : Half) ++ result a b high) 0)

/-- `.f64`. The magnitudes compare as integers. -/
def smallerDouble : Code :=
  { steps := [.op2 .and (.lit 0x7fffffff) (.src 1), .op2 .and (.lit 0x7fffffff) (.src 3), .carry true (.src 2) (.src 0) none,
      .carry true (.tmp 1) (.tmp 0) (some (.tmp 0)), .select (.src 0) (.src 2) (.tmp 1), .select (.src 1) (.src 3) (.tmp 1),
      .op2 .xor (.src 1) (.src 3), .op3 .bfi (.lit 0x7fffffff) (.tmp 5) (.tmp 6)]
    words := [.tmp 4, .tmp 7] }

def SmallerDoubleExpected : Prop :=
  ∃ result : Double → Double → Double,
    Implements smallerDouble [.w64, .w64] 0 [.w64] (fun operands _ =>
      some ([(result (BitVec.ofNat 64 (operands.getD 0 0)) (BitVec.ofNat 64 (operands.getD 1 0))).toNat], [])) ∧
    ∀ a b, SmallerMagnitude (F64.decode a) (F64.decode b) (F64.decode (result a b))

end AMDGPU.Lowering.Rows
