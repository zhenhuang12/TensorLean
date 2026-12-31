import AMDGPU.Semantics.Float32

/-!
Expected results of the binary32 operations, written from IEEE 754 round-to-nearest-even without
the encoder. Each statement covers every pair or triple of register values: finite results,
overflow, infinities, NaN and the sign of zero have their own case.

The ISA leaves the payload of a NaN result to the hardware, so a NaN is specified as `Value.nan`
and never as bits.
-/

namespace AMDGPU.F32

open Spec.Numerics

/-- The exact result rounds to a finite value: it is below the largest finite value plus half a
spacing there. -/
def NoOverflow (exact : ℚ) : Prop := |exact| < FloatFormat.fp32.maxFinite + 2 ^ (103 : ℤ)

instance (exact : ℚ) : Decidable (NoOverflow exact) := by unfold NoOverflow; infer_instance

/-- An exact result after rounding. `zeroNegative` is the sign of an exact zero. A nonzero result
keeps its sign when it rounds to zero. -/
def rounded (exact : ℚ) (zeroNegative : Bool) : Value :=
  if exact = 0 then .finite zeroNegative 0
  else if NoOverflow exact then .finite (exact < 0) |FloatFormat.fp32.round exact|
  else .inf (exact < 0)

def addExpected : Value → Value → Value
  | .nan, _ | _, .nan => .nan
  | .inf a, .inf b => if a = b then .inf a else .nan
  | .inf a, .finite _ _ | .finite _ _, .inf a => .inf a
  | .finite a x, .finite b y => rounded (signed a x + signed b y) (a && b)

def mulExpected : Value → Value → Value
  | .nan, _ | _, .nan => .nan
  | .inf a, .inf b => .inf (a ^^ b)
  | .inf a, .finite b y | .finite b y, .inf a => if y = 0 then .nan else .inf (a ^^ b)
  | .finite a x, .finite b y => rounded (signed a x * signed b y) (a ^^ b)

/-- One rounding of the exact `a * b + c`. -/
def fmaExpected : Value → Value → Value → Value
  | .nan, _, _ | _, .nan, _ | _, _, .nan => .nan
  | .inf a, .inf b, c => infPlus (a ^^ b) c
  | .inf a, .finite b y, c | .finite b y, .inf a, c => if y = 0 then .nan else infPlus (a ^^ b) c
  | .finite _ _, .finite _ _, .inf c => .inf c
  | .finite a x, .finite b y, .finite c z =>
    rounded (signed a x * signed b y + signed c z) ((a ^^ b) && c)
where
  /-- An infinite product plus an addend. -/
  infPlus (product : Bool) : Value → Value
    | .nan => .nan
    | .inf c => if product = c then .inf c else .nan
    | .finite _ _ => .inf product

def AddExpected : Prop := ∀ target a b, decode (add target a b) = addExpected (decode a) (decode b)
def MulExpected : Prop := ∀ target a b, decode (mul target a b) = mulExpected (decode a) (decode b)
def FmaExpected : Prop :=
  ∀ target a b c, decode (fma target a b c) = fmaExpected (decode a) (decode b) (decode c)

/-- The number of a finite code. Infinities and NaN have none. -/
def number? (bits : Word) : Option ℚ :=
  match decode bits with
  | .finite negative magnitude => some (signed negative magnitude)
  | _ => none

/-- Without overflow the result is the exact one rounded once. -/
def FiniteResultsExpected : Prop :=
  ∀ (target : Target) (a b c : Word) (x y z : ℚ), number? a = some x → number? b = some y → number? c = some z →
    (NoOverflow (x + y) → number? (add target a b) = some (FloatFormat.fp32.round (x + y))) ∧
    (NoOverflow (x * y) → number? (mul target a b) = some (FloatFormat.fp32.round (x * y))) ∧
    (NoOverflow (x * y + z) → number? (fma target a b c) = some (FloatFormat.fp32.round (x * y + z)))

/-- Past the threshold the result is the infinity of the exact result's sign. -/
def OverflowExpected : Prop :=
  ∀ (target : Target) (a b c : Word) (x y z : ℚ), number? a = some x → number? b = some y → number? c = some z →
    (¬ NoOverflow (x + y) → decode (add target a b) = .inf (x + y < 0)) ∧
    (¬ NoOverflow (x * y) → decode (mul target a b) = .inf (x * y < 0)) ∧
    (¬ NoOverflow (x * y + z) → decode (fma target a b c) = .inf (x * y + z < 0))

/-- `NoOverflow` is exactly the condition for the rounded value to be a binary32 value. -/
def NoOverflowExpected : Prop :=
  ∀ exact : ℚ, NoOverflow exact ↔
    |FloatFormat.fp32.round exact| ≤ FloatFormat.fp32.maxFinite

/-- What a bf16 code stands for: sign, 8 exponent bits with bias 127, 7 fraction bits. -/
def decodeBf16 (bits : BitVec 16) : Value :=
  let negative := bits.getLsbD 15
  let exponent := (bits.extractLsb' 7 8).toNat
  let fraction := (bits.extractLsb' 0 7).toNat
  if exponent = 255 then if fraction = 0 then .inf negative else .nan
  else if exponent = 0 then .finite negative (fraction * (2 : ℚ) ^ (-133 : ℤ))
  else .finite negative ((fraction + 2 ^ 7) * (2 : ℚ) ^ ((exponent : ℤ) - 134))

/-- Both widenings of a register holding two bf16 codes: `v_lshlrev_b32 16` for the low code and
`v_and_b32 0xffff0000` for the high one. -/
def Bf16WidenExpected : Prop :=
  (∀ bits : BitVec 16, decode (bits.setWidth 32 <<< 16) = decodeBf16 bits) ∧
  (∀ pair : Word, decode (pair <<< 16) = decodeBf16 (pair.extractLsb' 0 16)) ∧
  (∀ pair : Word, decode (0xffff0000 &&& pair) = decodeBf16 (pair.extractLsb' 16 16))

end AMDGPU.F32
