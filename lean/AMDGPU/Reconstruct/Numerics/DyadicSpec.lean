import AMDGPU.Reconstruct.Numerics.StandardModelSpec

/-!
Dyadic rationals `m * 2 ^ e` for error certificates. Every operation and comparison is integer
arithmetic, so the kernel evaluates a check by reduction. The expected statements give each
operation its meaning in an ordered field and connect the numbers to register bits.
-/

namespace AMDGPU.Reconstruct.Numerics

open Spec.Numerics

/-- Exact dyadic rational representing `m * 2^e`. -/
structure Dy where
  m : Int
  e : Int
  deriving DecidableEq, Repr, Inhabited

namespace Dy

/-- Constant zero (`0 * 2^0`). -/
def zero : Dy := ⟨0, 0⟩

/-- Constant one (`1 * 2^0`). -/
def one : Dy := ⟨1, 0⟩

/-- Power of two (`1 * 2^k`). -/
def pow2 (k : Int) : Dy := ⟨1, k⟩

/-- Integer as a dyadic (`n * 2^0`). -/
def ofInt (n : Int) : Dy := ⟨n, 0⟩

/-- Negation (`(-m) * 2^e`). -/
def neg (d : Dy) : Dy := ⟨-d.m, d.e⟩

/-- Absolute value (`|m| * 2^e`). -/
def abs (d : Dy) : Dy := ⟨(d.m.natAbs : Int), d.e⟩

/-- Exact product (`(m₁ * m₂) * 2^(e₁ + e₂)`). -/
def mul (a b : Dy) : Dy :=
  if a.m == 0 || b.m == 0 then zero else ⟨a.m * b.m, a.e + b.e⟩

/-- Exact sum, aligning to `min a.e b.e`. -/
def add (a b : Dy) : Dy :=
  if a.m == 0 then b
  else if b.m == 0 then a
  else if a.e ≤ b.e then
    ⟨a.m + b.m * ((2 : Nat) ^ (b.e - a.e).toNat : Int), a.e⟩
  else
    ⟨a.m * ((2 : Nat) ^ (a.e - b.e).toNat : Int) + b.m, b.e⟩

/-- Exact difference. -/
def sub (a b : Dy) : Dy := a.add b.neg

/-- Exact `≤` comparison. -/
def le (a b : Dy) : Bool :=
  if a.m == 0 then decide (0 ≤ b.m)
  else if b.m == 0 then decide (a.m ≤ 0)
  else if a.e ≤ b.e then
    decide (a.m ≤ b.m * ((2 : Nat) ^ (b.e - a.e).toNat : Int))
  else
    decide (a.m * ((2 : Nat) ^ (a.e - b.e).toNat : Int) ≤ b.m)

/-- Exact `<` comparison. -/
def lt (a b : Dy) : Bool :=
  if a.m == 0 then decide (0 < b.m)
  else if b.m == 0 then decide (a.m < 0)
  else if a.e ≤ b.e then
    decide (a.m < b.m * ((2 : Nat) ^ (b.e - a.e).toNat : Int))
  else
    decide (a.m * ((2 : Nat) ^ (a.e - b.e).toNat : Int) < b.m)

/-- Exact equality of values (independent of representation). -/
def eqVal (a b : Dy) : Bool := a.le b && b.le a

/-- Non-negativity check (`0 ≤ m`). -/
def nonneg (a : Dy) : Bool := decide (0 ≤ a.m)

/-- Positivity check (`0 < m`). -/
def pos (a : Dy) : Bool := decide (0 < a.m)

/-- Maximum of two dyadics. -/
def max (a b : Dy) : Dy := if a.le b then b else a

/-- Minimum of two dyadics. -/
def min (a b : Dy) : Dy := if a.le b then a else b

/-- Compare dyadic `a ≤ q` against a `ℚ` in integers. -/
def leRat (a : Dy) (q : ℚ) : Bool :=
  if 0 ≤ a.e then
    decide (a.m * ((2 : Nat) ^ a.e.toNat : Int) * (q.den : Int) ≤ q.num)
  else
    decide (a.m * (q.den : Int) ≤ q.num * ((2 : Nat) ^ (-a.e).toNat : Int))

/-- Compare `q ≤ a` against a `ℚ` in integers. -/
def ratLe (q : ℚ) (a : Dy) : Bool :=
  if 0 ≤ a.e then
    decide (q.num ≤ a.m * ((2 : Nat) ^ a.e.toNat : Int) * (q.den : Int))
  else
    decide (q.num * ((2 : Nat) ^ (-a.e).toNat : Int) ≤ a.m * (q.den : Int))

/-- Compare `a ≤ b + c * q`, as `lhs ≤ atol + rtol * mag`, by integer cross-multiplication. -/
def leRatLinear (lhs mag : Dy) (atol rtol : ℚ) : Bool :=
  let dA : Int := atol.den
  let dR : Int := rtol.den
  let eMin := if lhs.e ≤ mag.e then (if lhs.e ≤ 0 then lhs.e else 0) else (if mag.e ≤ 0 then mag.e else 0)
  let sL : Int := ((2 : Nat) ^ (lhs.e - eMin).toNat : Int)
  let sM : Int := ((2 : Nat) ^ (mag.e - eMin).toNat : Int)
  let s0 : Int := ((2 : Nat) ^ (-eMin).toNat : Int)
  decide (lhs.m * sL * dA * dR ≤ atol.num * dR * s0 + rtol.num * dA * mag.m * sM)

/-- One rounding to nearest in format `F`: `2^(-F.p)`. -/
def nearestUnit (F : FloatFormat) : Dy := ⟨1, -(F.p : Int)⟩

/-- Smallest subnormal of `F`: `2^(F.emin - F.p + 1)`. -/
def subnormal (F : FloatFormat) : Dy := ⟨1, F.emin - F.p + 1⟩

/-- Under `.ftz`, smallest normal `2^F.emin`; else `0`. -/
def flushUnit (F : FloatFormat) (ftz : Bool) : Dy := if ftz then ⟨1, F.emin⟩ else zero

/-- Combined underflow/flush margin `subnormal F + flushUnit F ftz`. -/
def flushEta (F : FloatFormat) (ftz : Bool) : Dy := (subnormal F).add (flushUnit F ftz)

/-- Exact largest finite value of `F`: `(2^(mbits+1) - c) * 2^(emax - mbits)`. -/
def maxFinite (F : FloatFormat) : Dy :=
  ⟨((2 : Nat) ^ (F.mbits + 1) : Int) - (if F.nonFinite == .fn then 2 else 1), F.emax - F.mbits⟩

/-- The number `d` stands for. -/
def toField {𝕜 : Type} [Field 𝕜] (d : Dy) : 𝕜 := (d.m : 𝕜) * (2 : 𝕜) ^ d.e

/-- The number in a register, by its fields. Infinities and NaN have none. -/
def ofWord? (bits : Word) : Option Dy :=
  let sign : Int := if bits.getLsbD 31 then -1 else 1
  let exponent := (bits.extractLsb' 23 8).toNat
  let fraction : Int := (bits.extractLsb' 0 23).toNat
  if exponent = 255 then none
  else if exponent = 0 then some ⟨sign * fraction, -149⟩
  else some ⟨sign * (fraction + 2 ^ 23), (exponent : Int) - 150⟩

end Dy

/-- Constants and arithmetic are exact. -/
def DyadicArithmeticExpected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] (a b : Dy) (k : Int),
    (Dy.zero.toField : 𝕜) = 0 ∧ (Dy.one.toField : 𝕜) = 1 ∧ ((Dy.pow2 k).toField : 𝕜) = 2 ^ k ∧
    ((Dy.ofInt k).toField : 𝕜) = k ∧ (a.neg.toField : 𝕜) = -a.toField ∧
    (a.abs.toField : 𝕜) = |a.toField| ∧ ((a.mul b).toField : 𝕜) = a.toField * b.toField ∧
    ((a.add b).toField : 𝕜) = a.toField + b.toField ∧
    ((a.sub b).toField : 𝕜) = a.toField - b.toField ∧
    ((a.max b).toField : 𝕜) = max a.toField b.toField ∧
    ((a.min b).toField : 𝕜) = min a.toField b.toField

/-- Comparisons decide the order, both ways. -/
def DyadicOrderExpected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] (a b : Dy),
    (a.le b = true ↔ (a.toField : 𝕜) ≤ b.toField) ∧
    (a.lt b = true ↔ (a.toField : 𝕜) < b.toField) ∧
    (a.eqVal b = true ↔ (a.toField : 𝕜) = b.toField) ∧
    (a.nonneg = true ↔ (0 : 𝕜) ≤ a.toField) ∧ (a.pos = true ↔ (0 : 𝕜) < a.toField)

/-- Accepted comparisons with rationals hold. -/
def DyadicRationalExpected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    (a mag : Dy) (q atol rtol : ℚ),
    (a.leRat q = true → (a.toField : 𝕜) ≤ q) ∧ (Dy.ratLe q a = true → (q : 𝕜) ≤ a.toField) ∧
    (a.leRatLinear mag atol rtol = true → (a.toField : 𝕜) ≤ atol + rtol * mag.toField)

/-- The constants of a format: rounding unit, smallest subnormal, flush threshold, largest finite
value. -/
def DyadicFormatExpected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
    (F : FloatFormat) (flush : Bool),
    ((Dy.nearestUnit F).toField : 𝕜) = 2 ^ (-(F.p : ℤ)) ∧
    ((Dy.subnormal F).toField : 𝕜) = 2 ^ (F.emin - F.p + 1) ∧
    ((Dy.flushUnit F flush).toField : 𝕜) = (if flush then 2 ^ F.emin else 0) ∧
    ((Dy.flushEta F flush).toField : 𝕜) =
      2 ^ (F.emin - F.p + 1) + (if flush then 2 ^ F.emin else 0) ∧
    ((Dy.maxFinite F).toField : 𝕜) = F.maxFinite

/-- A register's dyadic is its number, and exists exactly for finite codes. -/
def DyadicRegisterExpected : Prop :=
  ∀ bits : Word, F32.number? bits = (Dy.ofWord? bits).map fun d => (d.toField : ℚ)

/-- Integer checks of the binary32 model's constants. -/
def DyadicModelExpected : Prop :=
  ((Dy.nearestUnit .fp32).toField : ℚ) = unit32 ∧ (⟨1, -150⟩ : Dy).toField = eta32

end AMDGPU.Reconstruct.Numerics
