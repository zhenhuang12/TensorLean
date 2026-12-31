import AMDGPU.Lowering.Instr.HalfSpec
import AMDGPU.Semantics.Float64

/-!
PTX float instructions on `.f64` codes. A register pair holds a code, the low word first. The machine decodes
`v_add_f64`, `v_mul_f64`, `v_fma_f64`, `v_cmp_lt_f64` and the conversions from and to binary32.
-/

namespace AMDGPU

open Spec.Numerics (FloatFormat)

/-- An exact result rounded once to nearest even in binary64, or infinity when that is above the largest number.
`zeroNegative` is the sign of an exact zero. -/
def F64.rounded (exact : ℚ) (zeroNegative : Bool) : Value :=
  if exact = 0 then .finite zeroNegative 0
  else if F64.format.maxFinite < |F64.format.round exact| then .inf (exact < 0)
  else .finite (exact < 0) |F64.format.round exact|

/-- The exact result of an operation, before it is rounded. `none` is NaN. -/
inductive Exact
  | nan
  | inf (negative : Bool)
  | number (exact : ℚ) (zeroNegative : Bool)

def Exact.round (rounded : ℚ → Bool → Value) : Exact → Value
  | .nan => .nan
  | .inf negative => .inf negative
  | .number exact zeroNegative => rounded exact zeroNegative

/-- A value as an exact result. -/
def Exact.of : Value → Exact
  | .nan => .nan
  | .inf negative => .inf negative
  | .finite negative magnitude => .number (F32.signed negative magnitude) negative

def Exact.add : Value → Value → Exact
  | .nan, _ | _, .nan => .nan
  | .inf a, .inf b => if a = b then .inf a else .nan
  | .inf a, _ | _, .inf a => .inf a
  | .finite a x, .finite b y => .number (F32.signed a x + F32.signed b y) (a && b)

def Exact.mul : Value → Value → Exact
  | .nan, _ | _, .nan => .nan
  | .inf a, .inf b => .inf (a ^^ b)
  | .inf a, .finite b y | .finite b y, .inf a => if y = 0 then .nan else .inf (a ^^ b)
  | .finite a x, .finite b y => .number (F32.signed a x * F32.signed b y) (a ^^ b)

def Exact.fma : Value → Value → Value → Exact
  | .nan, _, _ | _, .nan, _ | _, _, .nan => .nan
  | .finite a x, .finite b y, .finite c z =>
    .number (F32.signed a x * F32.signed b y + F32.signed c z) ((a ^^ b) && c)
  | .finite _ _, .finite _ _, .inf c => .inf c
  | .inf a, .finite b y, c | .finite b y, .inf a, c => if y = 0 then .nan else infPlus (a ^^ b) c
  | .inf a, .inf b, c => infPlus (a ^^ b) c
where
  infPlus (product : Bool) : Value → Exact
    | .nan => .nan
    | .inf c => if product = c then .inf c else .nan
    | .finite _ _ => .inf product

/-- The binary32 results of `FloatArithSpec` are these, rounded to binary32. -/
def ExactWordExpected : Prop :=
  (∀ a b, F32.addExpected a b = (Exact.add a b).round F32.rounded) ∧
  (∀ a b, F32.mulExpected a b = (Exact.mul a b).round F32.rounded) ∧
  ∀ a b c, F32.fmaExpected a b c = (Exact.fma a b c).round F32.rounded

/-- The binary64 operations round once. A conversion from binary32 is exact. -/
def DoubleExpected : Prop :=
  (∀ target a b c, F64.decode (F64Op.add.eval target a b c) =
    (Exact.add (F64.decode a) (F64.decode b)).round F64.rounded) ∧
  (∀ target a b c, F64.decode (F64Op.mul.eval target a b c) =
    (Exact.mul (F64.decode a) (F64.decode b)).round F64.rounded) ∧
  (∀ target a b c, F64.decode (F64Op.fma.eval target a b c) =
    (Exact.fma (F64.decode a) (F64.decode b) (F64.decode c)).round F64.rounded) ∧
  (∀ target word, F64.decode (F64.ofF32 target word) = F32.decode word) ∧
  ∀ target bits, F32.decode (F64.toF32 target bits) = (Exact.of (F64.decode bits)).round F32.rounded

namespace Lowering.Rows

/-- `code` writes a register pair: active lanes hold a code that `result` accepts. -/
def DoubleResult (code : List Instr) (r : Regs) (dst : Nat) (temps : List Nat)
    (result : Fin 64 → Double → Prop) : Prop :=
  ∃ (r' : Regs) (value : Fin 64 → Double), Run code r r' ∧
    Writes r r' dst (fun lane => (value lane).extractLsb' 0 32) ∧
    Writes r r' (dst + 1) (fun lane => (value lane).extractLsb' 32 32) ∧
    (∀ lane, result lane (value lane)) ∧ Keeps r r' (dst :: (dst + 1) :: temps) []

/-- `add`, `sub`, `mul` and `fma` of `.f64`, in place too. A subtraction adds the negated operand. -/
def DoubleArithmeticExpected : Prop :=
  ∀ (target : Target) (dst : Nat) (a b c : VSrc64) (r : Regs),
    let value (lane : Fin 64) (source : VSrc64) := F64.decode (r.fsrc64 lane ⟨source, false⟩)
    let zero : FSrc64 := ⟨.scalar (.lit 0), false⟩
    DoubleResult [.f64 target .add dst ⟨a, false⟩ ⟨b, false⟩ zero] r dst [] (fun lane result =>
      F64.decode result = (Exact.add (value lane a) (value lane b)).round F64.rounded) ∧
    DoubleResult [.f64 target .add dst ⟨a, false⟩ ⟨b, true⟩ zero] r dst [] (fun lane result =>
      F64.decode result = (Exact.add (value lane a) (F32.opposite (value lane b))).round F64.rounded) ∧
    DoubleResult [.f64 target .mul dst ⟨a, false⟩ ⟨b, false⟩ zero] r dst [] (fun lane result =>
      F64.decode result = (Exact.mul (value lane a) (value lane b)).round F64.rounded) ∧
    DoubleResult [.f64 target .fma dst ⟨a, false⟩ ⟨b, false⟩ ⟨c, false⟩] r dst [] (fun lane result =>
      F64.decode result = (Exact.fma (value lane a) (value lane b) (value lane c)).round F64.rounded)

/-- `cvt.f64.f32`, exact, and `cvt.rn.f32.f64`, rounded once. -/
def DoubleConvertExpected : Prop :=
  ∀ (target : Target) (dst : Nat) (a : VSrc) (b : VSrc64) (r : Regs),
    DoubleResult [.cvtF64F32 target false dst a] r dst [] (fun lane result =>
      F64.decode result = F32.decode (r.vsrc lane a)) ∧
    FloatResult [.cvtF32F64 target false dst ⟨b, false⟩] r dst [] (fun lane result =>
      F32.decode result = (Exact.of (F64.decode (r.fsrc64 lane ⟨b, false⟩))).round F32.rounded)

end Lowering.Rows

end AMDGPU
