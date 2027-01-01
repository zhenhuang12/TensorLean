import AMDGPU.Lowering.Instr.DoubleSpec
import AMDGPU.Semantics.FloatOpsSpec
import AMDGPU.Semantics.Accuracy

/-!
`div.f64`. The division sequence of the compiler starts with `V_DIV_SCALE_F64`, which leaves operands alone whose exponents
are from 640 to 1406. The manual has gaps beyond these, so the code first moves the exponent of each operand to that of 1
with `V_LDEXP_F64` and gives the quotient its exponent at the end.
-/

namespace AMDGPU

namespace F64

/-- The number of a code. -/
def number? (bits : Double) : Option ℚ :=
  match decode bits with
  | .finite negative magnitude => some (F32.signed negative magnitude)
  | _ => none

/-- A power of two that `V_LDEXP_F64` applies. -/
def ldexp (target : Target) (value : Double) (power : Word) : Double := F64Op.ldexp.eval target value (power.setWidth 64) 0

/-- The exponent field of an operand, taken from its high word. -/
def exponentWord (high : Word) : Word := Lowering.Ops.bfeU32 high 20 11

/-- The division sequence after `V_DIV_SCALE_F64`, from an estimate of the reciprocal. -/
def divisionFrom (target : Target) (estimate : Double → Double) (numerator denominator : Double) : Double :=
  let scaled := (divScale target denominator denominator numerator).1
  let minus := scaled ^^^ 0x8000000000000000
  let reciprocal₀ := estimate scaled
  let error₀ := F64Op.fma.eval target minus reciprocal₀ 0x3ff0000000000000
  let reciprocal₁ := F64Op.fma.eval target error₀ reciprocal₀ reciprocal₀
  let error₁ := F64Op.fma.eval target minus reciprocal₁ 0x3ff0000000000000
  let reciprocal₂ := F64Op.fma.eval target error₁ reciprocal₁ reciprocal₁
  let top := divScale target numerator denominator numerator
  let quotient := F64Op.mul.eval target top.1 reciprocal₂ 0
  let remainder := F64Op.fma.eval target minus quotient top.1
  let refined := (F64Op.divFmas top.2).eval target remainder reciprocal₂ quotient
  F64Op.divFixup.eval target refined denominator numerator

/-- The sequence that the compiler emits for a division. -/
def divisionSequence (target : Target) : Double → Double → Double := divisionFrom target (device target).recip64

/-- An operand with the exponent of 1. A denormal gets a smaller one. -/
def centred (target : Target) (value : Double) : Double :=
  ldexp target value (0x3ff - exponentWord (value.extractLsb' 32 32))

def quotient (target : Target) (numerator denominator : Double) : Double :=
  ldexp target (divisionSequence target (centred target numerator) (centred target denominator))
    (exponentWord (numerator.extractLsb' 32 32) - exponentWord (denominator.extractLsb' 32 32))

/-- One rounding, and what the last refinement leaves of the earlier errors. -/
def divisionUnit : ℚ := 2 ^ (-53 : ℤ) + 2 ^ (-100 : ℤ)

/-- Every special quotient is the IEEE one. Two numbers that are not zero have a quotient within `divisionUnit` before the
last `V_LDEXP_F64`, which rounds only where the quotient is denormal or too large. -/
def QuotientExpected : Prop :=
  ∀ (target : Target) (x y : Double),
    (∀ q, F32.specialQuotient (decode x) (decode y) = some q → decode (quotient target x y) = q) ∧
    (ApproximateDouble (device target) → ∀ s t m n, decode x = .finite s m → decode y = .finite t n → m ≠ 0 → n ≠ 0 →
      let exact := F32.signed s m / F32.signed t n
      ∃ q : ℚ, |q - exact| ≤ divisionUnit * |exact| ∧ decode (quotient target x y) = rounded q false)

end F64

namespace Lowering.Rows

/-- The quotient of the pairs `a` and `b`, with 18 temporaries from `temp`. The masks go to `p` and `VCC`. -/
def divideDouble (target : Target) (dst a b temp p : Nat) : List Instr :=
  let read (register : Nat) : FSrc64 := ⟨.vgpr register, false⟩
  let one : FSrc64 := ⟨.scalar (.lit 0x3ff0000000000000), false⟩
  let zero : FSrc64 := ⟨.scalar (.lit 0), false⟩
  let minus : FSrc64 := ⟨.vgpr (temp + 8), true⟩
  [.vop3 .bfeU32 temp (.vgpr (a + 1)) (.scalar (.lit 20)) (.scalar (.lit 11)),
    .vop3 .bfeU32 (temp + 1) (.vgpr (b + 1)) (.scalar (.lit 20)) (.scalar (.lit 11)),
    .vop2 .subU32 (temp + 2) (.scalar (.lit 0x3ff)) (.vgpr temp),
    .vop2 .subU32 (temp + 3) (.scalar (.lit 0x3ff)) (.vgpr (temp + 1)),
    .f64Ldexp target (temp + 4) (read a) (.vgpr (temp + 2)),
    .f64Ldexp target (temp + 6) (read b) (.vgpr (temp + 3)),
    .f64Scale target (temp + 8) p (read (temp + 6)) (read (temp + 6)) (read (temp + 4)),
    .f64 target .rcp (temp + 10) (read (temp + 8)) zero zero,
    .f64 target .fma (temp + 14) minus (read (temp + 10)) one,
    .f64 target .fma (temp + 10) (read (temp + 14)) (read (temp + 10)) (read (temp + 10)),
    .f64 target .fma (temp + 14) minus (read (temp + 10)) one,
    .f64 target .fma (temp + 10) (read (temp + 14)) (read (temp + 10)) (read (temp + 10)),
    .f64Scale target (temp + 12) vccReg (read (temp + 4)) (read (temp + 6)) (read (temp + 4)),
    .f64 target .mul (temp + 16) (read (temp + 12)) (read (temp + 10)) zero,
    .f64 target .fma (temp + 14) minus (read (temp + 16)) (read (temp + 12)),
    .f64Fmas target (temp + 14) (read (temp + 14)) (read (temp + 10)) (read (temp + 16)),
    .f64 target .divFixup (temp + 14) (read (temp + 14)) (read (temp + 6)) (read (temp + 4)),
    .vop2 .subU32 temp (.vgpr temp) (.vgpr (temp + 1)),
    .f64Ldexp target dst (read (temp + 14)) (.vgpr temp)]

/-- `div.f64`, in place too. `QuotientExpected` says what the result is for every pair of operands. -/
def DivideDoubleExpected : Prop :=
  ∀ (target : Target) (dst a b temp p : Nat) (r : Regs), p + 2 ≤ vccReg → a + 2 ≤ temp → b + 2 ≤ temp →
    (dst + 2 ≤ temp ∨ temp + 18 ≤ dst) →
    ∃ r', Run (divideDouble target dst a b temp p) r r' ∧
      (∀ lane : Fin 64, r.exec[lane] = true →
        r'.vsrc64 lane (.vgpr dst) = F64.quotient target (r.vsrc64 lane (.vgpr a)) (r.vsrc64 lane (.vgpr b))) ∧
      (∀ lane : Fin 64, r.exec[lane] = false → r'.vsrc64 lane (.vgpr dst) = r.vsrc64 lane (.vgpr dst)) ∧
      Keeps r r' (dst :: (dst + 1) :: (List.range 18).map (temp + ·)) [p, p + 1, vccReg, vccReg + 1]

end Lowering.Rows

end AMDGPU
