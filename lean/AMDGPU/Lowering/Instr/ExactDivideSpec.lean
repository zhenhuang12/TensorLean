import AMDGPU.Lowering.Instr.DivideDoubleSpec
import AMDGPU.Lowering.Instr.RoundOnceSpec

/-!
`div.f64` with the result that PTX documents: the exact quotient rounded once to nearest even, for every pair of operands. The
result of the division sequence is only known to be next to the right one, and `V_LDEXP_F64` may round a second time where the
quotient is denormal.

Both operands get the exponent of 1. The quotient of the sequence is scaled so that the numbers of the result are the
integers, also for a denormal result, and rounded to an integer. The remainder of that integer is exact where it matters, and
it says whether a neighbour is nearer. The last `V_LDEXP_F64` is then exact, or overflows.
-/

namespace AMDGPU

namespace F64

/-- An operand with the exponent of 1. One `centred` does not do that for a denormal. -/
def normalized (target : Target) (value : Double) : Double := centred target (centred target value)

/-- The exponent that `normalized` took away, plus 2046. -/
def binary (target : Target) (value : Double) : Word :=
  exponentWord (value.extractLsb' 32 32) + exponentWord ((centred target value).extractLsb' 32 32)

/-- An estimate of the reciprocal of a number from 1 to 2, with correctly rounded instructions only. `1 - (d - 1) / 2` misses
`1 / d` by at most an eighth, and each refinement squares the relative error. -/
def reciprocalStart (target : Target) (d : Double) : Double :=
  let refine (estimate : Double) : Double :=
    F64Op.fma.eval target (F64Op.fma.eval target (d ^^^ 0x8000000000000000) estimate 0x3ff0000000000000) estimate estimate
  refine (refine (refine
    (F64Op.fma.eval target (F64Op.add.eval target d 0xbff0000000000000 0) 0xbfe0000000000000 0x3ff0000000000000)))

def exactQuotient (target : Target) (numerator denominator : Double) : Double :=
  let n := normalized target numerator
  let d := normalized target denominator
  let u := n &&& 0x7fffffffffffffff
  let v := d &&& 0x7fffffffffffffff
  let power := binary target numerator - binary target denominator
  let shift := VOp2.minI32.eval (1074 + power) (if less u v then 53 else 52)
  let whole := F64Op.rndne.eval target (ldexp target (divisionFrom target (reciprocalStart target) u v) shift) 0 0
  let rest := F64Op.fma.eval target (v ^^^ 0x8000000000000000) whole (ldexp target u shift)
  let half := ldexp target v (-1)
  let up : Word := if less half rest then 0x3ff00000 else 0
  let step : Word := if less rest (half ^^^ 0x8000000000000000) then 0xbff00000 else up
  let moved := F64Op.add.eval target whole (step ++ (0 : Word)) 0
  ldexp target (F64Op.divFixup.eval target moved d n) (power - shift)

/-- The exact quotient of two values. A special quotient is the one of IEEE 754. -/
def exactDivision (x y : Value) : Exact :=
  match F32.specialQuotient x y with
  | some q => .of q
  | none => match x, y with
    | .finite s m, .finite t n => .number (F32.signed s m / F32.signed t n) false
    | _, _ => .nan

/-- One rounding of the exact quotient, for all operands. -/
def ExactQuotientExpected : Prop :=
  ∀ (target : Target) (x y : Double),
    decode (exactQuotient target x y) = (exactDivision (decode x) (decode y)).round rounded

end F64

namespace Lowering.Rows

/-- The pair `into` gets the normalized operand and `power` its exponent. `temp` is a temporary. -/
def normalizeCode (target : Target) (into power temp a : Nat) : List Instr :=
  [.vop3 .bfeU32 power (.vgpr (a + 1)) (.scalar (.lit 20)) (.scalar (.lit 11)),
    .vop2 .subU32 temp (.scalar (.lit 0x3ff)) (.vgpr power),
    .f64Ldexp target into ⟨.vgpr a, false⟩ (.vgpr temp),
    .vop3 .bfeU32 temp (.vgpr (into + 1)) (.scalar (.lit 20)) (.scalar (.lit 11)),
    .vop2 .addU32 power (.vgpr power) (.vgpr temp),
    .vop2 .subU32 temp (.scalar (.lit 0x3ff)) (.vgpr temp),
    .f64Ldexp target into ⟨.vgpr into, false⟩ (.vgpr temp)]

/-- The division sequence on the pairs `temp + 12` and `temp + 14`, with the result in `temp + 6`. -/
def sequenceCode (target : Target) (temp p : Nat) : List Instr :=
  let read (register : Nat) : FSrc64 := ⟨.vgpr register, false⟩
  let one : FSrc64 := ⟨.scalar (.lit 0x3ff0000000000000), false⟩
  let zero : FSrc64 := ⟨.scalar (.lit 0), false⟩
  let minus : FSrc64 := ⟨.vgpr temp, true⟩
  let refine : List Instr := [.f64 target .fma (temp + 6) minus (read (temp + 2)) one,
    .f64 target .fma (temp + 2) (read (temp + 6)) (read (temp + 2)) (read (temp + 2))]
  [.f64Scale target temp p (read (temp + 14)) (read (temp + 14)) (read (temp + 12)),
    .f64 target .add (temp + 2) (read temp) ⟨.scalar (.lit 0x3ff0000000000000), true⟩ zero,
    .f64 target .fma (temp + 2) (read (temp + 2)) ⟨.scalar (.lit 0x3fe0000000000000), true⟩ one] ++
  (refine ++ refine ++ refine ++ refine ++ refine) ++
  [.f64Scale target (temp + 4) vccReg (read (temp + 12)) (read (temp + 14)) (read (temp + 12)),
    .f64 target .mul (temp + 8) (read (temp + 4)) (read (temp + 2)) zero,
    .f64 target .fma (temp + 6) minus (read (temp + 8)) (read (temp + 4)),
    .f64Fmas target (temp + 6) (read (temp + 6)) (read (temp + 2)) (read (temp + 8)),
    .f64 target .divFixup (temp + 6) (read (temp + 6)) (read (temp + 14)) (read (temp + 12))]

/-- The scale of the result and the integer, from the estimate in `temp + 14`, the operands in `temp + 4` and `temp + 6`, their
magnitudes in `temp + 20` and `temp + 22`, and the exponent in `temp`. -/
def nearestCode (target : Target) (dst temp p : Nat) : List Instr :=
  let read (register : Nat) : FSrc64 := ⟨.vgpr register, false⟩
  let zero : FSrc64 := ⟨.scalar (.lit 0), false⟩
  [.vcmpLtF64 p (read (temp + 20)) (read (temp + 22)),
    .vcndmask (temp + 1) (.scalar (.lit 52)) (.scalar (.lit 53)) p,
    .vop2 .addU32 (temp + 2) (.scalar (.lit 1074)) (.vgpr temp),
    .vop2 .minI32 (temp + 1) (.vgpr (temp + 2)) (.vgpr (temp + 1)),
    .f64Ldexp target (temp + 14) (read (temp + 14)) (.vgpr (temp + 1)),
    .f64 target .rndne (temp + 14) (read (temp + 14)) zero zero,
    .f64Ldexp target (temp + 16) (read (temp + 20)) (.vgpr (temp + 1)),
    .f64 target .fma (temp + 16) ⟨.vgpr (temp + 22), true⟩ (read (temp + 14)) (read (temp + 16)),
    .f64Ldexp target (temp + 18) (read (temp + 22)) (.scalar (.lit (-1))),
    .vcmpLtF64 p (read (temp + 18)) (read (temp + 16)),
    .vcndmask (temp + 13) (.scalar (.lit 0)) (.scalar (.lit 0x3ff00000)) p,
    .vcmpLtF64 p (read (temp + 16)) ⟨.vgpr (temp + 18), true⟩,
    .vcndmask (temp + 13) (.vgpr (temp + 13)) (.scalar (.lit 0xbff00000)) p,
    .vop1 .mov (temp + 12) (.scalar (.lit 0)),
    .f64 target .add (temp + 14) (read (temp + 14)) (read (temp + 12)) zero,
    .f64 target .divFixup (temp + 14) (read (temp + 14)) (read (temp + 6)) (read (temp + 4)),
    .vop2 .subU32 temp (.vgpr temp) (.vgpr (temp + 1)),
    .f64Ldexp target dst (read (temp + 14)) (.vgpr temp)]

/-- The quotient of the pairs `a` and `b`, with 24 temporaries from `temp`. The masks go to `p` and `VCC`. -/
def divideExact (target : Target) (dst a b temp p : Nat) : List Instr :=
  normalizeCode target (temp + 4) temp (temp + 2) a ++ (normalizeCode target (temp + 6) (temp + 1) (temp + 2) b ++
    ([.vop1 .mov (temp + 20) (.vgpr (temp + 4)),
        .vop2 .and (temp + 21) (.scalar (.lit 0x7fffffff)) (.vgpr (temp + 5)),
        .vop1 .mov (temp + 22) (.vgpr (temp + 6)),
        .vop2 .and (temp + 23) (.scalar (.lit 0x7fffffff)) (.vgpr (temp + 7)),
        .vop2 .subU32 temp (.vgpr temp) (.vgpr (temp + 1))] ++
      (sequenceCode target (temp + 8) p ++ nearestCode target dst temp p)))

/-- `div.rn.f64`, in place too: the exact quotient rounded once, for every pair of operands. -/
def ExactDivideExpected : Prop :=
  ∀ (target : Target) (dst a b temp p : Nat) (r : Regs), p + 2 ≤ vccReg → a + 2 ≤ temp → b + 2 ≤ temp →
    (dst + 2 ≤ temp ∨ temp + 24 ≤ dst) →
    ∃ r', Run (divideExact target dst a b temp p) r r' ∧
      (∀ lane : Fin 64, r.exec[lane] = true →
        F64.decode (r'.vsrc64 lane (.vgpr dst)) =
          (F64.exactDivision (F64.decode (r.vsrc64 lane (.vgpr a))) (F64.decode (r.vsrc64 lane (.vgpr b)))).round F64.rounded) ∧
      (∀ lane : Fin 64, r.exec[lane] = false → r'.vsrc64 lane (.vgpr dst) = r.vsrc64 lane (.vgpr dst)) ∧
      Keeps r r' (dst :: (dst + 1) :: (List.range 24).map (temp + ·)) [p, p + 1, vccReg, vccReg + 1]

end Lowering.Rows

end AMDGPU
