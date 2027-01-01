import AMDGPU.Lowering.Instr.DoubleIntegersSpec

/-!
`cvt` to `.f16` and `.bf16` with one rounding. A binary64 number that is first rounded to the nearest binary32 one can move
to the middle between two numbers of the result. The sequence rounds it to binary32 towards zero and sets the last bit of an
inexact result. Such a number is on the same side of every number of up to 23 bits as the operand.
-/

namespace AMDGPU

/-- The binary32 magnitude below `magnitude`, with the last bit set unless it is exact. -/
def F64.oddMagnitude (target : Target) (magnitude : Double) : Word :=
  let near := F64.toF32 target magnitude
  let back := F64.ofF32 target near
  let above : Word := if F64.less magnitude back then 1 else 0
  let inexact : Word := if F64.less back magnitude then 1 else above
  (near - above) ||| inexact

/-- `value` rounded once to bf16. -/
def F32.roundBf16 : Value → Value
  | .nan => .nan
  | .inf negative => .inf negative
  | .finite negative magnitude =>
    let rounded := Spec.Numerics.FloatFormat.bf16.round magnitude
    if Spec.Numerics.FloatFormat.bf16.maxFinite < rounded then .inf negative else .finite negative rounded

namespace Lowering.Rows

/-- `value` holds the exact number `exact`, rounded once to `element`. -/
def Element.HoldsOnce (element : Element) (exact : Value) (value : Word) : Prop :=
  match element with
  | .f16 => F16.decode (half value false) = F16.roundValue exact
  | .bf16 => F32.decodeBf16 (half value false) = F32.roundBf16 exact
  | _ => F32.decode value = (Exact.of exact).round F32.rounded

/-- The number in the pair `temp` rounded towards zero to the register `temp + 5`, with a sticky last bit. The sign is put back
at the end. The comparisons go to the SGPR pair `p`. -/
def roundOdd (target : Target) (temp p : Nat) : List Instr :=
  let magnitude : FSrc64 := ⟨.vgpr (temp + 2), false⟩
  let back : FSrc64 := ⟨.vgpr (temp + 6), false⟩
  let zero : VSrc := .scalar (.lit 0)
  let one : VSrc := .scalar (.lit 1)
  [.vop1 .mov (temp + 2) (.vgpr temp),
    .vop2 .and (temp + 3) (.scalar (.lit 0x7fffffff)) (.vgpr (temp + 1)),
    .cvtF32F64 target false (temp + 5) magnitude,
    .cvtF64F32 target false (temp + 6) (.vgpr (temp + 5)),
    .vcmpLtF64 p magnitude back,
    .vcndmask (temp + 4) zero one p,
    .vop2 .subU32 (temp + 5) (.vgpr (temp + 5)) (.vgpr (temp + 4)),
    .vcmpLtF64 p back magnitude,
    .vcndmask (temp + 4) (.vgpr (temp + 4)) one p,
    .vop2 .or (temp + 5) (.vgpr (temp + 5)) (.vgpr (temp + 4)),
    .vop2 .and (temp + 4) (.scalar (.lit 0x80000000)) (.vgpr (temp + 1)),
    .vop2 .or (temp + 5) (.vgpr (temp + 5)) (.vgpr (temp + 4))]

def narrowOnce (target : Target) (element : Element) (dst temp p : Nat) : List Instr :=
  match element with
  | .f16 | .bf16 => roundOdd target temp p ++ storeElement target element dst (temp + 5) (temp + 6) p
  | _ => [.cvtF32F64 target false dst ⟨.vgpr temp, false⟩]

/-- Twelve temporaries from `temp`, whose first pair holds the operand. -/
def NarrowOnceExpected : Prop :=
  ∀ (target : Target) (element : Element) (dst temp p : Nat) (r : Regs), element ≠ .f64 → p + 4 ≤ execReg →
    (dst < temp ∨ temp + 12 ≤ dst) →
    TypedResult (narrowOnce target element dst temp p) r dst ((List.range 12).map (temp + ·)) ((List.range 4).map (p + ·))
      fun lane value => element.HoldsOnce (F64.decode (r.vsrc64 lane (.vgpr temp))) value

end Lowering.Rows

end AMDGPU
