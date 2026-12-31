import AMDGPU.Lowering.Instr.UnaryRowsSpec
import AMDGPU.Reconstruct.Numerics.DivisionSpec

/-!
`div` of `.f32`, `.f16`, `.bf16`, `.f16x2` and `.bf16x2`: the division sequence that the compiler emits, on operands widened
to binary32. The result is `divisionSequence`, whose error `division_error_expected` bounds and whose special cases
`division_special_expected` gives.
-/

namespace AMDGPU.Lowering.Rows

open F32 (decode)
open Reconstruct.Numerics (divisionSequence divisionUnit)

/-- The quotient of the registers `n` and `d` in the register `n`. The masks go to `p` and `VCC`, which `v_div_fmas_f32`
reads. -/
def divideWords (target : Target) (n d temp p : Nat) : List Instr :=
  let read (register : Nat) : FSrc := ⟨.vgpr register, false⟩
  let one : FSrc := ⟨.scalar (.lit 0x3f800000), false⟩
  let minusDenominator : FSrc := ⟨.vgpr temp, true⟩
  [.divScale target temp p (.vgpr d) (.vgpr d) (.vgpr n),
    .approx target .rcp (temp + 1) (.vgpr temp),
    .divScale target (temp + 2) vccReg (.vgpr n) (.vgpr d) (.vgpr n),
    .fop3 target .fma (temp + 3) minusDenominator (read (temp + 1)) one,
    .fop3 target .fma (temp + 1) (read (temp + 3)) (read (temp + 1)) (read (temp + 1)),
    .fop2 target .mul (temp + 3) (read (temp + 2)) (read (temp + 1)),
    .fop3 target .fma (temp + 4) minusDenominator (read (temp + 3)) (read (temp + 2)),
    .fop3 target .fma (temp + 3) (read (temp + 4)) (read (temp + 1)) (read (temp + 3)),
    .fop3 target .fma (temp + 4) minusDenominator (read (temp + 3)) (read (temp + 2)),
    .divFmas target (temp + 4) (.vgpr (temp + 4)) (.vgpr (temp + 1)) (.vgpr (temp + 3)),
    .divFixup target n (.vgpr (temp + 4)) (.vgpr d) (.vgpr n)]

/-- Both operands go to temporaries, are divided there, and the quotient is stored in the type. -/
def divideCode (target : Target) (element : Element) (high : Bool) (dst : Nat) (a b : VSrc) (temp p : Nat) : List Instr :=
  loadElement target element temp a high ++ (loadElement target element (temp + 1) b high ++
    (divideWords target temp (temp + 1) (temp + 2) p ++ storeElement target element dst temp (temp + 2) p))

/-- `x` and `y` are the operands in binary32, exact, and `value` is the quotient in the type. -/
def Quotient (target : Target) (element : Element) (high : Bool) (a b value : Word) : Prop :=
  ∃ x y : Word, decode x = halfValue element a high ∧ decode y = halfValue element b high ∧
    element.Rounds (divisionSequence target x y) value

/-- Seven temporaries from `temp`, two SGPR pairs from `p`, and `VCC`. -/
def DivideElementExpected : Prop :=
  ∀ (target : Target) (element : Element) (high : Bool) (dst : Nat) (a b : VSrc) (temp p : Nat) (r : Regs), element ≠ .f64 →
    (element = .f32 → high = false) → p + 4 ≤ vccReg → (dst < temp ∨ temp + 7 ≤ dst) → b ≠ .vgpr temp →
    TypedResult (divideCode target element high dst a b temp p) r dst ((List.range 7).map (temp + ·))
      ([vccReg, vccReg + 1] ++ (List.range 4).map (p + ·)) fun lane value =>
        Quotient target element high (r.vsrc lane a) (r.vsrc lane b) value

def packedDivide (target : Target) (element : Element) (dst : Nat) (a b : VSrc) (temp p : Nat) : List Instr :=
  divideCode target element false (temp + 7) a b temp p ++ (divideCode target element true (temp + 8) a b temp p ++
    [.vop2 .and (temp + 7) (.scalar (.lit 0xffff)) (.vgpr (temp + 7)),
      .vop3 .lshlOr dst (.vgpr (temp + 8)) (.scalar (.lit 16)) (.vgpr (temp + 7))])

/-- `.f16x2` and `.bf16x2`. -/
def PackedDivideExpected : Prop :=
  ∀ (target : Target) (element : Element) (dst : Nat) (a b : VSrc) (temp p : Nat) (r : Regs), element = .f16 ∨ element = .bf16 →
    p + 4 ≤ vccReg → (dst < temp ∨ temp + 9 ≤ dst) →
    (∀ index : Nat, VSrc.vgpr index ∈ [a, b] → index < temp ∨ temp + 9 ≤ index) →
    (∀ index : Nat, VSrc.scalar (.reg index) ∈ [a, b] → (index < p ∨ p + 4 ≤ index) ∧ index ≠ vccReg ∧ index ≠ vccReg + 1) →
    TypedResult (packedDivide target element dst a b temp p) r dst ((List.range 9).map (temp + ·))
      ([vccReg, vccReg + 1] ++ (List.range 4).map (p + ·)) fun lane value =>
        ∀ high, Quotient target element high (r.vsrc lane a) (r.vsrc lane b) (halfWord value high)

/-- For `.f16` the binary32 quotient is within `divisionUnit` of the exact one for all finite operands that are not zero, on
an accurate device. -/
def HalfQuotientExpected : Prop :=
  ∀ target, Approximate (device target) → ∀ (a b x y : Word) (high s t : Bool) (m n : ℚ),
    halfValue .f16 a high = .finite s m → halfValue .f16 b high = .finite t n → m ≠ 0 → n ≠ 0 →
    decode x = halfValue .f16 a high → decode y = halfValue .f16 b high →
    let exact := F32.signed s m / F32.signed t n
    ∃ q, F32.number? (divisionSequence target x y) = some q ∧ |q - exact| ≤ divisionUnit * |exact|

end AMDGPU.Lowering.Rows
