import AMDGPU.Lowering.Instr.OnceRowsSpec

/-!
`add`, `sub`, `mul` and `fma` against exact arithmetic on the extended number line. The PTX semantics computes there, has one
zero, does not round, and calls a NaN operand or result an error. `tests/amdgpu/PtxFloat.lean` proves that the operations
below are those of the PTX semantics on the numbers that the operand registers hold.

Every result is the exact one rounded once to the type. So it is the exact result where the type has it.
-/

namespace AMDGPU

open Spec.Numerics (FloatFormat)

/-- The number line with both infinities. Both zeros of a format are 0. -/
abbrev Line := WithBot (WithTop ℚ)

namespace Line

def number (x : ℚ) : Line := ((x : WithTop ℚ) : WithBot (WithTop ℚ))

/-- The infinity of a sign. -/
def infinity (positive : Bool) : Line := if positive then ⊤ else ⊥

def neg (a : Line) : Line :=
  match (a : Option (Option ℚ)) with
  | some (some x) => number (-x)
  | some none => ⊥
  | none => ⊤

/-- Two infinities of different signs have no sum. -/
def add (a b : Line) : Option Line :=
  match (a : Option (Option ℚ)), (b : Option (Option ℚ)) with
  | some (some x), some (some y) => some (number (x + y))
  | none, some none | some none, none => none
  | none, _ | _, none => some ⊥
  | some none, _ | _, some none => some ⊤

def sub (a b : Line) : Option Line := add a (neg b)

/-- Zero and an infinity have no product. -/
def mul (a b : Line) : Option Line :=
  match (a : Option (Option ℚ)), (b : Option (Option ℚ)) with
  | some (some x), some (some y) => some (number (x * y))
  | some (some c), i | i, some (some c) => if c = 0 then none else some (infinity ((i matches some none) == decide (0 < c)))
  | i, j => some (infinity (i == j))

/-- `a * b + c`, without rounding in between. -/
def fma (a b c : Line) : Option Line := (mul a b).bind (add · c)

/-- `.sat`. -/
def sat (a : Line) : Line :=
  match (a : Option (Option ℚ)) with
  | some (some x) => number (max 0 (min 1 x))
  | some none => number 1
  | none => number 0

/-- `value` is `ideal` rounded once in `format`, to nearest with ties to even. A number that rounds to more than the largest
one of the format gives the infinity of its sign, and an infinity stays. -/
def RoundedTo (format : FloatFormat) (ideal : Line) (value : Value) : Prop :=
  match (ideal : Option (Option ℚ)) with
  | some (some x) =>
    if |format.round x| ≤ format.maxFinite then F32.order value = some (number (format.round x)) else value = .inf (x < 0)
  | some none => value = .inf false
  | none => value = .inf true

end Line

namespace Lowering.Rows

def Element.format : Element → FloatFormat
  | .f32 => .fp32
  | .f16 => .fp16
  | .bf16 => .bf16
  | .f64 => F64.format

/-- The exact result. It is `none` if an operand of the operation is a NaN, for an infinity times 0, and for a sum of two
infinities of different signs. Only `fma` reads `c`. -/
def ElementOp.ideal (op : ElementOp) (a b c : Value) : Option Line := do
  let a ← F32.order a
  let b ← F32.order b
  match op with
  | .fma => Line.fma a b (← F32.order c)
  | .add => Line.add a b
  | .sub => Line.sub a b
  | .mul => Line.mul a b

/-- `value` is the result of an instruction whose exact result is `ideal`. Where the exact result does not exist, the value is a
NaN. There PTX has an error, and `.sat` has no value to clamp, so nothing is said about it. -/
def Element.Result (element : Element) (sat : Bool) (ideal : Option Line) (value : Value) : Prop :=
  match ideal, sat with
  | some exact, false => exact.RoundedTo element.format value
  | some exact, true => exact.sat.RoundedTo element.format value
  | none, false => value = .nan
  | none, true => True

/-- A result that the type can hold is not changed: the register holds a code of it. -/
def RoundedHeldExpected : Prop :=
  ∀ (element : Element) (ideal : Line) (value : Value) (low high : Word),
    F32.order (element.value low high) = some ideal → ideal.RoundedTo element.format value → F32.order value = some ideal

/-- `.f32`. The instruction itself clamps the result of `.sat`. -/
def ElementOp.word (op : ElementOp) (target : Target) (sat : Bool) (dst : Nat) (a b c : VSrc) : Instr :=
  let two (operation : FOp2) (negative : Bool) : Instr :=
    if sat then .fclamp2 target operation dst ⟨a, false⟩ ⟨b, negative⟩ else .fop2 target operation dst ⟨a, false⟩ ⟨b, negative⟩
  match op with
  | .fma =>
    if sat then .fclamp3 target .fma dst ⟨a, false⟩ ⟨b, false⟩ ⟨c, false⟩
    else .fop3 target .fma dst ⟨a, false⟩ ⟨b, false⟩ ⟨c, false⟩
  | .add => two .add false
  | .sub => two .add true
  | .mul => two .mul false

def IdealWordExpected : Prop :=
  ∀ (target : Target) (op : ElementOp) (sat : Bool) (dst : Nat) (a b c : VSrc) (r : Regs),
    FloatResult [op.word target sat dst a b c] r dst [] fun lane value =>
      let read (source : VSrc) := F32.decode (r.vsrc lane source)
      Element.f32.Result sat (op.ideal (read a) (read b) (read c)) (F32.decode value)

/-- `fma.f32.f16` and `fma.f32.bf16`. Both factors are widened exactly, and the result of `.sat` is clamped afterwards. -/
def mixedWord (target : Target) (element : Element) (sat : Bool) (dst temp : Nat) (a b c : VSrc) : List Instr :=
  (match element with
    | .f16 => fmaHalf target dst temp a b c
    | _ => fmaMix target dst temp a b c) ++
  if sat then
    [.fop2 target .max dst ⟨.vgpr dst, false⟩ ⟨.scalar (.lit 0), false⟩,
      .fop2 target .min dst ⟨.vgpr dst, false⟩ ⟨.scalar (.lit 0x3f800000), false⟩]
  else []

def IdealMixedExpected : Prop :=
  ∀ (target : Target) (element : Element) (sat : Bool) (dst temp : Nat) (a b c : VSrc) (r : Regs),
    element = .f16 ∨ element = .bf16 → b ≠ .vgpr temp → c ≠ .vgpr temp → c ≠ .vgpr (temp + 1) →
    TypedResult (mixedWord target element sat dst temp a b c) r dst [temp, temp + 1] [] fun lane value =>
      Element.f32.Result sat (ElementOp.fma.ideal (element.value (r.vsrc lane a) 0) (element.value (r.vsrc lane b) 0)
        (F32.decode (r.vsrc lane c))) (F32.decode value)

/-- `.f64`, with the registers of `ElementArithmeticExpected`. An operand is a low and a high word. -/
def IdealDoubleExpected : Prop :=
  ∀ (target : Target) (op : ElementOp) (sat : Bool) (dst : Nat) (a b c : VSrc × VSrc) (temp p : Nat) (r : Regs),
    p + 4 ≤ execReg → (dst + 1 < temp ∨ temp + 8 ≤ dst) →
    (∀ index : Nat, VSrc.vgpr index ∈ [a.1, a.2, b.1, b.2, c.1, c.2] → index < temp ∨ temp + 8 ≤ index) →
    (∀ index : Nat, VSrc.scalar (.reg index) ∈ [a.1, a.2, b.1, b.2, c.1, c.2] → index < p ∨ p + 4 ≤ index) →
    ∃ (r' : Regs) (low high : Fin 64 → Word), Run (elementCode target op .f64 sat dst a b c temp p) r r' ∧
      Writes r r' dst low ∧ Writes r r' (dst + 1) high ∧
      (∀ lane : Fin 64, r.exec[lane] = true →
        let read (source : VSrc × VSrc) := F64.decode (r.vsrc lane source.2 ++ r.vsrc lane source.1)
        Element.f64.Result sat (op.ideal (read a) (read b) (read c)) (F64.decode (high lane ++ low lane))) ∧
      Keeps r r' ([dst, dst + 1] ++ (List.range 8).map (temp + ·)) ((List.range 4).map (p + ·))

/-- `.f32x2`. -/
def IdealPairExpected : Prop :=
  ∀ (target : Target) (op : ElementOp) (sat : Bool) (dst : Nat) (a b c : VSrc × VSrc) (r : Regs),
    ∃ (r' : Regs) (low high : Fin 64 → Word), Run (pairCodeOf target op sat dst a b c) r r' ∧
      Writes r r' dst low ∧ Writes r r' (dst + 1) high ∧
      (∀ lane : Fin 64, r.exec[lane] = true → ∀ upper : Bool,
        let read (source : VSrc × VSrc) := F32.decode (r.vsrc lane (if upper then source.2 else source.1))
        Element.f32.Result sat (op.ideal (read a) (read b) (read c)) (F32.decode (if upper then high lane else low lane))) ∧
      Keeps r r' [dst, dst + 1] []

/-- `.f16` and `.bf16`. -/
def IdealShortExpected : Prop :=
  ∀ (op : ElementOp) (target : Target) (element : Element) (sat : Bool) (temp p : Nat), element = .f16 ∨ element = .bf16 →
    p + 4 ≤ vccReg →
    WordRow ((OnceOp.fused op).code target element sat temp p) (OnceOp.fused op).arity ((List.range 28).map (temp + ·))
      ([vccReg, vccReg + 1] ++ (List.range 4).map (p + ·)) fun operands value =>
        let read (index : Nat) := (operands.map (element.value · 0)).getD index .nan
        element.Result sat (op.ideal (read 0) (read 1) (read 2)) (element.value value 0)

/-- `.f16x2` and `.bf16x2`, on both halves. -/
def IdealPackedExpected : Prop :=
  ∀ (op : ElementOp) (target : Target) (element : Element) (sat : Bool) (dst hold temp p : Nat) (sources : List VSrc) (r : Regs),
    element = .f16 ∨ element = .bf16 → p + 4 ≤ vccReg → sources.length = (OnceOp.fused op).arity →
    hold + 5 ≤ temp → (dst < hold ∨ temp + 28 ≤ dst) →
    (∀ index : Nat, VSrc.vgpr index ∈ sources → index < hold ∨ temp + 28 ≤ index) →
    (∀ index : Nat, VSrc.scalar (.reg index) ∈ sources → index ∉ [vccReg, vccReg + 1] ++ (List.range 4).map (p + ·)) →
    TypedResult (halvesRow ((OnceOp.fused op).code target element sat temp p) dst hold sources) r dst
      ((List.range 5).map (hold + ·) ++ (List.range 28).map (temp + ·)) ([vccReg, vccReg + 1] ++ (List.range 4).map (p + ·))
      fun lane value => ∀ high : Bool,
        let read (index : Nat) :=
          (sources.map fun source => element.value (halfWord (r.vsrc lane source) high) 0).getD index .nan
        element.Result sat (op.ideal (read 0) (read 1) (read 2)) (element.value (halfWord value high) 0)

end Lowering.Rows

end AMDGPU
