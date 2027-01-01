import AMDGPU.Lowering.Instr.ElementArithmeticSpec
import AMDGPU.Lowering.Instr.ExactDivideSpec
import AMDGPU.Lowering.Instr.PairRowsSpec

/-!
`add`, `sub`, `mul`, `fma` and `div` of `.f16`, `.bf16`, `.f16x2` and `.bf16x2`, and `div` of `.f32` and `.f32x2`: the exact
result rounded once.

The sequences compute in binary64. The operands and a product of two of them are exact there, a sum is not. A rounded sum can
be a number in the middle between two numbers of the result while the exact sum is next to it. So the sequence also finds on
which side of its rounding the exact sum is. `roundOdd` turns the rounded sum into a binary32 code whose last bit is set unless
it is exact, and the side corrects the codes that only looked exact. A quotient of two numbers of up to 24 bits is never that
close to a middle, so the rounded quotient needs no such step.
-/

namespace AMDGPU

/-- The exact result of an operation as a value. -/
def Exact.value : Exact → Value
  | .nan => .nan
  | .inf negative => .inf negative
  | .number exact zeroNegative => .finite (if exact = 0 then zeroNegative else exact < 0) |exact|

/-- `code` with the last bit set where the exact number is `above` or `below` it. An even code that is too large in magnitude
first becomes the next smaller one. -/
def F32.sticky (code : Word) (above below : Bool) : Word :=
  let inward := if code.getLsbD 31 then above else below
  (code - if inward then 1 else 0) ||| if above || below then 1 else 0

namespace Lowering.Rows

/-- The sum of the pairs `temp + 8` and `temp + 10` in the pair `temp`. The register `temp + 12` tells whether the exact sum is
above the rounded one, and `temp + 13` whether it is below. One of the two differences is exact, and the other cannot mislead. -/
def sumCode (target : Target) (temp p : Nat) : List Instr :=
  let read (register : Nat) : FSrc64 := ⟨.vgpr register, false⟩
  let minus (register : Nat) : FSrc64 := ⟨.vgpr register, true⟩
  let zero : FSrc64 := ⟨.scalar (.lit 0), false⟩
  let none_ : VSrc := .scalar (.lit 0)
  let one : VSrc := .scalar (.lit 1)
  [.f64 target .add temp (read (temp + 8)) (read (temp + 10)) zero,
    .f64 target .add (temp + 2) (read temp) (minus (temp + 10)) zero,
    .f64 target .add (temp + 4) (read temp) (minus (temp + 8)) zero,
    .vcmpLtF64 p (read (temp + 2)) (read (temp + 8)),
    .vcndmask (temp + 12) none_ one p,
    .vcmpLtF64 p (read (temp + 4)) (read (temp + 10)),
    .vcndmask (temp + 12) (.vgpr (temp + 12)) one p,
    .vcmpLtF64 p (read (temp + 8)) (read (temp + 2)),
    .vcndmask (temp + 13) none_ one p,
    .vcmpLtF64 p (read (temp + 10)) (read (temp + 4)),
    .vcndmask (temp + 13) (.vgpr (temp + 13)) one p]

/-- `F32.sticky` of the code in `temp + 5`, in place. -/
def stickyCode (temp p : Nat) : List Instr :=
  [.vcmp (.i32 .lt) p (.vgpr (temp + 5)) (.scalar (.lit 0)),
    .vcndmask (temp + 4) (.vgpr (temp + 13)) (.vgpr (temp + 12)) p,
    .vop2 .subU32 (temp + 5) (.vgpr (temp + 5)) (.vgpr (temp + 4)),
    .vop2 .or (temp + 4) (.vgpr (temp + 12)) (.vgpr (temp + 13)),
    .vop2 .or (temp + 5) (.vgpr (temp + 5)) (.vgpr (temp + 4))]

/-- `a * b + c` for an element of 16 bits, with fourteen temporaries from `temp` and two SGPR pairs from `p`. -/
def fusedOnce (target : Target) (element : Element) (sat : Bool) (dst : Nat) (a b c : VSrc) (temp p : Nat) : List Instr :=
  let none_ : VSrc := .scalar (.lit 0)
  let word : FSrc := ⟨.vgpr (temp + 5), false⟩
  widenElement target element temp a none_ ++ (widenElement target element (temp + 8) b none_ ++
    (widenElement target element (temp + 10) c none_ ++
      ([.f64 target .mul (temp + 8) ⟨.vgpr temp, false⟩ ⟨.vgpr (temp + 8), false⟩ ⟨.scalar (.lit 0), false⟩] ++
        (sumCode target temp p ++ (roundOdd target temp p ++ (stickyCode temp p ++
          ((if sat then
              [.fop2 target .max (temp + 5) word ⟨none_, false⟩, .fop2 target .min (temp + 5) word ⟨.scalar (.lit 0x3f800000), false⟩]
            else []) ++
            storeElement target element dst (temp + 5) (temp + 6) p)))))))

/-- `a / b`, with 28 temporaries from `temp` and two SGPR pairs from `p`. -/
def dividedOnce (target : Target) (element : Element) (sat : Bool) (dst : Nat) (a b : VSrc) (temp p : Nat) : List Instr :=
  let none_ : VSrc := .scalar (.lit 0)
  widenElement target element temp a none_ ++ (widenElement target element (temp + 2) b none_ ++
    (divideExact target temp temp (temp + 2) (temp + 4) p ++
      ((if sat then saturateDouble temp p else []) ++ narrowOnce target element dst temp p)))

/-- `value` holds the exact result, rounded once, or with `sat` the exact result clamped to [0, 1]. -/
def Element.Once (element : Element) (sat : Bool) (result : Exact) (value : Word) : Prop :=
  ∃ exact : Value, (if sat then Clamped result.value exact else exact = result.value) ∧ element.HoldsOnce exact value

/-- `add`, `sub`, `mul`, `fma` and `div` on one element. -/
inductive OnceOp
  | fused (op : ElementOp)
  | div
  deriving DecidableEq, Repr

def OnceOp.arity : OnceOp → Nat
  | .fused .fma => 3
  | _ => 2

def OnceOp.exact (op : OnceOp) (operands : List Value) : Exact :=
  let operand (index : Nat) := operands.getD index .nan
  match op with
  | .fused op => op.exact (operand 0) (operand 1) (operand 2)
  | .div => F64.exactDivision (operand 0) (operand 1)

def OnceOp.code (op : OnceOp) (target : Target) (element : Element) (sat : Bool) (temp p dst : Nat) (sources : List VSrc) : List Instr :=
  let operand (index : Nat) := sources.getD index (.scalar (.lit 0))
  match op with
  | .fused op =>
    let parts := op.fused (fun value => .scalar (.lit (element.constant value).1)) (operand 0) (operand 1) (operand 2)
    fusedOnce target element sat dst parts.1 parts.2.1 parts.2.2 temp p
  | .div => dividedOnce target element sat dst (operand 0) (operand 1) temp p

/-- `.f32` has instructions that round once for the first four operations. -/
def OnceOp.Covers (op : OnceOp) (element : Element) : Prop :=
  element = .f16 ∨ element = .bf16 ∨ op = .div ∧ element = .f32

/-- The result of every row is the exact result rounded once, for all operands. Only `div` depends on the accuracy of
`V_RCP_F64`. -/
def OnceRowExpected : Prop :=
  ∀ (op : OnceOp) (target : Target) (element : Element) (sat : Bool) (temp p : Nat), op.Covers element → p + 4 ≤ vccReg →
    (op = .div → ApproximateDouble (device target)) →
    WordRow (op.code target element sat temp p) op.arity ((List.range 28).map (temp + ·)) ([vccReg, vccReg + 1] ++ (List.range 4).map (p + ·))
      fun operands value => element.Once sat (op.exact (operands.map (element.value · 0))) value

/-- The same row on both halves of packed operands. The upper halves of the operands go to `hold + 2` and up, and the results
wait in `hold` and `hold + 1`. -/
def halvesRow (code : Nat → List VSrc → List Instr) (dst hold : Nat) (sources : List VSrc) : List Instr :=
  let operand (index : Nat) := sources.getD index (.scalar (.lit 0))
  let sixteen : VSrc := .scalar (.lit 16)
  [.vop2 .lshrrev (hold + 2) sixteen (operand 0), .vop2 .lshrrev (hold + 3) sixteen (operand 1),
      .vop2 .lshrrev (hold + 4) sixteen (operand 2)] ++
    (code hold sources ++ (code (hold + 1) (((List.range 3).map (.vgpr <| hold + 2 + ·)).take sources.length) ++
      [.vop2 .and hold (.scalar (.lit 0xffff)) (.vgpr hold), .vop3 .lshlOr dst (.vgpr (hold + 1)) sixteen (.vgpr hold)]))

/-- `.f16x2` and `.bf16x2`, on both halves. -/
def PackedOnceExpected : Prop :=
  ∀ (op : OnceOp) (target : Target) (element : Element) (sat : Bool) (dst hold temp p : Nat) (sources : List VSrc) (r : Regs),
    element = .f16 ∨ element = .bf16 → p + 4 ≤ vccReg → (op = .div → ApproximateDouble (device target)) → sources.length = op.arity →
    hold + 5 ≤ temp → (dst < hold ∨ temp + 28 ≤ dst) →
    (∀ index : Nat, VSrc.vgpr index ∈ sources → index < hold ∨ temp + 28 ≤ index) →
    (∀ index : Nat, VSrc.scalar (.reg index) ∈ sources → index ∉ [vccReg, vccReg + 1] ++ (List.range 4).map (p + ·)) →
    TypedResult (halvesRow (op.code target element sat temp p) dst hold sources) r dst
      ((List.range 5).map (hold + ·) ++ (List.range 28).map (temp + ·)) ([vccReg, vccReg + 1] ++ (List.range 4).map (p + ·))
      fun lane value => ∀ high : Bool,
        element.Once sat (op.exact (sources.map fun source => element.value (halfWord (r.vsrc lane source) high) 0)) (halfWord value high)

/-- `div` of `.f32x2`, on both words. -/
def PairDivideExpected : Prop :=
  ∀ (target : Target) (sat : Bool) (dst hold temp p : Nat) (a b : VSrc × VSrc) (r : Regs), ApproximateDouble (device target) →
    p + 4 ≤ vccReg → hold + 2 ≤ temp → (dst + 1 < hold ∨ temp + 28 ≤ dst) →
    (∀ index : Nat, VSrc.vgpr index ∈ [a.1, b.1, a.2, b.2] → index < hold ∨ temp + 28 ≤ index) →
    (∀ index : Nat, VSrc.scalar (.reg index) ∈ [a.1, b.1, a.2, b.2] → index ∉ [vccReg, vccReg + 1] ++ (List.range 4).map (p + ·)) →
    ∃ (r' : Regs) (low high : Fin 64 → Word),
      Run (pairRow (OnceOp.div.code target .f32 sat temp p) dst hold [a.1, b.1] [a.2, b.2]) r r' ∧
      Writes r r' dst low ∧ Writes r r' (dst + 1) high ∧
      (∀ lane : Fin 64, r.exec[lane] = true → ∀ upper : Bool,
        let read (source : VSrc × VSrc) := F32.decode (r.vsrc lane (if upper then source.2 else source.1))
        Element.f32.Once sat (F64.exactDivision (read a) (read b)) (if upper then high lane else low lane)) ∧
      Keeps r r' ([dst, dst + 1, hold, hold + 1] ++ (List.range 28).map (temp + ·)) ([vccReg, vccReg + 1] ++ (List.range 4).map (p + ·))

end Lowering.Rows

end AMDGPU
