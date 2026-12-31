import AMDGPU.Lowering.Instr.UnaryRowsSpec
import AMDGPU.Symbolic.SymTerm

/-!
The functions of `PtxSem.FUn` that have no single instruction, and those whose instruction flushes denormal operands: `exp`,
`log`, `tanh`, and `lg2`, `sqrt` and `rsqrt` for every positive operand. An operand below the normal range is scaled by
`2 ^ 32` first, as the compiler does for `log`. `exp` and `log` are the sequences that `Term.readMath` recognizes.
-/

namespace AMDGPU.Lowering.Rows

open F32 (decode)
open Symbolic (log2eCode ln2Code)

inductive MathRow | exp | log2 | log | sqrt | rsqrt | tanh
  deriving DecidableEq, Repr

/-- Ten, one fifth, minus one third and minus two. -/
def tenCode : Word := 0x41200000
def fifthCode : Word := 0x3e4ccccd
def minusThirdCode : Word := 0xbeaaaaab
def minusTwoCode : Word := 0xc0000000

/-- A root of a denormal operand is taken of `x * 2 ^ 32`, and `back` undoes the scale. -/
def scaledRoot (target : Target) (op : ApproxOp) (back x : Word) : Word :=
  let small := F32.less x 0x00800000
  F32.ldexp target (op.eval target (F32.ldexp target x (if small then 32 else 0))) (if small then back else 0)

/-- `tanh` of a magnitude up to about one fifth is `m - m ^ 3 / 3`. Above it is `1 - 2 / (e ^ (2 m) + 1)`, where `m` is limited
to 10. A NaN takes the first way. -/
def tanhMagnitude (target : Target) (m : Word) : Word :=
  let limited := if F32.less m tenCode then m else tenCode
  let power := ApproxOp.exp.eval target (F32.mul target log2eCode (F32.add target limited limited))
  let high := F32.fma target minusTwoCode (ApproxOp.rcp.eval target (F32.add target power 0x3f800000)) 0x3f800000
  let low := F32.mul target m (F32.fma target minusThirdCode (F32.mul target m m) 0x3f800000)
  if F32.less fifthCode m then high else low

/-- The result in binary32. -/
def MathRow.eval (op : MathRow) (target : Target) (x : Word) : Word :=
  match op with
  | .exp => Symbolic.MathOp.exp.eval target [x]
  | .log2 => Symbolic.log2Sequence target x
  | .log => Symbolic.MathOp.log.eval target [x]
  | .sqrt => scaledRoot target .sqrt (-16) x
  | .rsqrt => scaledRoot target .rsq 16 x
  | .tanh => VOp3.bfi.eval 0x7fffffff (tanhMagnitude target (0x7fffffff &&& x)) x

/-- The operand and the result are in `x`. Temporaries: three registers after `x`, and one SGPR pair. -/
def MathRow.code (op : MathRow) (target : Target) (x p : Nat) : List Instr :=
  let read (register : Nat) : FSrc := ⟨.vgpr register, false⟩
  let lit (word : Word) : VSrc := .scalar (.lit word)
  let float (word : Word) : FSrc := ⟨lit word, false⟩
  let scaled (op : ApproxOp) : List Instr :=
    [.vcmp .gtF32 p (lit 0x00800000) (.vgpr x), .vcndmask (x + 1) (lit 0) (lit 32) p,
      .fop2 target .ldexp x (read x) (read (x + 1)), .approx target op x (.vgpr x)]
  let log2 := scaled .log ++ [.vcndmask (x + 1) (lit 0) (lit 0x42000000) p, .fop2 target .add x (read x) ⟨.vgpr (x + 1), true⟩]
  let root (op : ApproxOp) (back : Word) := scaled op ++
    [.vcndmask (x + 1) (lit 0) (lit back) p, .fop2 target .ldexp x (read x) (read (x + 1))]
  match op with
  | .exp => [.fop2 target .mul x (float log2eCode) (read x), .approx target .exp x (.vgpr x)]
  | .log2 => log2
  | .log => log2 ++ [.fop2 target .mul x (float ln2Code) (read x)]
  | .sqrt => root .sqrt (-16)
  | .rsqrt => root .rsq 16
  | .tanh =>
    [.vop2 .and (x + 1) (lit 0x7fffffff) (.vgpr x),
      .vcmp .gtF32 p (lit tenCode) (.vgpr (x + 1)), .vcndmask (x + 2) (lit tenCode) (.vgpr (x + 1)) p,
      .fop2 target .add (x + 2) (read (x + 2)) (read (x + 2)), .fop2 target .mul (x + 2) (float log2eCode) (read (x + 2)),
      .approx target .exp (x + 2) (.vgpr (x + 2)), .fop2 target .add (x + 2) (read (x + 2)) (float 0x3f800000),
      .approx target .rcp (x + 2) (.vgpr (x + 2)),
      .fop3 target .fma (x + 2) (float minusTwoCode) (read (x + 2)) (float 0x3f800000),
      .fop2 target .mul (x + 3) (read (x + 1)) (read (x + 1)),
      .fop3 target .fma (x + 3) (float minusThirdCode) (read (x + 3)) (float 0x3f800000),
      .fop2 target .mul (x + 3) (read (x + 1)) (read (x + 3)),
      .vcmp .gtF32 p (.vgpr (x + 1)) (lit fifthCode), .vcndmask (x + 2) (.vgpr (x + 3)) (.vgpr (x + 2)) p,
      .vop3 .bfi x (lit 0x7fffffff) (.vgpr (x + 2)) (.vgpr x)]

def mathCode (target : Target) (op : MathRow) (element : Element) (high : Bool) (dst : Nat) (a : VSrc) (temp p : Nat) : List Instr :=
  loadElement target element temp a high ++ (op.code target temp p ++ storeElement target element dst temp (temp + 1) p)

/-- `x` is the operand in binary32, exact, and `value` is the result of the sequence in the type. -/
def MathValue (target : Target) (op : MathRow) (element : Element) (high : Bool) (a value : Word) : Prop :=
  ∃ x : Word, decode x = halfValue element a high ∧ element.Rounds (op.eval target x) value

/-- `.f32`, `.f16` and `.bf16`. Six temporaries from `temp` and two SGPR pairs from `p`. -/
def MathElementExpected : Prop :=
  ∀ (target : Target) (op : MathRow) (element : Element) (high : Bool) (dst : Nat) (a : VSrc) (temp p : Nat) (r : Regs),
    element ≠ .f64 → (element = .f32 → high = false) → p + 4 ≤ execReg → (dst < temp ∨ temp + 6 ≤ dst) →
    TypedResult (mathCode target op element high dst a temp p) r dst ((List.range 6).map (temp + ·))
      ((List.range 4).map (p + ·)) fun lane value => MathValue target op element high (r.vsrc lane a) value

def packedMath (target : Target) (op : MathRow) (element : Element) (dst : Nat) (a : VSrc) (temp p : Nat) : List Instr :=
  mathCode target op element false (temp + 6) a temp p ++ (mathCode target op element true (temp + 7) a temp p ++
    [.vop2 .and (temp + 6) (.scalar (.lit 0xffff)) (.vgpr (temp + 6)),
      .vop3 .lshlOr dst (.vgpr (temp + 7)) (.scalar (.lit 16)) (.vgpr (temp + 6))])

/-- `.f16x2` and `.bf16x2`. -/
def PackedMathExpected : Prop :=
  ∀ (target : Target) (op : MathRow) (element : Element) (dst : Nat) (a : VSrc) (temp p : Nat) (r : Regs),
    element = .f16 ∨ element = .bf16 → p + 4 ≤ execReg → (dst < temp ∨ temp + 8 ≤ dst) →
    (∀ index : Nat, a = .vgpr index → index < temp ∨ temp + 8 ≤ index) →
    (∀ index : Nat, a = .scalar (.reg index) → index < p ∨ p + 4 ≤ index) →
    TypedResult (packedMath target op element dst a temp p) r dst ((List.range 8).map (temp + ·))
      ((List.range 4).map (p + ·)) fun lane value =>
        ∀ high, MathValue target op element high (r.vsrc lane a) (halfWord value high)

/-- `bits` is a number within `bound` of `exact`. -/
def NumberNear (bits : Word) (exact bound : ℝ) : Prop := ∃ r : ℚ, F32.number? bits = some r ∧ |(r : ℝ) - exact| ≤ bound

/-- How far a result in binary32 is from the function, for every operand on which `PtxSem` defines it, denormal and infinite
ones included, where the result is in the range of binary32. `exp` ends at 88. -/
def MathRow.Near (op : MathRow) (x value : Word) : Prop :=
  match op with
  | .exp => (∀ v, F32.number? x = some v → v ≤ 88 → |v| ≤ 2 ^ (20 : ℕ) →
      NumberNear value (Real.exp v) ((|(v : ℝ)| + 1) * 2 ^ (-22 : ℤ) * Real.exp v + 2 ^ (-126 : ℤ))) ∧
      (decode x = .inf true → decode value = .finite false 0) ∧ (decode x = .inf false → decode value = .inf false)
  | .log2 => (∀ v, F32.number? x = some v → 0 < v →
      NumberNear value (Real.logb 2 v) (2 ^ (-22 : ℤ) * |Real.logb 2 v| + 2 ^ (-125 : ℤ))) ∧
      (∀ s, decode x = .finite s 0 → decode value = .inf true) ∧ (decode x = .inf false → decode value = .inf false)
  | .log => (∀ v, F32.number? x = some v → 0 < v →
      NumberNear value (Real.log v) (2 ^ (-21 : ℤ) * |Real.log v| + 2 ^ (-125 : ℤ))) ∧
      (∀ s, decode x = .finite s 0 → decode value = .inf true) ∧ (decode x = .inf false → decode value = .inf false)
  | .sqrt => (∀ v, F32.number? x = some v → 0 < v → NumberNear value (Real.sqrt v) (2 ^ (-23 : ℤ) * Real.sqrt v)) ∧
      (∀ s, decode x = .finite s 0 → decode value = .finite s 0) ∧ (decode x = .inf false → decode value = .inf false)
  | .rsqrt => (∀ v, F32.number? x = some v → 0 < v → NumberNear value (1 / Real.sqrt v) (2 ^ (-23 : ℤ) * (1 / Real.sqrt v))) ∧
      (∀ s, decode x = .finite s 0 → decode value = .inf s) ∧ (decode x = .inf false → decode value = .finite false 0)
  | .tanh => (∀ v, F32.number? x = some v → NumberNear value (Real.tanh v) (2 ^ (-12 : ℤ) * |Real.tanh v| + 2 ^ (-148 : ℤ))) ∧
      (∀ negative, decode x = .inf negative → NumberNear value (if negative then -1 else 1) (2 ^ (-12 : ℤ))) ∧
      (decode x = .nan → decode value = .nan)

/-- On a device that is as accurate as the manual says. PTX documents a relative error of `2 ^ (-11)` for `tanh.approx.f32`. -/
def MathNearExpected : Prop :=
  ∀ target, Approximate (device target) → ApproximateRoot (device target) → ∀ (op : MathRow) (x : Word), op.Near x (op.eval target x)

end AMDGPU.Lowering.Rows
