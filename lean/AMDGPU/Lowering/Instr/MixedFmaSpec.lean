import AMDGPU.Lowering.Instr.DoubleSpec
import AMDGPU.Lowering.Instr.ElementRowsSpec

/-!
`fma{.sat}.t.s` for every pair of float types. PTX prints it for `.f32.f16` and `.f32.bf16`, which
`FmaHalfExpected` and `FloatFmaMixExpected` do with one rounding. `PtxSem` accepts any `t` and `s` and reads the
low element of a packed type. The sequence here widens every operand to binary64, which is exact, computes there
and rounds the result to `t`.
-/

namespace AMDGPU.Lowering.Rows

/-- The type of the element that is read or written. `.f16x2`, `.bf16x2` and `.f32x2` use their low element, whose
bits are those of `f16`, `bf16` and `f32`. -/
inductive Element | f32 | f16 | bf16 | f64
  deriving DecidableEq, Repr

def Element.value (element : Element) (low high : Word) : Value :=
  match element with
  | .f32 => F32.decode low
  | .f16 => F16.decode (half low false)
  | .bf16 => F32.decodeBf16 (half low false)
  | .f64 => F64.decode (high ++ low)

/-- The element in the pair `temp`, widened to binary64. -/
def widenElement (target : Target) (element : Element) (temp : Nat) (low high : VSrc) : List Instr :=
  match element with
  | .f32 => [.cvtF64F32 target false temp low]
  | .f16 => [.fop1 target .cvtF32F16 temp ⟨low, false⟩, .cvtF64F32 target false temp (.vgpr temp)]
  | .bf16 => [.vop2 .lshlrev temp (.scalar (.lit 16)) low, .cvtF64F32 target false temp (.vgpr temp)]
  | .f64 => [.vop1 .mov temp low, .vop1 .mov (temp + 1) high]

/-- The number in the pair `temp` clamped to [0, 1], with the comparisons in the SGPR pair `p`. -/
def saturateDouble (temp p : Nat) : List Instr :=
  let one : VSrc := .scalar (.lit 0x3ff00000)
  let zero : VSrc := .scalar (.lit 0)
  [.vcmpLtF64 p ⟨.vgpr temp, false⟩ ⟨.scalar (.lit 0), false⟩,
    .vcndmask temp (.vgpr temp) zero p, .vcndmask (temp + 1) (.vgpr (temp + 1)) zero p,
    .vcmpLtF64 p ⟨.scalar (.lit 0x3ff0000000000000), false⟩ ⟨.vgpr temp, false⟩,
    .vcndmask temp (.vgpr temp) zero p, .vcndmask (temp + 1) (.vgpr (temp + 1)) one p]

/-- The first part of `RoundBf16Expected`, on both targets. -/
def roundPlacement (dst source temp p : Nat) : Placement :=
  { sources := [.vgpr source], predicates := [], dst, masks := [], temp, maskTemp := p }

def roundCode : Code := { steps := roundBf16 0 0 (.src 0), words := [.tmp 4] }

/-- The binary64 number in `temp` as an element of the register `dst`. -/
def narrowElement (target : Target) (element : Element) (dst temp p : Nat) : List Instr :=
  match element with
  | .f32 => [.cvtF32F64 target false dst ⟨.vgpr temp, false⟩]
  | .f16 => [.cvtF32F64 target false temp ⟨.vgpr temp, false⟩, .fop1 target .cvtF16F32 dst ⟨.vgpr temp, false⟩]
  | .bf16 => .cvtF32F64 target false temp ⟨.vgpr temp, false⟩ ::
      (roundPlacement dst temp (temp + 1) p).instrs roundCode
  | .f64 => [.vop1 .mov dst (.vgpr temp), .vop1 .mov (dst + 1) (.vgpr (temp + 1))]

/-- `low` and `high` hold the binary64 value `wide` as an element. A narrower type rounds it. The types of 16 bits
round it to binary32 first. -/
def Element.Holds (element : Element) (wide : Value) (low high : Word) : Prop :=
  let word := (Exact.of wide).round F32.rounded
  match element with
  | .f64 => F64.decode (high ++ low) = wide
  | .f32 => F32.decode low = word
  | .f16 => F16.decode (half low false) = F16.roundValue word
  | .bf16 => ∃ code : Word, F32.decode code = word ∧ RoundsToBf16 code (half low false)

/-- A number clamped to [0, 1]. PTX leaves a NaN undefined. -/
def Clamped (before after : Value) : Prop :=
  ∀ p, F32.order before = some p →
    F32.order after = some ((p ⊔ ((0 : ℚ) : WithTop ℚ)) ⊓ ((1 : ℚ) : WithTop ℚ))

/-- Two operands of type `s` and one of type `t`, each a low and a high word. -/
structure MixedFma where
  t : Element
  s : Element
  sat : Bool
  dst : Nat
  a : VSrc × VSrc
  b : VSrc × VSrc
  c : VSrc × VSrc

namespace MixedFma

def code (op : MixedFma) (target : Target) (temp p : Nat) : List Instr :=
  widenElement target op.s temp op.a.1 op.a.2 ++ (widenElement target op.s (temp + 2) op.b.1 op.b.2 ++
    (widenElement target op.t (temp + 4) op.c.1 op.c.2 ++
      ([.f64 target .fma temp ⟨.vgpr temp, false⟩ ⟨.vgpr (temp + 2), false⟩ ⟨.vgpr (temp + 4), false⟩] ++
        ((if op.sat then saturateDouble temp p else []) ++ narrowElement target op.t op.dst temp p))))

def operands (op : MixedFma) : List VSrc := [op.a.1, op.a.2, op.b.1, op.b.2, op.c.1, op.c.2]

end MixedFma

/-- Eight temporaries from `temp` and two SGPR pairs from `p`. The result may be any operand. -/
def MixedFmaExpected : Prop :=
  ∀ (target : Target) (op : MixedFma) (temp p : Nat) (r : Regs), p + 4 ≤ execReg →
    (op.dst + 1 < temp ∨ temp + 8 ≤ op.dst) →
    (∀ index : Nat, VSrc.vgpr index ∈ op.operands → index < temp ∨ temp + 8 ≤ index) →
    (∀ index : Nat, VSrc.scalar (.reg index) ∈ op.operands → index < p ∨ p + 4 ≤ index) →
    ∃ (r' : Regs) (low high : Fin 64 → Word), Run (op.code target temp p) r r' ∧
      Writes r r' op.dst low ∧ (op.t = .f64 → Writes r r' (op.dst + 1) high) ∧
      (∀ lane : Fin 64, r.exec[lane] = true → ∃ value : Value,
        let read (element : Element) (source : VSrc × VSrc) :=
          element.value (r.vsrc lane source.1) (r.vsrc lane source.2)
        let sum := (Exact.fma (read op.s op.a) (read op.s op.b) (read op.t op.c)).round F64.rounded
        (if op.sat then Clamped sum value else value = sum) ∧ op.t.Holds value (low lane) (high lane)) ∧
      Keeps r r' ((if op.t = .f64 then [op.dst, op.dst + 1] else [op.dst]) ++ (List.range 8).map (temp + ·))
        ((List.range 4).map (p + ·))

end AMDGPU.Lowering.Rows
