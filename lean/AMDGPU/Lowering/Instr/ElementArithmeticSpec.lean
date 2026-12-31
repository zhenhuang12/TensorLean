import AMDGPU.Lowering.Instr.MixedFmaSpec

/-!
`add`, `sub`, `mul` and `fma`, each with and without `.sat`, for every float type of PTX. The machine decodes no
arithmetic on binary16 or bfloat16, so these sequences compute in binary64. The first three are an `fma` with a
constant: `a * 1 + b`, `b * -1 + a` and `a * b + -0`, which agree with the operation on infinities, NaNs and signed
zeros too.

Results of 16 bits are rounded to binary64, to binary32 and then to the type, as `Element.Holds` says.
-/

namespace AMDGPU.Lowering.Rows

inductive ElementOp | fma | add | sub | mul
  deriving DecidableEq, Repr

/-- The exact result. `c` is used by `fma` only. -/
def ElementOp.exact (op : ElementOp) (a b c : Value) : Exact :=
  match op with
  | .fma => .fma a b c
  | .add => .add a b
  | .sub => .add a (F32.opposite b)
  | .mul => .mul a b

inductive FusedConstant | one | minusOne | minusZero
  deriving DecidableEq, Repr

def FusedConstant.value : FusedConstant → Value
  | .one => .finite false 1
  | .minusOne => .finite true 1
  | .minusZero => .finite true 0

/-- The low and the high word of a constant. A type of 16 bits has its code in both halves. -/
def Element.constant (element : Element) (constant : FusedConstant) : Word × Word :=
  match element, constant with
  | .f32, .one => (0x3f800000, 0)
  | .f32, .minusOne => (0xbf800000, 0)
  | .f32, .minusZero => (0x80000000, 0)
  | .f16, .one => (0x3c003c00, 0)
  | .f16, .minusOne => (0xbc00bc00, 0)
  | .f16, .minusZero => (0x80008000, 0)
  | .bf16, .one => (0x3f803f80, 0)
  | .bf16, .minusOne => (0xbf80bf80, 0)
  | .bf16, .minusZero => (0x80008000, 0)
  | .f64, .one => (0, 0x3ff00000)
  | .f64, .minusOne => (0, 0xbff00000)
  | .f64, .minusZero => (0, 0x80000000)

/-- Both factors and the summand. -/
def ElementOp.fused {Item : Type} (op : ElementOp) (constant : FusedConstant → Item) (a b c : Item) : Item × Item × Item :=
  match op with
  | .fma => (a, b, c)
  | .add => (a, constant .one, b)
  | .sub => (b, constant .minusOne, a)
  | .mul => (a, b, constant .minusZero)

/-- `add`, `sub`, `mul` and `fma` of `.f32`, `.f16`, `.bf16` and `.f64`. An operand is a low and a high word, and the high
word matters for `.f64` only. -/
def elementCode (target : Target) (op : ElementOp) (element : Element) (sat : Bool) (dst : Nat) (a b c : VSrc × VSrc)
    (temp p : Nat) : List Instr :=
  let constant (value : FusedConstant) : VSrc × VSrc :=
    (.scalar (.lit (element.constant value).1), .scalar (.lit (element.constant value).2))
  let parts := op.fused constant a b c
  MixedFma.code { t := element, s := element, sat, dst, a := parts.1, b := parts.2.1, c := parts.2.2 } target temp p

/-- Eight temporaries from `temp` and two SGPR pairs from `p`. The result may be any operand. -/
def ElementArithmeticExpected : Prop :=
  ∀ (target : Target) (op : ElementOp) (element : Element) (sat : Bool) (dst : Nat) (a b c : VSrc × VSrc) (temp p : Nat)
    (r : Regs), p + 4 ≤ execReg → (dst + 1 < temp ∨ temp + 8 ≤ dst) →
    (∀ index : Nat, VSrc.vgpr index ∈ [a.1, a.2, b.1, b.2, c.1, c.2] → index < temp ∨ temp + 8 ≤ index) →
    (∀ index : Nat, VSrc.scalar (.reg index) ∈ [a.1, a.2, b.1, b.2, c.1, c.2] → index < p ∨ p + 4 ≤ index) →
    ∃ (r' : Regs) (low high : Fin 64 → Word), Run (elementCode target op element sat dst a b c temp p) r r' ∧
      Writes r r' dst low ∧ (element = .f64 → Writes r r' (dst + 1) high) ∧
      (∀ lane : Fin 64, r.exec[lane] = true → ∃ value : Value,
        let read (source : VSrc × VSrc) := element.value (r.vsrc lane source.1) (r.vsrc lane source.2)
        let result := (op.exact (read a) (read b) (read c)).round F64.rounded
        (if sat then Clamped result value else value = result) ∧ element.Holds value (low lane) (high lane)) ∧
      Keeps r r' ((if element = .f64 then [dst, dst + 1] else [dst]) ++ (List.range 8).map (temp + ·))
        ((List.range 4).map (p + ·))

/-- The code of a half as the low word of an element. -/
def halfWord (word : Word) (high : Bool) : Word := if high then word >>> 16 else word

/-- `.f16x2` and `.bf16x2`: the upper halves go to temporaries, each half is computed as above, and the two results are
joined. -/
def packedCode (target : Target) (op : ElementOp) (element : Element) (sat : Bool) (dst : Nat) (a b c : VSrc)
    (temp p : Nat) : List Instr :=
  let none_ : VSrc := .scalar (.lit 0)
  [.vop2 .lshrrev (temp + 8) (.scalar (.lit 16)) a, .vop2 .lshrrev (temp + 9) (.scalar (.lit 16)) b,
    .vop2 .lshrrev (temp + 10) (.scalar (.lit 16)) c] ++
  (elementCode target op element sat (temp + 11) (a, none_) (b, none_) (c, none_) temp p ++
    (elementCode target op element sat (temp + 12) (.vgpr (temp + 8), none_) (.vgpr (temp + 9), none_)
        (.vgpr (temp + 10), none_) temp p ++
      [.vop2 .and (temp + 11) (.scalar (.lit 0xffff)) (.vgpr (temp + 11)),
        .vop3 .lshlOr dst (.vgpr (temp + 12)) (.scalar (.lit 16)) (.vgpr (temp + 11))]))

/-- `add`, `sub`, `mul` and `fma` of `.f16x2` and `.bf16x2`, on both halves. -/
def PackedArithmeticExpected : Prop :=
  ∀ (target : Target) (op : ElementOp) (element : Element) (sat : Bool) (dst : Nat) (a b c : VSrc) (temp p : Nat) (r : Regs),
    element = .f16 ∨ element = .bf16 → p + 4 ≤ execReg → (dst < temp ∨ temp + 13 ≤ dst) →
    (∀ index : Nat, VSrc.vgpr index ∈ [a, b, c] → index < temp ∨ temp + 13 ≤ index) →
    (∀ index : Nat, VSrc.scalar (.reg index) ∈ [a, b, c] → index < p ∨ p + 4 ≤ index) →
    ∃ (r' : Regs) (word : Fin 64 → Word), Run (packedCode target op element sat dst a b c temp p) r r' ∧ Writes r r' dst word ∧
      (∀ lane : Fin 64, r.exec[lane] = true → ∀ high : Bool, ∃ value : Value,
        let read (source : VSrc) := element.value (halfWord (r.vsrc lane source) high) 0
        let result := (op.exact (read a) (read b) (read c)).round F64.rounded
        (if sat then Clamped result value else value = result) ∧ element.Holds value (halfWord (word lane) high) 0) ∧
      Keeps r r' (dst :: (List.range 13).map (temp + ·)) ((List.range 4).map (p + ·))

/-- `.f32x2`: one packed instruction, and two clamps for `.sat`. An operand is a low and a high word. -/
def pairCodeOf (target : Target) (op : ElementOp) (sat : Bool) (dst : Nat) (a b c : VSrc × VSrc) : List Instr :=
  let read (source : VSrc × VSrc) (negative : Bool) : PkSrc := ⟨⟨source.1, negative⟩, ⟨source.2, negative⟩⟩
  let clamp (register : Nat) : List Instr :=
    [.fop2 target .max register ⟨.vgpr register, false⟩ ⟨.scalar (.lit 0), false⟩,
      .fop2 target .min register ⟨.vgpr register, false⟩ ⟨.scalar (.lit 0x3f800000), false⟩]
  (match op with
    | .fma => .pkSelFma target dst (read a false) (read b false) (read c false)
    | .add => .pkSel2 target .add dst (read a false) (read b false)
    | .sub => .pkSel2 target .add dst (read a false) (read b true)
    | .mul => .pkSel2 target .mul dst (read a false) (read b false)) ::
    if sat then clamp dst ++ clamp (dst + 1) else []

/-- `add`, `sub`, `mul` and `fma` of `.f32x2`, rounded once. -/
def PairArithmeticExpected : Prop :=
  ∀ (target : Target) (op : ElementOp) (sat : Bool) (dst : Nat) (a b c : VSrc × VSrc) (r : Regs),
    ∃ (r' : Regs) (low high : Fin 64 → Word), Run (pairCodeOf target op sat dst a b c) r r' ∧
      Writes r r' dst low ∧ Writes r r' (dst + 1) high ∧
      (∀ lane : Fin 64, r.exec[lane] = true → ∀ upper : Bool,
        let read (source : VSrc × VSrc) := F32.decode (r.vsrc lane (if upper then source.2 else source.1))
        let result := (op.exact (read a) (read b) (read c)).round F32.rounded
        let value := F32.decode (if upper then high lane else low lane)
        if sat then Clamped result value else value = result) ∧
      Keeps r r' [dst, dst + 1] []

end AMDGPU.Lowering.Rows
