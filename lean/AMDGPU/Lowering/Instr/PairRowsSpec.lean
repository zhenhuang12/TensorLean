import AMDGPU.Lowering.Instr.DivideFloatSpec
import AMDGPU.Lowering.Instr.MagnitudeRowsSpec

/-!
The rows of `.f32x2` other than `add`, `sub`, `mul` and `fma`. The row of `.f32` runs on the low words and then on the
high words, with its results in temporaries. The results are moved last, so operands and results may overlap.
-/

namespace AMDGPU.Lowering.Rows

/-- `code` writes the register it is given from the listed operands, and `relation` holds for every active lane. -/
def WordRow (code : Nat → List VSrc → List Instr) (arity : Nat) (temps sregs : List Nat) (relation : List Word → Word → Prop) :
    Prop :=
  ∀ (dst : Nat) (sources : List VSrc) (r : Regs), sources.length = arity → dst ∉ temps →
    (∀ index : Nat, VSrc.vgpr index ∈ sources → index ∉ temps) →
    (∀ index : Nat, VSrc.scalar (.reg index) ∈ sources → index ∉ sregs) →
    TypedResult (code dst sources) r dst temps sregs fun lane value => relation (sources.map (r.vsrc lane)) value

/-- `lows` and `highs` are the words of the operands. The results of both words wait in `hold` and `hold + 1`. -/
def pairRow (code : Nat → List VSrc → List Instr) (dst hold : Nat) (lows highs : List VSrc) : List Instr :=
  code hold lows ++ (code (hold + 1) highs ++ [.vop1 .mov dst (.vgpr hold), .vop1 .mov (dst + 1) (.vgpr (hold + 1))])

def PairRowExpected : Prop :=
  ∀ (code : Nat → List VSrc → List Instr) (arity : Nat) (temps sregs : List Nat) (relation : List Word → Word → Prop),
    WordRow code arity temps sregs relation → (∀ index ∈ sregs, index < execReg) →
    ∀ (dst hold : Nat) (lows highs : List VSrc) (r : Regs), lows.length = arity → highs.length = arity →
      hold ∉ temps → hold + 1 ∉ temps → dst ∉ temps → dst + 1 ∉ temps → (dst + 1 < hold ∨ hold + 2 ≤ dst) →
      (∀ index : Nat, VSrc.vgpr index ∈ lows ++ highs → index ∉ temps ∧ index ≠ hold ∧ index ≠ hold + 1) →
      (∀ index : Nat, VSrc.scalar (.reg index) ∈ lows ++ highs → index ∉ sregs) →
      ∃ (r' : Regs) (low high : Fin 64 → Word), Run (pairRow code dst hold lows highs) r r' ∧
        Writes r r' dst low ∧ Writes r r' (dst + 1) high ∧
        (∀ lane : Fin 64, r.exec[lane] = true →
          relation (lows.map (r.vsrc lane)) (low lane) ∧ relation (highs.map (r.vsrc lane)) (high lane)) ∧
        Keeps r r' ([dst, dst + 1, hold, hold + 1] ++ temps) sregs

/-- The rows. `min` and `max` leave a NaN operand open, as PTX does. -/
inductive PairOp
  | binary (op : FloatBinary)
  | unary (op : WordOp)
  | neg
  | abs
  | div
  | smallerMagnitude

def PairOp.arity : PairOp → Nat
  | .unary _ | .neg | .abs => 1
  | _ => 2

/-- The row of one word. Seven temporaries start at `temp`, and two SGPR pairs at `p`. -/
def PairOp.code (op : PairOp) (target : Target) (temp p dst : Nat) (sources : List VSrc) : List Instr :=
  let operand (index : Nat) := sources.getD index (.scalar (.lit 0))
  match op with
  | .binary op => [op.instr target dst (operand 0) (operand 1)]
  | .unary op => unaryCode target op .f32 .f32 false dst (operand 0) temp p
  | .neg => [.vop2 .xor dst (.scalar (.lit 0x80000000)) (operand 0)]
  | .abs => [.vop2 .and dst (.scalar (.lit 0x7fffffff)) (operand 0)]
  | .div => divideCode target .f32 false dst (operand 0) (operand 1) temp p
  | .smallerMagnitude =>
    Placement.instrs { sources, predicates := [], dst, masks := [], temp, maskTemp := p } Rows.smallerMagnitude

/-- The relation of the row of `.f32`. -/
def PairOp.Holds (op : PairOp) (target : Target) (operands : List Word) (value : Word) : Prop :=
  let operand (index : Nat) := operands.getD index 0
  match op with
  | .binary op => op.Result (operand 0) (operand 1) value
  | .unary op => UnaryValue target op .f32 .f32 false (operand 0) value
  | .neg => F32.decode value = F32.opposite (F32.decode (operand 0))
  | .abs => F32.decode value = magnitudeValue (F32.decode (operand 0))
  | .div => Quotient target .f32 false (operand 0) (operand 1) value
  | .smallerMagnitude => SmallerMagnitude (F32.decode (operand 0)) (F32.decode (operand 1)) (F32.decode value)

/-- Every row satisfies the premise of `PairRowExpected`, which then gives its form for `.f32x2`. -/
def PairOpExpected : Prop :=
  ∀ (op : PairOp) (target : Target) (temp p : Nat), p + 4 ≤ vccReg →
    WordRow (op.code target temp p) op.arity ((List.range 7).map (temp + ·))
      ([vccReg, vccReg + 1] ++ (List.range 4).map (p + ·)) (op.Holds target)

/-- `min`, `max` and `min.xorsign.abs` of `.f32x2`. Operands and results may overlap. -/
def pairExtreme (op : PairOp) (target : Target) (dst hold temp p : Nat) (a b : VSrc × VSrc) : List Instr :=
  pairRow (op.code target temp p) dst hold [a.1, b.1] [a.2, b.2]

def PairExtremeExpected : Prop :=
  ∀ (target : Target) (op : PairOp) (dst hold temp p : Nat) (a b : VSrc × VSrc) (r : Regs),
    op = .binary .min ∨ op = .binary .max ∨ op = .smallerMagnitude →
    p + 4 ≤ vccReg → hold + 2 ≤ temp → (dst + 1 < hold ∨ temp + 7 ≤ dst) →
    (∀ index : Nat, VSrc.vgpr index ∈ [a.1, b.1, a.2, b.2] → index < hold ∨ temp + 7 ≤ index) →
    (∀ index : Nat, VSrc.scalar (.reg index) ∈ [a.1, b.1, a.2, b.2] → index ∉ [vccReg, vccReg + 1] ++ (List.range 4).map (p + ·)) →
    ∃ (r' : Regs) (low high : Fin 64 → Word), Run (pairExtreme op target dst hold temp p a b) r r' ∧
      Writes r r' dst low ∧ Writes r r' (dst + 1) high ∧
      (∀ lane : Fin 64, r.exec[lane] = true → ∀ upper : Bool,
        let read (source : VSrc × VSrc) := r.vsrc lane (if upper then source.2 else source.1)
        op.Holds target [read a, read b] (if upper then high lane else low lane)) ∧
      Keeps r r' ([dst, dst + 1, hold, hold + 1] ++ (List.range 7).map (temp + ·)) ([vccReg, vccReg + 1] ++ (List.range 4).map (p + ·))

/-- `max.f32` of three operands. -/
def max3Word (target : Target) (dst : Nat) (sources : List VSrc) : List Instr :=
  let operand (index : Nat) : FSrc := ⟨sources.getD index (.scalar (.lit 0)), false⟩
  [.fop3 target .max3 dst (operand 0) (operand 1) (operand 2)]

def pairMax3 (target : Target) (dst hold : Nat) (a b c : VSrc × VSrc) : List Instr :=
  pairRow (max3Word target) dst hold [a.1, b.1, c.1] [a.2, b.2, c.2]

/-- `fmax3` of `.f32x2`. Operands and results may overlap. PTX has no result for a NaN operand. -/
def PairMax3Expected : Prop :=
  ∀ (target : Target) (dst hold : Nat) (a b c : VSrc × VSrc) (r : Regs), (dst + 1 < hold ∨ hold + 2 ≤ dst) →
    (∀ index : Nat, VSrc.vgpr index ∈ [a.1, b.1, c.1, a.2, b.2, c.2] → index ≠ hold ∧ index ≠ hold + 1) →
    ∃ (r' : Regs) (low high : Fin 64 → Word), Run (pairMax3 target dst hold a b c) r r' ∧
      Writes r r' dst low ∧ Writes r r' (dst + 1) high ∧
      (∀ lane : Fin 64, r.exec[lane] = true → ∀ upper : Bool,
        let read (source : VSrc × VSrc) := F32.order (F32.decode (r.vsrc lane (if upper then source.2 else source.1)))
        ∀ x y z, read a = some x → read b = some y → read c = some z →
          F32.order (F32.decode (if upper then high lane else low lane)) = some (x ⊔ y ⊔ z)) ∧
      Keeps r r' [dst, dst + 1, hold, hold + 1] []

/-- `setp.cmp.f32x2 p|q`: `p` is the result of the low words and `q` that of the high words. -/
def FloatCompare.pairCode (compare : FloatCompare) (unordered : Bool) : Code :=
  { steps := compare.steps unordered (.src 0) (.src 2) 0 ++ compare.steps unordered (.src 1) (.src 3) 8, masks := [7, 15] }

def PairPredicateExpected : Prop :=
  ∀ (compare : FloatCompare) (unordered : Bool),
    Implements (compare.pairCode unordered) [.w64, .w64] 0 [] fun operands _ =>
      match operands with
      | [a, b] => some ([], [compare.result unordered (BitVec.ofNat 32 a) (BitVec.ofNat 32 b),
          compare.result unordered (BitVec.ofNat 32 (a / 2 ^ 32)) (BitVec.ofNat 32 (b / 2 ^ 32))])
      | _ => none

end AMDGPU.Lowering.Rows
