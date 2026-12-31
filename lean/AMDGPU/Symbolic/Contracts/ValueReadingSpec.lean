import AMDGPU.Symbolic.Meaning.Cells
import AMDGPU.Symbolic.Meaning.Terms

/-!
Expected relation between the bits of a term and its values. The statements correspond to
`PtxSem.Symbolic.MetaTheory.ValueEval`, where a register holds exact values. Here it holds bits. So an exact result
is related to the bits by one rounding, and every value the bits can be read as follows from the bits.
-/

namespace AMDGPU.Symbolic.Contracts

/-- Each arithmetic instruction rounds the exact result of its operands once. -/
def RoundOnceExpected : Prop := ∀ (target : AMDGPU.Target) (a b c : Word) (value : ℤ),
  RoundsTo ((Exact.ofBits a).add (.ofBits b)) (F32.add target a b) ∧
  RoundsTo ((Exact.ofBits a).mul (.ofBits b)) (F32.mul target a b) ∧
  RoundsTo (((Exact.ofBits a).mul (.ofBits b)).add (.ofBits c)) (F32.fma target a b c) ∧
  RoundsTo ((Exact.ofBits a).scale c.toInt) (F32.ldexp target a c) ∧
  RoundsTo (.finite value) (F32.ofInt value)

/-- The tree of a node has the exact values of the node. -/
def ExactTreeExpected : Prop := ∀ (env : Env) (G : Graph), G.Wf → ∀ depth id,
  (G.term depth id).exact env (G.value env) (G.exact env) = G.exact env id

/-- Where a term has an integer value, its bits hold that integer. -/
def IntegerValueExpected : Prop := ∀ (env : Env) (value : Id → LaneWord) (lane : Fin 64) (term : Term)
    (r : ℤ), term.toInt? env value lane .unsigned = some r →
  Cell.Reads 32 (term.eval env value lane) (.int r) ∧ (Cell.int r).Fits 32

/-- A conversion of two binary32 values to a pair of bf16 codes converts the first operand to the low half
and the second to the high half. -/
def PairConversionExpected : Prop := ∀ (target : AMDGPU.Target) (a b : Word),
  ((VOp2.cvtPkBf16 target).eval a b).extractLsb' 0 16 = F32.toBf16 target a ∧
    ((VOp2.cvtPkBf16 target).eval a b).extractLsb' 16 16 = F32.toBf16 target b

/-- Widening a half of a register to binary32 is exact, by either instruction. -/
def WidenExpected : Prop := ∀ (bits : Word),
  Exact.ofBits (bits <<< 16) = .ofCode .bf16 (bits.extractLsb' 0 16).toNat ∧
  Exact.ofBits (bits &&& 0xffff0000) = .ofCode .bf16 (bits.extractLsb' 16 16).toNat

/-- The exact readings of a register are the values of its codes. -/
def RegisterReadingExpected : Prop := ∀ bits : Word,
  Cell.Reads 32 bits (.num .fp32 (ExactWord.ofBits bits).word) ∧
  Cell.Reads 32 bits (.pair (.num .bf16 (ExactWord.ofBits bits).low) (.num .bf16 (ExactWord.ofBits bits).high))

/-- Equal bits imply the value relation of the PTX semantics: the values are the same, or one packs the
integers of the other. The integers fit the width. -/
def BitsAgreeExpected : Prop := ∀ (width : Nat) (bits : BitVec width) (u v : Cell),
  u.Reads width bits → v.Reads width bits → (u = v ∨ u = .int bits.toNat ∧ v.Integral) →
    Cell.Agree width u v ∧ u.Fits width ∧ v.Fits width

/-- A register holds an integer, a number of each format of its width, and a pair of the values of its
halves. -/
def BitsHaveValuesExpected : Prop := ∀ (h : Nat) (bits : BitVec (2 * h)) (low high : Cell),
  Cell.Reads (2 * h) bits (.int bits.toNat) ∧
  (low.Reads h (bits.extractLsb' 0 h) → high.Reads h (bits.extractLsb' h h) →
    Cell.Reads (2 * h) bits (.pair low high)) ∧
  (Cell.Reads (2 * h) bits (.pair low high) →
    low.Reads h (bits.extractLsb' 0 h) ∧ high.Reads h (bits.extractLsb' h h))

end AMDGPU.Symbolic.Contracts
