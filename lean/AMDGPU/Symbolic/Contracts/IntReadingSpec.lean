import AMDGPU.Symbolic.Meaning.Terms

/-!
Expected integer readings. If the integer computation of a term stays in the range of the reader at
every step, the bits of the term read as that integer.
-/

namespace AMDGPU.Symbolic.Contracts

/-- An integer in range is read back from its bits, and every word is the bits of its reading. -/
def ReaderExpected : Prop := ∀ (reader : Reader) (width : Nat), 0 < width →
  (∀ value : Int, reader.Fits width value → reader.read (BitVec.ofInt width value) = value) ∧
  ∀ bits : BitVec width, reader.Fits width (reader.read bits) ∧
    BitVec.ofInt width (reader.read bits) = bits

/-- Where a term has an integer reading, its bits read as that integer. -/
def IntegerReadingExpected : Prop := ∀ (env : Env) (value : Id → LaneWord) (lane : Fin 64)
    (reader : Reader) (term : Term) (r : Int),
  term.toInt? env value lane reader = some r → reader.read (term.eval env value lane) = r

/-- Without wrapping, the integer reading is total and given by unbounded arithmetic. -/
def NoWrapExpected : Prop := ∀ (env : Env) (value : Id → LaneWord) (lane : Fin 64) (reader : Reader)
    (term : Term), term.noWrap env value lane reader →
  term.toInt? env value lane reader = some (term.toInt env value lane reader) ∧
    reader.read (term.eval env value lane) = term.toInt env value lane reader

/-- The same for a pair of terms that hold a 64-bit integer. -/
def WideReadingExpected : Prop := ∀ (env : Env) (value : Id → LaneWord) (lane : Fin 64) (depth : Nat)
    (reader : Reader) (low high : Term),
  (∀ r, Term.toInt64? env value lane depth reader low high = some r →
    reader.read (pair (low.eval env value lane) (high.eval env value lane)) = r) ∧
  (Term.noWrap64 env value lane depth reader low high →
    reader.read (pair (low.eval env value lane) (high.eval env value lane)) =
      Term.toInt64 env value lane depth reader low high)

/-- A sum that leaves the signed range has a reading as an unsigned integer only. -/
def OverflowExpected : Prop := ∀ (env : Env) (value : Id → LaneWord) (lane : Fin 64),
  let sum : Term := .app2 (.lanes (.bin .add)) (.app0 (.const 0x7fffffff)) (.app0 (.const 1))
  sum.toInt? env value lane .signed = none ∧ sum.toInt? env value lane .unsigned = some 0x80000000

end AMDGPU.Symbolic.Contracts
