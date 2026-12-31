import AMDGPU.Semantics.FloatArithSpec
import AMDGPU.Semantics.Wave

/-!
Expected values of a sign copy, `(source & 0x80000000) | bits`, and of the sign bit cleared or
flipped, which is what the ABS and NEG modifiers do to an operand.
-/

namespace AMDGPU.Reconstruct.Numerics

open F32

/-- A value with a chosen sign. NaN stays NaN. -/
def withSign (negative : Bool) : Value → Value
  | .nan => .nan
  | .inf _ => .inf negative
  | .finite _ magnitude => .finite negative magnitude

def flipSign : Value → Value
  | .nan => .nan
  | .inf negative => .inf !negative
  | .finite negative magnitude => .finite (!negative) magnitude

/-- The mask leaves the sign bit alone. -/
def SignMaskExpected : Prop :=
  ∀ source : Word, VOp2.and.eval 0x80000000 source =
    if source.getLsbD 31 then 0x80000000 else 0

/-- For a nonzero number the sign bit says whether it is negative. A register with the sign bit set
holds no positive number. -/
def SignOfNumberExpected : Prop :=
  ∀ (source : Word) (x : ℚ), number? source = some x →
    (x ≠ 0 → (source.getLsbD 31 = true ↔ x < 0)) ∧ (source.getLsbD 31 = true → x ≤ 0)

/-- Setting, clearing and flipping the sign bit, on every register value. -/
def SignBitExpected : Prop :=
  ∀ bits : Word,
    decode (VOp2.or.eval 0x80000000 bits) = withSign true (decode bits) ∧
    decode (VOp2.and.eval 0x7fffffff bits) = withSign false (decode bits) ∧
    decode (bits ^^^ 0x80000000) = flipSign (decode bits)

/-- The same on numbers. -/
def SignedNumberExpected : Prop :=
  ∀ (bits : Word) (w : ℚ), number? bits = some w →
    number? (VOp2.or.eval 0x80000000 bits) = some (-|w|) ∧
    number? (VOp2.and.eval 0x7fffffff bits) = some |w| ∧
    number? (bits ^^^ 0x80000000) = some (-w)

/-- The sign copy gives `-|w|` where the source's sign bit is set, and `w` elsewhere. -/
def SignCopyExpected : Prop :=
  ∀ (source bits : Word) (w : ℚ), number? bits = some w →
    number? (VOp2.or.eval (VOp2.and.eval 0x80000000 source) bits) =
      some (if source.getLsbD 31 then -|w| else w) ∧
    ∀ x, number? source = some x → x ≠ 0 →
      number? (VOp2.or.eval (VOp2.and.eval 0x80000000 source) bits) =
        some (if x < 0 then -|w| else w)

end AMDGPU.Reconstruct.Numerics
