import AMDGPU.Semantics.Wave

/-!
The unspecified NaN only replaces results that are NaNs. Every other result is the value computed from
the operands, the same for each target and whatever `Device.nan` is.
-/

namespace AMDGPU

namespace F32

/-- `actual` is `computed`, except that a NaN may have other bits. -/
def SameNumber (actual computed : Word) : Prop :=
  decode actual = decode computed ∧ (decode computed ≠ .nan → actual = computed)

theorem withNaN_same (target : Target) (op : FloatOp) (operands : List Word) (result : Word) :
    SameNumber (withNaN target op operands result) result :=
  ⟨decode_withNaN .., withNaN_number⟩

/-- The instructions whose value the manual defines. `V_DIV_*` takes further values from `device`. -/
theorem numbers_unaffected (target : Target) (a b c : Word) :
    SameNumber (add target a b) (addValue (decode a) (decode b)) ∧
    SameNumber (mul target a b) (ofValue (exactMul (decode a) (decode b))) ∧
    SameNumber (fma target a b c) (addValue (exactMul (decode a) (decode b)) (decode c)) ∧
    SameNumber (negate target a) (a ^^^ 0x80000000) ∧
    SameNumber (max target a b) (maxValue a b) ∧
    SameNumber (FOp2.min.eval target a b) (Lowering.Ops.minF32 true a b) ∧
    SameNumber (max3 target a b c) (maxValue (maxValue a b) c) ∧
    SameNumber (ldexp target a b) (scale a b.toInt) :=
  ⟨withNaN_same .., withNaN_same .., withNaN_same .., withNaN_same .., withNaN_same ..,
    withNaN_same .., withNaN_same .., withNaN_same ..⟩

theorem div_numbers_unaffected (target : Target) (value denominator numerator : Word) :
    let scaled := divScale target value denominator numerator
    let computed := divScaleValue target value denominator numerator
    SameNumber scaled.1 computed.1 ∧ scaled.2 = computed.2 ∧
    SameNumber (divFixup target value denominator numerator)
      (divFixupValue target value denominator numerator) :=
  ⟨withNaN_same .., rfl, withNaN_same ..⟩

theorem toBf16_number (target : Target) {bits : Word} (number : decode bits ≠ .nan) :
    toBf16 target bits = (bits + 0x7fff + (bits >>> 16 &&& 1)).extractLsb' 16 16 := by
  simp [toBf16, isNaN, number]

theorem toBf16_nan (target : Target) {bits : Word} (nan : decode bits = .nan) :
    decode (ofBf16 (toBf16 target bits)) = .nan := by
  simpa [toBf16, ofBf16, isNaN, nan] using ((device target).nanBf16 bits).property

end F32

end AMDGPU
