import AMDGPU.Semantics.Device

/-!
Binary32 instructions on register bits. The manual says that `IEEE = 1` quiets and propagates an input
NaN, but not which one, nor what an invalid operation or `NEG` does to the bits. A NaN result is
therefore some NaN chosen by `device target` from the operation and its operands.
-/

namespace AMDGPU

namespace F32

/-- `result`, with an unspecified NaN in place of a NaN. -/
def withNaN (target : Target) (op : FloatOp) (operands : List Word) (result : Word) : Word :=
  if decode result = .nan then ((device target).nan op operands).val else result

theorem withNaN_number {target : Target} {op : FloatOp} {operands : List Word} {result : Word}
    (number : decode result ≠ .nan) : withNaN target op operands result = result :=
  ite_eq_right number

@[simp] theorem decode_withNaN (target : Target) (op : FloatOp) (operands : List Word)
    (result : Word) : decode (withNaN target op operands result) = decode result := by
  unfold withNaN
  split
  · rename_i nan
    rw [nan]
    exact ((device target).nan op operands).property
  · rfl

def add (target : Target) (a b : Word) : Word :=
  withNaN target .add [a, b] (addValue (decode a) (decode b))

def mul (target : Target) (a b : Word) : Word :=
  withNaN target .mul [a, b] (ofValue (exactMul (decode a) (decode b)))

/-- Fused multiply-add rounds once. -/
def fma (target : Target) (a b c : Word) : Word :=
  withNaN target .fma [a, b, c] (addValue (exactMul (decode a) (decode b)) (decode c))

/-- The `NEG` modifier. -/
def negate (target : Target) (bits : Word) : Word :=
  withNaN target .negate [bits] (bits ^^^ 0x80000000)

theorem decode_add (target : Target) (a b : Word) :
    decode (add target a b) = decode (addValue (decode a) (decode b)) := decode_withNaN ..

theorem decode_mul (target : Target) (a b : Word) :
    decode (mul target a b) = decode (ofValue (exactMul (decode a) (decode b))) := decode_withNaN ..

theorem decode_fma (target : Target) (a b c : Word) :
    decode (fma target a b c) = decode (addValue (exactMul (decode a) (decode b)) (decode c)) :=
  decode_withNaN ..

/-- The NaN may depend on the order of the operands, the value does not. -/
theorem decode_add_comm (target : Target) (a b : Word) :
    decode (add target a b) = decode (add target b a) := by
  rw [decode_add, decode_add, addValue_comm]

end F32

end AMDGPU
