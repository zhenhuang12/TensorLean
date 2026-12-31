import AMDGPU.Semantics.Wave

/-!
What an atomic operation does to memory and registers (CDNA3 and CDNA4, sections 10.3.1, 11.3 and
12.12 to 12.15). Each lane is one indivisible step. The manual gives no order between lanes, so the order
is a parameter. The lemmas state which bytes an operation depends on and which it leaves alone.
-/

namespace AMDGPU

namespace Atomic

theorem step_untouched {op : Atomic} {byte : Nat} (h : ¬op.Touches byte) (memory : Memory)
    (lane : Fin 64) : (op.step memory lane).1 byte = memory byte := by
  unfold step
  split
  · rfl
  · rename_i address found
    have outside : ¬(address ≤ byte ∧ byte < address + 4) := fun inside =>
      h ⟨lane, address, found, inside.1, inside.2⟩
    simp only [Memory.write, outside, ite_false]

theorem run_untouched {op : Atomic} {byte : Nat} (h : ¬op.Touches byte) (memory : Memory)
    (order : List (Fin 64)) : op.run memory order byte = memory byte := by
  induction order generalizing memory with
  | nil => rfl
  | cons lane order ih => exact (ih _).trans (step_untouched h memory lane)

/-- The memories agree where the operation looks. -/
def Agree (op : Atomic) (a b : Memory) : Prop := ∀ byte, op.Touches byte → a byte = b byte

theorem step_congr {op : Atomic} {a b : Memory} (agree : op.Agree a b) (lane : Fin 64) :
    op.Agree (op.step a lane).1 (op.step b lane).1 ∧ (op.step a lane).2 = (op.step b lane).2 := by
  unfold step
  split
  · exact ⟨agree, rfl⟩
  · rename_i address found
    have same : a.read address = b.read address := by
      have at_byte : ∀ k < 4, a (address + k) = b (address + k) := fun k small =>
        agree _ ⟨lane, address, found, by omega, by omega⟩
      have zero := at_byte 0 (by omega)
      simp only [Nat.add_zero] at zero
      simp only [Memory.read, zero, at_byte 1 (by omega), at_byte 2 (by omega), at_byte 3 (by omega)]
    refine ⟨fun byte touched => ?_, same⟩
    simp only [Memory.write, same]
    split
    · rfl
    · exact agree byte touched

theorem run_congr {op : Atomic} {a b : Memory} (agree : op.Agree a b) (order : List (Fin 64)) :
    op.Agree (op.run a order) (op.run b order) := by
  induction order generalizing a b with
  | nil => exact agree
  | cons lane order ih => exact ih (step_congr agree lane).1

/-- Results only depend on the bytes the operation touches. -/
theorem returned_congr {op : Atomic} {a b : Memory} (agree : op.Agree a b) (order : List (Fin 64))
    (lane : Fin 64) : op.returned a order lane = op.returned b order lane :=
  (step_congr (run_congr agree _) lane).2

end Atomic

end AMDGPU
