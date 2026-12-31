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
    have outside : ¬(address ≤ byte ∧ byte < address + op.size) := fun inside =>
      h ⟨lane, address, found, inside.1, inside.2⟩
    unfold size at outside
    split <;> simp only [*] at outside
    · simp only [Memory.write, outside, ite_false]
    · simp only [Memory.write]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]

theorem run_untouched {op : Atomic} {byte : Nat} (h : ¬op.Touches byte) (memory : Memory)
    (order : List (Fin 64)) : op.run memory order byte = memory byte := by
  induction order generalizing memory with
  | nil => rfl
  | cons lane order ih => exact (ih _).trans (step_untouched h memory lane)

/-- The memories agree where the operation looks. -/
def Agree (op : Atomic) (a b : Memory) : Prop := ∀ byte, op.Touches byte → a byte = b byte

theorem read_congr {op : Atomic} {a b : Memory} (agree : op.Agree a b) {lane : Fin 64}
    {address offset : Nat} (found : op.address? lane = some address) (inside : offset + 4 ≤ op.size) :
    a.read (address + offset) = b.read (address + offset) := by
  have at_byte : ∀ k < 4, a (address + offset + k) = b (address + offset + k) := fun k small =>
    agree _ ⟨lane, address, found, by omega, by omega⟩
  have zero := at_byte 0 (by omega)
  simp only [Nat.add_zero] at zero
  simp only [Memory.read, zero, at_byte 1 (by omega), at_byte 2 (by omega), at_byte 3 (by omega)]

theorem step_congr {op : Atomic} {a b : Memory} (agree : op.Agree a b) (lane : Fin 64) :
    op.Agree (op.step a lane).1 (op.step b lane).1 ∧ (op.step a lane).2 = (op.step b lane).2 := by
  unfold step
  split
  · exact ⟨agree, rfl⟩
  · rename_i address found
    have same : a.read address = b.read address :=
      read_congr agree (offset := 0) found (by unfold size; split <;> omega)
    split
    · refine ⟨fun byte touched => ?_, same⟩
      simp only [Memory.write, same]
      split
      · rfl
      · exact agree byte touched
    · rename_i wide
      have upper := read_congr agree (offset := 4) found (by simp [size, wide])
      refine ⟨fun byte touched => ?_, same⟩
      simp only [Memory.write, same, upper]
      split
      · rfl
      split
      · rfl
      · exact agree byte touched

theorem run_congr {op : Atomic} {a b : Memory} (agree : op.Agree a b) (order : List (Fin 64)) :
    op.Agree (op.run a order) (op.run b order) := by
  induction order generalizing a b with
  | nil => exact agree
  | cons lane order ih => exact ih (step_congr agree lane).1

/-- Results only depend on the bytes the operation touches. -/
theorem regWrites_congr {op : Atomic} {a b : Memory} (agree : op.Agree a b)
    (order : List (Fin 64)) : op.regWrites a order = op.regWrites b order := by
  have before (lane : Fin 64) := run_congr agree (order.takeWhile (· ≠ lane))
  unfold regWrites results
  cases action : op.action with
  | word =>
    simp only [action, fun lane => (step_congr (before lane) lane).2]
  | wide =>
    have upper (lane : Fin 64) : op.upper (op.run a (order.takeWhile (· ≠ lane))) lane =
        op.upper (op.run b (order.takeWhile (· ≠ lane))) lane := by
      unfold Atomic.upper
      cases found : op.address? lane with
      | none => rfl
      | some address =>
        exact read_congr (before lane) (offset := 4) found (by simp [size, action])
    simp only [action, upper, fun lane => (step_congr (before lane) lane).2]

/-- Results go to the destinations, under the mask. -/
theorem results_dst {op : Atomic} {memory : Fin 64 → Memory} {write : RegWrite}
    (member : write ∈ op.results memory) :
    ∃ dst, dst ∈ op.destinations ∧ ∃ value, write = .v dst op.mask value := by
  simp only [results, List.mem_flatMap, Option.mem_toList] at member
  obtain ⟨dst, result, member⟩ := member
  simp only [destinations, List.mem_flatMap, Option.mem_toList]
  split at member <;> rename_i action <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  · exact ⟨dst, ⟨dst, result, by simp [action]⟩, _, member⟩
  · rcases member with same | same
    · exact ⟨dst, ⟨dst, result, by simp [action]⟩, _, same⟩
    · exact ⟨dst + 1, ⟨dst, result, by simp [action]⟩, _, same⟩

end Atomic

end AMDGPU
