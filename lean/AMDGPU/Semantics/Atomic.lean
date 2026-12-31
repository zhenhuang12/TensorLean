import AMDGPU.Semantics.Wave

/-!
What an atomic operation does to memory and registers (CDNA3 and CDNA4, sections 10.3.1, 11.3 and
12.12 to 12.15). Each lane is one indivisible step. The manual gives no order between lanes, so the order
is a parameter. The lemmas state which bytes an operation depends on and which it leaves alone.
-/

namespace AMDGPU

namespace AtomicOp

/-- The value left in memory, from the value there, the data and the comparison value. -/
def eval (op : AtomicOp) (old data compare : Word) : Word :=
  match op with
  | .swap => data
  | .cmpswap => if old = compare then data else old
  | .add => old + data
  | .sub => old - data
  | .rsub => data - old
  | .smin => if old.slt data then old else data
  | .umin => if old.ult data then old else data
  | .smax => if data.sle old then old else data
  | .umax => if data.ule old then old else data
  | .and => old &&& data
  | .or => old ||| data
  | .xor => old ^^^ data
  | .inc => if data.ule old then 0 else old + 1
  | .dec => if old = 0 ∨ data.ult old then data else old - 1
  | .addF32 target =>
    F32.withNaN target .dsAdd [old, data] (F32.addValue (F32.decode old) (F32.decode data))
  | .addF32Global target => (device target).atomicAdd old data

end AtomicOp

namespace Atomic

/-- The address a lane operates on. -/
def address? (op : Atomic) (lane : Fin 64) : Option Nat :=
  if op.mask[lane] then op.addresses[lane] else none

/-- The step of one lane, and the value it returns. -/
def step (op : Atomic) (memory : Memory) (lane : Fin 64) : Memory × Word :=
  match op.address? lane with
  | none => (memory, 0)
  | some address =>
    let old := memory.read address
    (memory.write address (op.op.eval old op.data[lane] op.compare[lane]), old)

/-- Memory after the lanes of `order` in turn. -/
def run (op : Atomic) (memory : Memory) (order : List (Fin 64)) : Memory :=
  order.foldl (fun memory lane => (op.step memory lane).1) memory

/-- The value a lane returns: that of memory when its turn comes. -/
def returned (op : Atomic) (memory : Memory) (order : List (Fin 64)) (lane : Fin 64) : Word :=
  (op.step (op.run memory (order.takeWhile (· ≠ lane))) lane).2

/-- Register writes on completion. -/
def regWrites (op : Atomic) (memory : Memory) (order : List (Fin 64)) : List RegWrite :=
  op.result.toList.map fun dst => .v dst op.mask (Vector.ofFn (op.returned memory order))

/-- The bytes an operation reads and writes. -/
def Touches (op : Atomic) (byte : Nat) : Prop :=
  ∃ lane address, op.address? lane = some address ∧ address ≤ byte ∧ byte < address + 4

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
