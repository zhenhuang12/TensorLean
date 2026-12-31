import AMDGPU.Lowering.Instr.TensorRowSpec
import AMDGPU.Lowering.Instr.WideAtomSpec

/-!
`cp.reduce.async.bulk` and the `.add` of `cp.async.bulk.tensor` for elements of 64 bits, integers and `.f64`, as whole rows.
The value of one element is `WideAtomValueExpected`.
-/

namespace AMDGPU.Lowering.Rows

/-- A reduction of 64-bit elements into global memory, by an atomic operation for each. With an even `v` the address and the
element are in register pairs that the instructions can name. -/
def Transfer.wideReduceCode (c : Transfer) (op : WideAtomicOp) : List Instr :=
  [.smov64 c.entry (.reg execReg)] ++ (c.items.flatMap (fun item => c.addresses item.1 item.2 ++
    ([.load 2 (c.v + 6) c.innerAddress, waitAll] ++ [.wideAtomic op none c.outerAddress (c.v + 6) (c.v + 6), waitAll])) ++
    [.smov64 execReg (.reg c.entry)])

/-- The whole reduction. `value` is the element that was loaded for a piece. An element of global memory is changed by
the pieces that have its address, one after the other. -/
def WideReduceExpected (Group : Type) [DecidableEq Group] (waves : Nat) : Prop :=
  ∀ (program : Program) (g : Group) (i : Fin waves) (own : Space → Nat → Prop) (start : Machine Group waves)
    (c : Transfer) (op : WideAtomicOp), c.Apart → op ≠ .cmpswap →
    let r := (start.wave g i).regs
    let writes (item : Fin 64 × Piece) := r.exec[item.1] = true ∧ item.2.inside r item.1 = true
    (∀ item ∈ c.items, writes item → c.outer r item.1 item.2 % 8 = 0 ∧
      ∀ k < 8, own .global (c.outer r item.1 item.2 + k)) →
    Performs program g i own (c.wideReduceCode op) start fun m =>
      (∃ value : List (Fin 64 × Piece × BitVec 64), value.map (fun item => (item.1, item.2.1)) =
          c.items.filter (fun item => r.exec[item.1] && item.2.inside r item.1) ∧
        (∀ item ∈ value, ∀ k < 8,
          Seen program g start m .lds (c.inner r item.1 item.2.1 + k) (item.2.2.extractLsb' (8 * k) 8)) ∧
        ∀ place, place % 8 = 0 → (∀ k < 8, own .global (place + k)) →
          m.global.read64 place = (value.filter fun item => c.outer r item.1 item.2.1 = place).foldl
            (fun old item => op.eval old item.2.2 0) (start.global.read64 place)) ∧
      (∀ byte, own .lds byte → m.lds g byte = start.lds g byte) ∧
      (m.wave g i).regs.exec = r.exec ∧ Keeps r (m.wave g i).regs c.vregs c.sregs

end AMDGPU.Lowering.Rows
