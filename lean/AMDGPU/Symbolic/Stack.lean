import Mathlib.Tactic.Common

/-!
A list with constant-time `push` and lookup in logarithmic time, as complete binary trees of
non-decreasing size. The kernel evaluates both cheaply, and recent entries are the closest.
-/

namespace AMDGPU.Symbolic

theorem blt_iff {a b : Nat} : a.blt b = true ↔ a < b := by rw [Nat.blt, Nat.ble_eq]; rfl

theorem beq_iff {a b : Nat} : a.beq b = true ↔ a = b := by rw [Nat.beq_eq]

theorem blt_eq_false {a b : Nat} : a.blt b = false ↔ b ≤ a := by
  rw [Bool.eq_false_iff, ne_eq, blt_iff, Nat.not_lt]

/-- `f n`, where the kernel computes `n` to a numeral before it unfolds `f`. An index that stays an
expression is computed again at every use, which dominates the time of a long run. -/
def force {α : Type} (n : Nat) (f : Nat → α) : α :=
  match n with
  | 0 => f 0
  | n + 1 => f (n + 1)

@[simp] theorem force_eq {α : Type} (n : Nat) (f : Nat → α) : force n f = f n := by
  cases n <;> rfl

inductive Tree (α : Type) where
  | leaf (value : α)
  | node (value : α) (left right : Tree α)
  deriving Repr, DecidableEq

/-- `size` is the number of entries of a tree. -/
inductive Stack (α : Type) where
  | empty
  | tree (size : Nat) (first : Tree α) (rest : Stack α)
  deriving Repr, DecidableEq

variable {α : Type}

/-- Entry `index` of a tree with `size` entries, the root first. -/
def Tree.get : Tree α → (size index : Nat) → Option α
  | .leaf value, _, index => bif index.beq 0 then some value else none
  | .node value left right, size, index =>
    bif index.beq 0 then some value
    else force (size / 2) fun size =>
      bif index.ble size then force (index - 1) fun index => left.get size index
      else force (index - 1 - size) fun index => right.get size index

namespace Stack

/-- Entry `index`, the last pushed entry first. -/
def get : Stack α → Nat → Option α
  | .empty, _ => none
  | .tree size first rest, index =>
    bif index.blt size then first.get size index else force (index - size) fun index => rest.get index

def push (value : α) : Stack α → Stack α
  | .tree size first (.tree size' second rest) =>
    bif size.beq size' then .tree (size + size' + 1) (.node value first second) rest
    else .tree 1 (.leaf value) (.tree size first (.tree size' second rest))
  | stack => .tree 1 (.leaf value) stack

theorem get_push_zero (value : α) (stack : Stack α) : (stack.push value).get 0 = some value := by
  unfold push
  split
  · rename_i size _ size' _ _
    cases h : size.beq size' <;> simp [get, Tree.get, Nat.blt, force_eq]
  · simp [get, Tree.get, Nat.blt, force_eq]

theorem get_push_succ (value : α) (stack : Stack α) (index : Nat) :
    (stack.push value).get (index + 1) = stack.get index := by
  have single : ∀ stack : Stack α,
      (Stack.tree 1 (.leaf value) stack).get (index + 1) = stack.get index := by
    intro stack; simp [get, Nat.blt]
  unfold push
  split
  · rename_i size first size' second rest
    cases h : size.beq size'
    · exact single _
    · obtain rfl : size = size' := Nat.eq_of_beq_eq_true h
      have halved : (size + size + 1) / 2 = size := by omega
      simp only [Bool.cond_true, get, Tree.get, force_eq, halved, Nat.add_sub_cancel]
      by_cases low : index < size
      · have : (index + 1).blt (size + size + 1) = true := by simp [Nat.blt]; omega
        have h1 : (index + 1).ble size = true := by simp; omega
        have h2 : index.blt size = true := by simp [Nat.blt]; omega
        simp [this, h1, h2]
      · by_cases high : index < size + size
        · have : (index + 1).blt (size + size + 1) = true := by simp [Nat.blt]; omega
          have h1 : (index + 1).ble size = false := by
            rw [Bool.eq_false_iff]; simp; omega
          have h2 : index.blt size = false := by rw [Bool.eq_false_iff]; simp [Nat.blt]; omega
          have h3 : (index - size).blt size = true := by simp [Nat.blt]; omega
          simp [this, h1, h2, h3]
        · have : (index + 1).blt (size + size + 1) = false := by
            rw [Bool.eq_false_iff]; simp [Nat.blt]; omega
          have h2 : index.blt size = false := by rw [Bool.eq_false_iff]; simp [Nat.blt]; omega
          have h3 : (index - size).blt size = false := by
            rw [Bool.eq_false_iff]; simp [Nat.blt]; omega
          simp only [this, h2, h3, Bool.cond_false]
          congr 1; omega
  · exact single _

end Stack

end AMDGPU.Symbolic
