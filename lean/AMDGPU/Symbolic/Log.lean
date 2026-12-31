import AMDGPU.Symbolic.Stack

/-!
An append-only store of entries with increasing indices. Every tree node keeps the numbers that a lookup
compares with, so the kernel compares numerals and computes no index on the way down.
-/

namespace AMDGPU.Symbolic

inductive LogTree (α : Type) where
  | leaf (index : Nat) (value : α)
  /-- `low` is the smallest index on the left, and the right side has only smaller ones. -/
  | node (index : Nat) (value : α) (low : Nat) (left right : LogTree α)
  deriving Repr, DecidableEq

/-- Trees of non-decreasing size, the latest entries first. `low` is the smallest index of a tree. -/
inductive Log (α : Type) where
  | empty
  | tree (size low : Nat) (first : LogTree α) (rest : Log α)
  deriving Repr, DecidableEq

variable {α : Type}

/-- The lookup as it is compiled. -/
def LogTree.getCompiled : LogTree α → Nat → Option α
  | .leaf index value, key => bif key.beq index then some value else none
  | .node index value low left right, key =>
    bif key.beq index then some value
    else bif low.ble key then left.getCompiled key else right.getCompiled key

/-- The entry of an index. The recursor is used directly, because the kernel evaluates the encoding of
a definition by equations several times slower. -/
noncomputable def LogTree.get (tree : LogTree α) : Nat → Option α :=
  LogTree.rec (motive := fun _ => Nat → Option α)
    (fun index value key => bif key.beq index then some value else none)
    (fun index value low _ _ left right key =>
      bif key.beq index then some value else bif low.ble key then left key else right key) tree

theorem LogTree.get_leaf (index : Nat) (value : α) (key : Nat) :
    (LogTree.leaf index value).get key = bif key.beq index then some value else none := rfl

theorem LogTree.get_node (index : Nat) (value : α) (low : Nat) (left right : LogTree α)
    (key : Nat) : (LogTree.node index value low left right).get key =
      bif key.beq index then some value
      else bif low.ble key then left.get key else right.get key := rfl

@[csimp] theorem LogTree.get_eq_compiled : @LogTree.get = @LogTree.getCompiled := by
  funext α tree key
  induction tree with
  | leaf => rfl
  | node index value low left right ihl ihr => rw [get_node, getCompiled, ihl, ihr]

namespace Log

def getCompiled : Log α → Nat → Option α
  | .empty, _ => none
  | .tree _ low first rest, key => bif low.ble key then first.get key else rest.getCompiled key

noncomputable def get (log : Log α) : Nat → Option α :=
  Log.rec (motive := fun _ => Nat → Option α) (fun _ => none)
    (fun _ low first _ rest key => bif low.ble key then first.get key else rest key) log

theorem get_tree (size low : Nat) (first : LogTree α) (rest : Log α) (key : Nat) :
    (Log.tree size low first rest).get key =
      bif low.ble key then first.get key else rest.get key := rfl

@[csimp] theorem get_eq_compiled : @Log.get = @Log.getCompiled := by
  funext α log key
  induction log with
  | empty => rfl
  | tree size low first rest ih => rw [get_tree, getCompiled, ih]

/-- Add the entry of the next index. -/
def push (index : Nat) (value : α) : Log α → Log α
  | .tree size low first (.tree size' low' second rest) =>
    bif size.beq size' && (low.ble index && low'.ble low) then
      force (size + size' + 1) fun size => .tree size low' (.node index value low first second) rest
    else .tree 1 index (.leaf index value) (.tree size low first (.tree size' low' second rest))
  | log => .tree 1 index (.leaf index value) log

theorem get_push (index : Nat) (value : α) (log : Log α) (key : Nat) (le : key ≤ index) :
    (log.push index value).get key = if key = index then some value else log.get key := by
  have single : ∀ log : Log α, (Log.tree 1 index (.leaf index value) log).get key =
      if key = index then some value else log.get key := by
    intro log
    by_cases last : key = index
    · subst last; simp [get_tree, LogTree.get_leaf]
    · have : index.ble key = false := by rw [Bool.eq_false_iff]; simp; omega
      simp [get_tree, this, last]
  unfold push
  split
  · rename_i size low first size' low' second rest
    cases merge : size.beq size' && (low.ble index && low'.ble low)
    · exact single _
    · simp only [Bool.and_eq_true, Nat.ble_eq] at merge
      obtain ⟨-, below, order⟩ := merge
      simp only [Bool.cond_true, force_eq, get_tree, LogTree.get_node]
      by_cases last : key = index
      · subst last
        have : low'.ble key = true := by simp; omega
        simp [this]
      · have : key.beq index = false := by rw [Bool.eq_false_iff]; simpa using last
        simp only [this, last, Bool.cond_false, ite_false]
        by_cases high : low ≤ key
        · have h1 : low.ble key = true := by simpa using high
          have h2 : low'.ble key = true := by simp; omega
          simp [h1, h2]
        · have h1 : low.ble key = false := by rw [Bool.eq_false_iff]; simpa using high
          simp [h1]
  · exact single _

end Log

end AMDGPU.Symbolic
