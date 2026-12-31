import Batteries.Data.List.Basic
import AMDGPU.Symbolic.Stack
import Mathlib.Tactic.Common

/-!
A map from natural numbers, as a binary tree addressed by the digits of the key. The kernel
evaluates lookups and updates in a number of steps logarithmic in the key.
-/

namespace AMDGPU.Symbolic

inductive Table (α : Type) where
  | empty
  | node (left : Table α) (value : Option α) (right : Table α)
  deriving Repr, DecidableEq

namespace Table

variable {α β : Type}

/-- Key 0 is the root, odd keys are on the left and the other even keys on the right. -/
def getCompiled : Table α → Nat → Option α
  | .empty, _ => none
  | .node left value right, key =>
    bif key.beq 0 then value
    else bif (key % 2).beq 1 then left.getCompiled (key / 2)
    else right.getCompiled (key / 2 - 1)

/-- The entry of a key. The recursor is used directly, because the kernel evaluates the encoding of a
definition by equations several times slower. -/
noncomputable def get (table : Table α) : Nat → Option α :=
  Table.rec (motive := fun _ => Nat → Option α) (fun _ => none)
    (fun _ value _ left right key =>
      bif key.beq 0 then value
      else bif (key % 2).beq 1 then left (key / 2) else right (key / 2 - 1)) table

theorem get_node (left : Table α) (value : Option α) (right : Table α) (key : Nat) :
    (Table.node left value right).get key =
      bif key.beq 0 then value
      else bif (key % 2).beq 1 then left.get (key / 2) else right.get (key / 2 - 1) := rfl

@[csimp] theorem get_eq_compiled : @Table.get = @Table.getCompiled := by
  funext α table key
  induction table generalizing key with
  | empty => rfl
  | node left value right ihl ihr => rw [get_node, getCompiled, ihl, ihr]

def left : Table α → Table α
  | .empty => .empty
  | .node left _ _ => left

def right : Table α → Table α
  | .empty => .empty
  | .node _ _ right => right

def root : Table α → Option α
  | .empty => none
  | .node _ value _ => value

/-- One level of `insertAux`, where `next` inserts below. -/
def insertStep (next : Table α → Nat → Table α) (value : α) (left : Table α) (old : Option α)
    (right : Table α) (key : Nat) : Table α :=
  bif key.beq 0 then .node left (some value) right
  else bif (key % 2).beq 1 then .node (force (key / 2) (next left)) old right
  else .node left old (force (key / 2 - 1) (next right))

def insertCompiled (value : α) : (fuel : Nat) → Table α → Nat → Table α
  | 0, table, _ => table
  | fuel + 1, .empty, key => insertStep (insertCompiled value fuel) value .empty none .empty key
  | fuel + 1, .node left old right, key =>
    insertStep (insertCompiled value fuel) value left old right key

noncomputable def insertAux (value : α) (fuel : Nat) : Table α → Nat → Table α :=
  Nat.rec (motive := fun _ => Table α → Nat → Table α) (fun table _ => table)
    (fun _ next table key => Table.casesOn (motive := fun _ => Table α) table
      (insertStep next value .empty none .empty key)
      fun left old right => insertStep next value left old right key) fuel

theorem insertAux_succ (value : α) (fuel : Nat) (table : Table α) (key : Nat) :
    insertAux value (fuel + 1) table key =
      bif key.beq 0 then .node table.left (some value) table.right
      else bif (key % 2).beq 1 then
        .node (insertAux value fuel table.left (key / 2)) table.root table.right
      else .node table.left table.root (insertAux value fuel table.right (key / 2 - 1)) := by
  cases table <;> change insertStep (insertAux value fuel) value _ _ _ key = _ <;>
    simp only [insertStep, force_eq] <;> rfl

@[csimp] theorem insertAux_eq_compiled : @insertAux = @insertCompiled := by
  funext α value fuel
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    funext table key
    cases table <;> change insertStep (insertAux value fuel) value _ _ _ key = _ <;>
      rw [ih] <;> rfl

def insert (table : Table α) (key : Nat) (value : α) : Table α :=
  insertAux value (key + 1) table key

/-- Whether every entry passes the test. `toKey` turns a key of the subtree into the full key. -/
def allAux (test : Nat → α → Bool) : (toKey : Nat → Nat) → Table α → Bool
  | _, .empty => true
  | toKey, .node left value right =>
    (match value with | none => true | some value => test (toKey 0) value) &&
      left.allAux test (fun key => toKey (2 * key + 1)) &&
      right.allAux test (fun key => toKey (2 * key + 2))

def all (test : Nat → α → Bool) (table : Table α) : Bool := table.allAux test id

theorem get_eq (table : Table α) (key : Nat) : table.get key =
    if key = 0 then table.root else if key % 2 = 1 then table.left.get (key / 2)
    else table.right.get (key / 2 - 1) := by
  cases table with
  | empty => simp [get, root, left, right]
  | node l v r =>
    by_cases zero : key = 0
    · simp [get_node, zero, root]
    · by_cases odd : key % 2 = 1
      · simp [get_node, zero, odd, left]
      · have : key % 2 = 0 := by omega
        simp [get_node, zero, this, right]

theorem insertAux_get (fuel : Nat) : ∀ (table : Table α) (key : Nat) (value : α) (other : Nat),
    key < fuel → (insertAux value fuel table key).get other =
      if other = key then some value else table.get other := by
  induction fuel with
  | zero => intro _ _ _ _ h; omega
  | succ fuel ih =>
    intro table key value other bound
    rw [get_eq table other, get_eq _ other]
    by_cases zero : key = 0
    · subst zero
      by_cases h : other = 0 <;> simp [insertAux_succ, h, root, left, right]
    · by_cases odd : key % 2 = 1
      · have step : insertAux value (fuel + 1) table key =
            .node (insertAux value fuel table.left (key / 2)) table.root table.right := by
          simp [insertAux_succ, zero, odd]
        rw [step]
        by_cases h : other = 0
        · subst h; simp [root, Ne.symm zero]
        · by_cases h' : other % 2 = 1
          · simp only [h, h', ite_true, ite_false, left]
            rw [ih _ _ _ _ (by omega)]
            have : other / 2 = key / 2 ↔ other = key := by omega
            simp [this]
          · have : other ≠ key := by rintro rfl; exact h' odd
            simp [h, h', this, right]
      · have even : key % 2 = 0 := by omega
        have step : insertAux value (fuel + 1) table key =
            .node table.left table.root (insertAux value fuel table.right (key / 2 - 1)) := by
          simp [insertAux_succ, zero, even]
        rw [step]
        by_cases h : other = 0
        · subst h; simp [root, Ne.symm zero]
        · by_cases h' : other % 2 = 1
          · have : other ≠ key := by rintro rfl; exact odd h'
            simp [h, h', this, left]
          · simp only [h, h', ite_false, right]
            rw [ih _ _ _ _ (by omega)]
            have : other / 2 - 1 = key / 2 - 1 ↔ other = key := by omega
            simp [this]

@[simp] theorem get_empty (key : Nat) : (empty : Table α).get key = none := rfl

theorem get_insert (table : Table α) (key : Nat) (value : α) (other : Nat) :
    (table.insert key value).get other = if other = key then some value else table.get other :=
  insertAux_get _ _ _ _ _ (Nat.lt_succ_self key)

theorem allAux_get (test : Nat → α → Bool) (table : Table α) : ∀ (toKey : Nat → Nat),
    table.allAux test toKey = true → ∀ key value, table.get key = some value →
      test (toKey key) value = true := by
  induction table with
  | empty => intro _ _ _ _ h; simp at h
  | node l v r ihl ihr =>
    intro toKey h key value found
    simp only [allAux, Bool.and_eq_true] at h
    obtain ⟨⟨here, hl⟩, hr⟩ := h
    rw [get_eq] at found
    by_cases zero : key = 0
    · subst zero
      simp only [ite_true, root] at found
      subst found
      exact here
    · by_cases odd : key % 2 = 1
      · simp only [zero, odd, ite_true, ite_false, left] at found
        have := ihl _ hl _ _ found
        rwa [show 2 * (key / 2) + 1 = key by omega] at this
      · simp only [zero, odd, ite_false, right] at found
        have := ihr _ hr _ _ found
        rwa [show 2 * (key / 2 - 1) + 2 = key by omega] at this

theorem all_get {test : Nat → α → Bool} {table : Table α} (h : table.all test = true) {key : Nat}
    {value : α} (found : table.get key = some value) : test key value = true :=
  allAux_get test table id h key value found

end Table

end AMDGPU.Symbolic
