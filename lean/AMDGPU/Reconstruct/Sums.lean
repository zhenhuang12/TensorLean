import AMDGPU.Semantics.MachineBehaviour
import AMDGPU.Semantics.MemoryBytes
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Multiset.MapFold

/-!
Words that several waves update with one kind of atomic operation. The updates commute, so the final
value depends only on which operands are added, and can be planned.
-/

namespace AMDGPU

theorem Rmw.eval_right_comm (kind : Rmw) (word a b : Word) :
    kind.eval (kind.eval word a) b = kind.eval (kind.eval word b) a := by
  cases kind <;> simp only [Rmw.eval]
  · rw [BitVec.add_assoc, BitVec.add_comm a, ← BitVec.add_assoc]
  · rw [BitVec.and_assoc, BitVec.and_comm a, ← BitVec.and_assoc]
  · rw [BitVec.or_assoc, BitVec.or_comm a, ← BitVec.or_assoc]
  all_goals
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.le_def]
    repeat' split
    all_goals omega

instance (kind : Rmw) : RightCommutative kind.eval := ⟨kind.eval_right_comm⟩

namespace Memory

theorem write_apart (memory : Memory) (address : Nat) (value : Word) (byte : Nat)
    (apart : ¬(address ≤ byte ∧ byte < address + 4)) :
    memory.write address value byte = memory byte := ite_eq_right apart

theorem writes_apart (list : List (Nat × Word)) (byte : Nat) :
    ∀ memory : Memory, (∀ entry ∈ list, ¬(entry.1 ≤ byte ∧ byte < entry.1 + 4)) →
      memory.writes list byte = memory byte := by
  induction list with
  | nil => exact fun _ _ => rfl
  | cons entry list ih =>
    intro memory apart
    exact (ih _ fun other member => apart other (by simp [member])).trans
      (write_apart _ _ _ _ (apart entry (by simp)))

theorem updates_apart (kind : Rmw) (list : List (Nat × Word)) (byte : Nat) :
    ∀ memory : Memory, (∀ entry ∈ list, ¬(entry.1 ≤ byte ∧ byte < entry.1 + 4)) →
      memory.updates kind list byte = memory byte := by
  induction list with
  | nil => exact fun _ _ => rfl
  | cons entry list ih =>
    intro memory apart
    exact (ih _ fun other member => apart other (by simp [member])).trans
      (write_apart _ _ _ _ (apart entry (by simp)))

theorem read_congr {memory memory' : Memory} {address : Nat}
    (same : ∀ k < 4, memory (address + k) = memory' (address + k)) :
    memory.read address = memory'.read address := by
  have first := same 0 (by omega)
  rw [Nat.add_zero] at first
  simp only [Memory.read, same 3 (by omega), same 2 (by omega), same 1 (by omega), first]

/-- The operands of the entries at `word`. -/
def operands (word : Nat) (list : List (Nat × Word)) : List Word :=
  list.filterMap fun entry => if entry.1 = word then some entry.2 else none

theorem updates_read (kind : Rmw) (word : Nat) (aligned : word % 4 = 0) (list : List (Nat × Word)) :
    ∀ memory : Memory, (∀ entry ∈ list, entry.1 % 4 = 0) →
      (memory.updates kind list).read word =
        (operands word list).foldl kind.eval (memory.read word) := by
  induction list with
  | nil => exact fun _ _ => rfl
  | cons entry list ih =>
    intro memory each
    have rest := ih (memory.write entry.1 (kind.eval (memory.read entry.1) entry.2))
      fun other member => each other (by simp [member])
    have here := each entry (by simp)
    refine rest.trans ?_
    by_cases same : entry.1 = word
    · subst same
      simp [operands, Memory.read_write]
    · rw [read_congr (memory' := memory) fun k small => write_apart _ _ _ _ (by omega)]
      simp [operands, same]

end Memory

theorem Machine.atomic_order_expected : Machine.AtomicOrderExpected := by
  intro kind memory a b each word aligned
  have first := fun entry member => each entry (List.mem_append_left b member)
  have second := fun entry member => each entry (List.mem_append_right a member)
  rw [Memory.updates_read _ _ aligned _ _ second, Memory.updates_read _ _ aligned _ _ first,
    Memory.updates_read _ _ aligned _ _ first, Memory.updates_read _ _ aligned _ _ second,
    ← List.foldl_append, ← List.foldl_append]
  exact List.perm_append_comm.foldl_eq _

namespace Pending

/-- The operands an operation adds to a word of global memory. -/
def added (word : Nat) : Pending → Multiset Word
  | .rmw .global _ writes => Memory.operands word writes
  | _ => 0

end Pending

/-- The operands a list of operations adds to a word of global memory. -/
def contributions (word : Nat) (ops : List Pending) : Multiset Word :=
  (ops.map (Pending.added word)).sum

theorem contributions_cons (word : Nat) (op : Pending) (ops : List Pending) :
    contributions word (op :: ops) = op.added word + contributions word ops := by
  simp [contributions]

theorem contributions_append (word : Nat) (a b : List Pending) :
    contributions word (a ++ b) = contributions word a + contributions word b := by
  simp [contributions]

theorem contributions_perm (word : Nat) {a b : List Pending} (perm : a.Perm b) :
    contributions word a = contributions word b := (perm.map _).sum_eq

/-- What a wave still adds to a word: its outstanding operations and those it has not issued. -/
def unlanded (word : Nat) (all issued outstanding : List Pending) : Multiset Word :=
  contributions word outstanding + (contributions word all - contributions word issued)

/-- Issuing moves an operation from the second part to the first. -/
theorem unlanded_issue {word : Nat} {all issued outstanding outstanding' : List Pending}
    {op : Pending} (suffix : (op :: issued) <:+ all) (perm : outstanding'.Perm (op :: outstanding)) :
    unlanded word all (op :: issued) outstanding' = unlanded word all issued outstanding := by
  obtain ⟨later, rfl⟩ := suffix
  simp only [unlanded, contributions_perm word perm, contributions_append, contributions_cons]
  rw [add_tsub_cancel_right, ← add_assoc, add_tsub_cancel_right]
  abel

theorem unlanded_complete {word : Nat} {all issued before after : List Pending} {op : Pending} :
    unlanded word all issued (before ++ op :: after) =
      op.added word + unlanded word all issued (before ++ after) := by
  simp only [unlanded, contributions_append, contributions_cons, add_assoc]
  rw [add_left_comm]

theorem unlanded_done (word : Nat) (all : List Pending) : unlanded word all all [] = 0 := by
  have := add_tsub_cancel_right 0 (contributions word all)
  rw [zero_add] at this
  rw [unlanded, this]
  rfl

theorem unlanded_start (word : Nat) (all : List Pending) :
    unlanded word all [] [] = contributions word all := by
  simp [unlanded, contributions]

/-- Changing one wave's part by `change` changes the sum by it. -/
theorem sum_waves_change {Group : Type} [DecidableEq Group] [Fintype Group] {waves : Nat}
    (part part' : Group → Fin waves → Multiset Word) (g : Group) (i : Fin waves)
    (change : Multiset Word) (here : part g i = change + part' g i)
    (others : ∀ h j, (h, j) ≠ (g, i) → part h j = part' h j) :
    ∑ h, ∑ j, part h j = change + ∑ h, ∑ j, part' h j := by
  simp only [← Fintype.sum_prod_type']
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (g, i)),
    ← Finset.add_sum_erase _ (fun x : Group × Fin waves => part' x.1 x.2) (Finset.mem_univ (g, i))]
  simp only [here, add_assoc]
  congr 2
  exact Finset.sum_congr rfl fun x member => others x.1 x.2 (Finset.ne_of_mem_erase member)

end AMDGPU
