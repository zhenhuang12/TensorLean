import AMDGPU.Semantics.Machine

/-!
What a wait on `LGKM_CNT` says about each outstanding operation. LDS operations complete in issue
order and scalar loads in any order, so a positive count covers all but the last LDS operations and no
scalar load.
-/

namespace AMDGPU

/-- The operations that complete in issue order. -/
def ordered (ops : List Pending) : List Pending := ops.filter (·.cache != .scalar)

/-- How many operations are outstanding behind `op` for certain while it is. -/
def behind (op : Pending) (rest : List Pending) : Nat :=
  if op.cache = .scalar then 0 else (ordered rest).length

/-- The operations that may be outstanding when at most `count` are. -/
def keptAtMost (count : Nat) : List Pending → List Pending
  | [] => []
  | op :: rest =>
    if behind op rest < count then op :: keptAtMost count rest else keptAtMost count rest

/-- `left` is what completions leave of `issued`. An ordered operation is left only with all ordered
operations behind it. -/
inductive Remains : (left issued : List Pending) → Prop where
  | nil : Remains [] []
  | keep {left issued op} (rest : Remains left issued)
      (behind : op.cache = .scalar ∨ (ordered left).length = (ordered issued).length) :
      Remains (op :: left) (op :: issued)
  | drop {left issued op} (rest : Remains left issued) : Remains left (op :: issued)

namespace Remains

theorem none : ∀ issued, Remains [] issued
  | [] => .nil
  | _ :: issued => .drop (none issued)

theorem sublist {left issued : List Pending} (h : Remains left issued) : left.Sublist issued := by
  induction h with
  | nil => exact .slnil
  | keep _ _ ih => exact ih.cons_cons _
  | drop _ ih => exact ih.cons _

theorem append {left issued : List Pending} (h : Remains left issued) (op : Pending) :
    Remains (left ++ [op]) (issued ++ [op]) := by
  induction h with
  | nil => exact .keep .nil (.inr rfl)
  | @keep left issued head _ behind ih =>
    refine .keep ih (behind.imp_right fun same => ?_)
    change (ordered (left ++ [op])).length = (ordered (issued ++ [op])).length
    simp only [ordered, List.filter_append, List.length_append] at same ⊢
    omega
  | drop _ ih => exact .drop ih

/-- Completing a scalar load, or the oldest ordered operation. -/
theorem complete {left issued : List Pending} (h : Remains left issued) :
    ∀ {before op after}, left = before ++ op :: after →
      (op.cache = .scalar ∨ ∀ old ∈ before, old.cache = .scalar) →
      Remains (before ++ after) issued := by
  induction h with
  | nil => intro before op after split; simp at split
  | drop _ ih => exact fun split first => .drop (ih split first)
  | @keep left issued head rest behind ih =>
    intro before op after split first
    cases before with
    | nil =>
      obtain ⟨-, rfl⟩ := List.cons.inj split
      exact .drop rest
    | cons first' before =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj split
      refine .keep (ih rfl (first.imp_right fun all old member => all old (by simp [member]))) ?_
      rcases behind with scalar | same
      · exact .inl scalar
      · rcases first with scalar | all
        · refine .inr (Eq.trans ?_ same)
          simp [ordered, scalar]
        · exact .inl (all head (by simp))

theorem ordered_length_le {left issued : List Pending} (h : left.Sublist issued) :
    (ordered left).length ≤ (ordered issued).length := (h.filter _).length_le

end Remains

theorem keptAtMost_sublist (count : Nat) (ops : List Pending) :
    (keptAtMost count ops).Sublist ops := by
  induction ops with
  | nil => exact .slnil
  | cons op rest ih =>
    simp only [keptAtMost]
    split
    · exact ih.cons_cons _
    · exact ih.cons _

/-- A wait that passes with at most `count` operations left leaves only `keptAtMost count`. -/
theorem Remains.wait {left issued : List Pending} (h : Remains left issued) {count : Nat} :
    left.length ≤ count → Remains left (keptAtMost count issued) := by
  induction h with
  | nil => exact fun _ => .nil
  | drop rest ih =>
    intro few
    simp only [keptAtMost]
    split
    · exact .drop (ih few)
    · exact ih few
  | @keep left issued op rest behind ih =>
    intro few
    simp only [List.length_cons] at few
    have less := ih (by omega)
    have inside : AMDGPU.behind op issued < count := by
      unfold AMDGPU.behind
      split
      · omega
      · rename_i vector
        have := (List.filter_sublist (p := (·.cache != Cache.scalar)) (l := left)).length_le
        have same := behind.resolve_left vector
        simp only [ordered] at same ⊢
        omega
    simp only [keptAtMost, inside, ↓reduceIte]
    refine .keep less (behind.imp_right fun same => Nat.le_antisymm ?_ ?_)
    · exact ordered_length_le less.sublist
    · rw [same]; exact ordered_length_le (keptAtMost_sublist count issued)

/-- The last two LDS operations may be left, and so may any scalar load. -/
example : keptAtMost 2 [.sload 0 [0], .store .lds [], .sload 4 [0], .store .lds [(0, 0)],
    .store .lds [(4, 0)]] =
    [.sload 0 [0], .sload 4 [0], .store .lds [(0, 0)], .store .lds [(4, 0)]] := rfl

/-- `lgkmcnt(0)` leaves nothing. -/
theorem keptAtMost_zero (ops : List Pending) : keptAtMost 0 ops = [] := by
  induction ops with
  | nil => rfl
  | cons op rest ih => simp [keptAtMost, ih]

end AMDGPU
