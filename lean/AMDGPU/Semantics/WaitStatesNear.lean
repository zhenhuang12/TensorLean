import AMDGPU.Semantics.WaitStates

/-!
A shorter check for the wait states of a program. `unspaced` looks 20 states ahead of every instruction, which
only matrix products need. `spacedNear` looks as far ahead as the first instruction may require.
-/

namespace AMDGPU.Instr

/-- A bound of the wait states that any instruction requires after this one. -/
def reach (first : Instr) : Nat :=
  if first.matrix?.isSome then maxStates
  else if first.isValu && !first.swrites.isEmpty then 5 else 2

theorem requiredStates_le_reach (target : Target) (first second : Instr) :
    requiredStates target first second ≤ first.reach := by
  have choose : ∀ condition states, when condition states ≤ states := by
    intro condition states; unfold when; split <;> omega
  have never : ∀ others, meets [] others = false := fun _ => rfl
  unfold reach
  split
  · exact requiredStates_le target first second
  rename_i plain
  have none : first.matrix? = none := by simpa using plain
  refine Nat.max_le.mpr ⟨?_, ?_⟩
  · simp only [scalarRules, List.foldl_cons, List.foldl_nil, Nat.max_le]
    have small : ∀ limit, 2 ≤ limit → ∀ condition states, states ≤ 2 → when condition states ≤ limit :=
      fun limit two condition states less => (choose condition states).trans (less.trans two)
    split
    · refine ⟨⟨⟨⟨⟨⟨by omega, ?_⟩, small 5 (by omega) _ _ (by omega)⟩, small 5 (by omega) _ _ (by omega)⟩,
        small 5 (by omega) _ _ (by omega)⟩, small 5 (by omega) _ _ (by omega)⟩,
        small 5 (by omega) _ _ (by split <;> omega)⟩
      split <;>
        first
        | exact Nat.max_le.mpr ⟨(choose _ _).trans (by omega), (choose _ _).trans (by omega)⟩
        | exact (choose _ _).trans (by omega)
        | omega
    · rename_i silent
      have sgprs : (if first.isValu = true then first.swrites else []) = [] := by
        cases valu : first.isValu <;> simp_all
      simp only [sgprs, never]
      refine ⟨⟨⟨⟨⟨⟨by omega, ?_⟩, small 2 (by omega) _ _ (by omega)⟩, small 2 (by omega) _ _ (by omega)⟩,
        small 2 (by omega) _ _ (by omega)⟩, small 2 (by omega) _ _ (by omega)⟩,
        small 2 (by omega) _ _ (by split <;> omega)⟩
      split <;>
        first
        | exact Nat.max_le.mpr ⟨(choose _ _).trans (by omega), by simp [when]⟩
        | exact (choose _ _).trans (by omega)
        | simp [when]
  · simp only [matrixRules, none]
    exact (choose _ _).trans (by split <;> omega)

/-- `pathsSpacedAfter` up to `limit` states. -/
def pathsSpacedWithin (target : Target) (program : Nat → Option (Instr × Nat)) (first : Instr) (limit : Nat) :
    (fuel elapsed pc : Nat) → Bool
  | 0, elapsed, _ => Nat.ble limit elapsed
  | fuel + 1, elapsed, pc =>
    Nat.ble limit elapsed || match program pc with
      | none => true
      | some (second, size) => Nat.ble (requiredStates target first second) elapsed &&
        (second.successors (pc + size)).all
          (pathsSpacedWithin target program first limit fuel (elapsed + second.providedStates))

section

variable {target : Target} {program : Nat → Option (Instr × Nat)} {first : Instr} {limit : Nat}
  (provides : ∀ pc instr size, program pc = some (instr, size) → 0 < instr.providedStates)
  (bound : ∀ second, requiredStates target first second ≤ limit)
include provides bound

theorem pathsSpacedAfter_of_late : ∀ fuel elapsed pc, limit ≤ elapsed → maxStates ≤ elapsed + fuel →
    pathsSpacedAfter target program first fuel elapsed pc = true
  | 0, elapsed, _, _, enough => decide_eq_true enough
  | fuel + 1, elapsed, pc, late, enough => by
    unfold pathsSpacedAfter
    refine Bool.or_eq_true_iff.mpr (.inr ?_)
    cases fetch : program pc with
    | none => rfl
    | some fetched =>
      obtain ⟨second, size⟩ := fetched
      have provided := provides pc second size fetch
      refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true ((bound second).trans late), List.all_eq_true.mpr ?_⟩
      exact fun next _ => pathsSpacedAfter_of_late fuel _ next (by omega) (by omega)

theorem pathsSpacedAfter_of_within : ∀ fuel near elapsed pc, maxStates ≤ elapsed + fuel →
    pathsSpacedWithin target program first limit near elapsed pc = true →
      pathsSpacedAfter target program first fuel elapsed pc = true
  | fuel, 0, elapsed, pc, enough, checked =>
    pathsSpacedAfter_of_late provides bound fuel elapsed pc (Nat.le_of_ble_eq_true checked) enough
  | 0, _ + 1, _, _, enough, _ => decide_eq_true enough
  | fuel + 1, near + 1, elapsed, pc, enough, checked => by
    unfold pathsSpacedWithin at checked
    rcases Bool.or_eq_true_iff.mp checked with late | checked
    · exact pathsSpacedAfter_of_late provides bound _ elapsed pc (Nat.le_of_ble_eq_true late) enough
    unfold pathsSpacedAfter
    refine Bool.or_eq_true_iff.mpr (.inr ?_)
    cases fetch : program pc with
    | none => rfl
    | some fetched =>
      obtain ⟨second, size⟩ := fetched
      have provided := provides pc second size fetch
      simp only [fetch, Bool.and_eq_true, List.all_eq_true] at checked
      refine Bool.and_eq_true_iff.mpr
        ⟨decide_eq_true (Nat.le_of_ble_eq_true checked.1), List.all_eq_true.mpr ?_⟩
      exact fun next member =>
        pathsSpacedAfter_of_within fuel near _ next (by omega) (checked.2 next member)

end

/-- The instruction at `pc` provides a wait state and has all its own ones on every path. -/
def spacedNearAt (target : Target) (program : Nat → Option (Instr × Nat)) (pc : Nat) : Bool :=
  match program pc with
  | none => true
  | some (first, size) => Nat.blt 0 first.providedStates && (first.successors (pc + size)).all
      (pathsSpacedWithin target program first first.reach first.reach 0)

def spacedNear (target : Target) (program : Nat → Option (Instr × Nat)) (length : Nat) : Bool :=
  (List.range length).all (spacedNearAt target program)

/-- The shorter check accepts no program that `unspaced` reports. -/
theorem unspaced_of_near {target : Target} {program : Nat → Option (Instr × Nat)} {length : Nat}
    (outside : ∀ pc, length ≤ pc → program pc = none) (near : spacedNear target program length = true) :
    unspaced target program length = [] := by
  have every : ∀ pc, pc < length → spacedNearAt target program pc = true := fun pc inside =>
    List.all_eq_true.mp near pc (List.mem_range.mpr inside)
  have provides : ∀ pc instr size, program pc = some (instr, size) → 0 < instr.providedStates := by
    intro pc instr size fetch
    have inside : pc < length := by
      by_contra out
      rw [outside pc (Nat.le_of_not_lt out)] at fetch
      exact nomatch fetch
    have here := every pc inside
    simp only [spacedNearAt, fetch, Bool.and_eq_true] at here
    exact Nat.le_of_ble_eq_true here.1
  refine List.filter_eq_nil_iff.mpr fun pc member => ?_
  have here := every pc (List.mem_range.mp member)
  have spaced : spacedAt target program pc = true := by
    unfold spacedAt
    cases fetch : program pc with
    | none => rfl
    | some fetched =>
      obtain ⟨first, size⟩ := fetched
      simp only [spacedNearAt, fetch, Bool.and_eq_true, List.all_eq_true] at here
      exact List.all_eq_true.mpr fun next found => pathsSpacedAfter_of_within provides
        (requiredStates_le_reach target first) maxStates first.reach 0 next (by omega) (here.2 next found)
  simp [spaced]

end AMDGPU.Instr
