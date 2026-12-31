import AMDGPU.Reconstruct.RunSpec
import AMDGPU.Reconstruct.Sound

/-! Following waves through control flow yields the path a valid plan needs. -/

namespace AMDGPU.Plan

variable {Group : Type} {waves : Nat} {P : Plan Group waves} {program : Program}
  {access : Access} {g : Group} {i : Fin waves}

theorem Moves.unique {x y z : Point} (first : P.Moves .none program access g i x y)
    (second : P.Moves .none program access g i x z) : y = z := by
  cases first with
  | regs _ fetch _ effect | memory _ fetch _ effect | wait _ fetch _ effect
  | barrier _ fetch effect | exit _ fetch _ effect =>
    cases second with
    | regs _ fetch' _ effect' | memory _ fetch' _ effect' | wait _ fetch' _ effect'
    | barrier _ fetch' effect' | exit _ fetch' _ effect' =>
      cases fetch.symm.trans fetch'
      cases effect.symm.trans effect' <;> rfl

theorem next_unique_expected : NextUniqueExpected :=
  fun _ _ _ _ _ _ _ _ _ _ first second => first.moves_none.unique second.moves_none

theorem conditional_expected : ConditionalExpected := by
  intro Group waves P program access g i x y cond offset size active fetch clear taken falls
  have step := Next.regs (P := P) (access := access) (g := g) (i := i) active fetch clear
    (writes := []) rfl
  cases holds : cond.eval x.regs with
  | true => exact .head (by simpa [holds, Regs.setAll] using step) (taken holds)
  | false => exact .head (by simpa [holds, Regs.setAll] using step) (falls holds)

theorem loop_expected : LoopExpected := by
  intro Group waves P program access g i invariant exit measure body
  have : ∀ bound x, measure x < bound → invariant x →
      ∃ y, P.Reaches program access g i x y ∧ exit y := by
    intro bound
    induction bound with
    | zero => intro x low; omega
    | succ bound ih =>
      intro x low holds
      obtain ⟨y, run, done | ⟨again, less⟩⟩ := body x holds
      · exact ⟨y, run, done⟩
      · obtain ⟨z, rest, done⟩ := ih y (by omega) again
        exact ⟨z, run.trans rest, done⟩
  exact fun x => this _ x (Nat.lt_succ_self _)

theorem counted_loop_expected : CountedLoopExpected := by
  intro Group waves P program access g i trips head body
  induction trips with
  | zero => exact .refl
  | succ trips ih => exact (ih fun k small => body k (by omega)).trans (body trips (by omega))

/-- Operations stay recorded as issued. -/
theorem Reaches.issued {x y : Point} (run : P.Reaches program access g i x y) :
    ∀ op ∈ x.issued, op ∈ y.issued := by
  induction run with
  | refl => exact fun _ => id
  | tail _ next ih =>
    intro op member
    have := ih op member
    cases next.moves_none with
    | @memory _ _ queue => cases queue <;> simp [emit, push, this]
    | _ => simp [this]

/-- A run as a sequence of points. -/
theorem Reaches.exists_points {x y : Point} (run : P.Reaches program access g i x y) :
    ∃ (point : Nat → Point) (length : Nat), point 0 = x ∧ point length = y ∧
      ∀ n < length, P.Next program access g i (point n) (point (n + 1)) := by
  induction run with
  | refl => exact ⟨fun _ => x, 0, rfl, rfl, by simp⟩
  | @tail y z _ next ih =>
    obtain ⟨point, length, first, last, steps⟩ := ih
    refine ⟨fun n => if n ≤ length then point n else z, length + 1, by simp [first], by simp,
      fun n small => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp small with less | rfl
    · simpa [less.le, Nat.succ_le_of_lt less] using steps n less
    · simpa [last] using next

/-- Every point reached from the first and leading to a finished last one is on the sequence. -/
theorem Reaches.on_points {point : Nat → Point} {length : Nat}
    (steps : ∀ n < length, P.Next program access g i (point n) (point (n + 1)))
    (finished : (point length).finished = true) {y : Point}
    (run : P.Reaches program access g i (point 0) y) : ∃ n ≤ length, point n = y := by
  induction run with
  | refl => exact ⟨0, Nat.zero_le _, rfl⟩
  | tail _ next ih =>
    obtain ⟨n, bound, rfl⟩ := ih
    rcases Nat.lt_or_ge n length with less | past
    · exact ⟨n + 1, less, next_unique_expected _ _ _ _ _ _ _ _ _ _ (steps n less) next⟩
    · obtain rfl : n = length := Nat.le_antisymm bound past
      rw [next.active] at finished
      cases finished

namespace Phases

variable {start : Machine Group waves} {barriers : Group → Fin waves → Nat}
  {enter leave : Group → Fin waves → Nat → Point}
  (V : P.Phases program access start barriers enter leave)
include V

theorem reaches_enter (g : Group) (i : Fin waves) (k : Nat) (bound : k ≤ barriers g i) :
    P.Reaches program access g i (enter g i 0) (enter g i k) := by
  induction k with
  | zero => exact .refl
  | succ k ih =>
    exact ((ih (by omega)).trans (V.within g i k (by omega))).tail (V.barrier g i k (by omega)).1

theorem reaches_last (g : Group) (i : Fin waves) (k : Nat) (bound : k ≤ barriers g i) :
    P.Reaches program access g i (leave g i k) (leave g i (barriers g i)) := by
  induction h : barriers g i - k generalizing k with
  | zero => obtain rfl : k = barriers g i := by omega
            exact .refl
  | succ rest ih =>
    exact .head (V.barrier g i k (by omega)).1
      ((V.within g i (k + 1) (by omega)).trans (ih (k + 1) (by omega) (by omega)))

/-- The phases of every wave form the path of a valid plan. -/
theorem exists_valid : ∃ path, P.Valid program access start path := by
  have whole := fun g i => Reaches.exists_points
    ((V.within g i 0 (Nat.zero_le _)).trans (V.reaches_last g i 0 (Nat.zero_le _)))
  choose point length first last steps using whole
  have finished : ∀ g i, (point g i (length g i)).finished = true := fun g i => by
    rw [last]; exact (V.finished g i).1
  refine ⟨⟨point, length, fun g => Finset.univ.sup (barriers g)⟩, ?_⟩
  refine { waves_start := fun g i => ?_, points_start := fun g i => ?_
           global_start := V.global_start, lds_start := V.lds_start, next := steps
           finished := finished, barriers := fun g i => ?_, stale_start := V.stale_start
           sums_apart := fun g i => ?_, sums := fun word kind aligned sum => ?_
           global_covered := fun byte plain => ?_, lds_covered := fun g k small byte => ?_ }
  · dsimp only; rw [first]; exact V.launched g i
  · dsimp only
    have := V.first g i
    rw [first, this]
  · dsimp only; rw [last, (V.finished g i).2]; exact Finset.le_sup (Finset.mem_univ i)
  · dsimp only; rw [last]; exact V.sums_apart g i
  · dsimp only; simp only [last]; exact V.sums word kind aligned sum
  · refine (V.global_covered byte plain).imp_right ?_
    rintro ⟨g, i, k, bound, op, member, stored⟩
    refine ⟨g, i, op, ?_, stored⟩
    dsimp only
    rw [last]
    exact Reaches.issued (V.reaches_last g i k bound) op member
  · obtain ⟨some, -, small⟩ := Finset.lt_sup_iff.mp (show k < Finset.univ.sup
        (barriers g) from small)
    refine (V.lds_covered g some k small byte).imp_right ?_
    rintro ⟨i, bound, covers⟩
    have run := (V.reaches_enter g i k bound).trans (V.within g i k bound)
    rw [← first] at run
    obtain ⟨n, within, same⟩ := Reaches.on_points (steps g i) (finished g i) run
    rcases Nat.lt_or_eq_of_le bound with before | rfl
    · obtain ⟨next, here, there⟩ := V.barrier g i k before
      refine ⟨i, n, within, ?_, fun less => ?_, ?_⟩ <;> dsimp only
      · rw [same, here]
      · rw [next_unique_expected _ _ _ _ _ _ _ _ _ _ (steps g i n less) (same ▸ next), there]
      · rw [same]; exact covers
    · refine ⟨i, n, within, ?_, fun less => ?_, ?_⟩ <;> dsimp only
      · rw [same, (V.finished g i).2]
      · have active := (steps g i n less).active
        rw [same, (V.finished g i).1] at active
        cases active
      · rw [same]; exact covers

end Phases

theorem phases_expected : PhasesExpected := by
  intro Group _ _ waves P program access start barriers enter leave phases
  obtain ⟨path, valid⟩ := phases.exists_valid
  exact ⟨_, valid.correct⟩

end AMDGPU.Plan
