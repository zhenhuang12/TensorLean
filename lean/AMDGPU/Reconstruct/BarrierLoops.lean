import AMDGPU.Reconstruct.BarrierLoop
import AMDGPU.Reconstruct.BarrierLoopsSpec

/-! LDS accesses of a program with several loops that contain barriers. -/

namespace AMDGPU.Timeline

variable {waves : Nat}

/-- Two accesses meet in no interval. -/
def Never (a b : Use waves) : Prop := ∀ count, Clear count a b

theorem never_shift {a b : Use waves} (distance : Nat) :
    Never (a.shift distance) (b.shift distance) ↔ Never a b := by
  constructor
  · intro clear count t less a₁ a₂ b₁ b₂
    exact clear (count + distance) (t + distance) (by omega) (Nat.add_le_add_right a₁ _) (Nat.add_le_add_right a₂ _)
      (Nat.add_le_add_right b₁ _) (Nat.add_le_add_right b₂ _)
  · intro clear count
    exact (clear count).move (distance := distance) rfl rfl rfl rfl rfl rfl rfl rfl fun t _ _ _ => by omega

theorem never_before {a b : Use waves} (before : a.last < b.first) : Never a b :=
  fun _ t _ _ a₂ b₁ _ => by omega

theorem shift_shift (use : Use waves) (m n : Nat) : (use.shift m).shift n = use.shift (m + n) := by
  simp only [Use.shift, Nat.add_assoc]

theorem laid_shift (distance : Nat) : ∀ (pieces : List (Piece waves)) (counts : List Nat) (start : Nat),
    laid (start + distance) pieces counts = (laid start pieces counts).map (·.shift distance)
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | piece :: rest, count :: counts, start => by
    rw [laid, laid, List.map_append, List.map_flatMap,
      show start + distance + count * piece.period = start + count * piece.period + distance by omega,
      laid_shift distance rest counts]
    refine congrArg (· ++ _) (List.flatMap_congr fun pass _ => ?_)
    rw [List.map_map]
    refine List.map_congr_left fun use _ => ?_
    rw [Function.comp_apply, shift_shift]
    exact congrArg use.shift (by omega)

/-- What the statement asks of each piece. -/
def Short (reach : Nat) (pieces : List (Piece waves)) : Prop :=
  ∀ piece ∈ pieces, (piece.repeats = true → reach ≤ piece.period) ∧ ∀ use ∈ piece.uses, use.last < piece.period + reach

theorem laid_first : ∀ {pieces : List (Piece waves)} {counts : List Nat} {start : Nat},
    ∀ use ∈ laid start pieces counts, start ≤ use.first
  | [], _, _, _, member | _ :: _, [], _, _, member => by cases member
  | piece :: rest, count :: counts, start, use, member => by
    rcases List.mem_append.mp member with member | member
    · obtain ⟨pass, -, member⟩ := List.mem_flatMap.mp member
      obtain ⟨use, -, rfl⟩ := List.mem_map.mp member
      show start ≤ use.first + (start + pass * piece.period); omega
    · have := laid_first use member; omega

theorem laid_last {reach : Nat} : ∀ {pieces : List (Piece waves)} {counts : List Nat} {start : Nat}, Short reach pieces →
    ∀ use ∈ laid start pieces counts, use.last < start + barriers pieces counts + reach
  | [], _, _, _, _, member | _ :: _, [], _, _, _, member => by cases member
  | piece :: rest, count :: counts, start, short, use, member => by
    rw [barriers]
    rcases List.mem_append.mp member with member | member
    · obtain ⟨pass, small, member⟩ := List.mem_flatMap.mp member
      obtain ⟨use, inside, rfl⟩ := List.mem_map.mp member
      have := (short piece List.mem_cons_self).2 use inside
      have wide := Nat.mul_le_mul_right piece.period (Nat.succ_le_of_lt (List.mem_range.mp small))
      rw [Nat.succ_mul] at wide
      show use.last + (start + pass * piece.period) < _; omega
    · have := laid_last (fun piece member => short piece (List.mem_cons_of_mem _ member)) use member; omega

theorem runs_none : ∀ pieces : List (Piece waves), ∃ counts, Runs pieces counts ∧ ∀ count ∈ counts, count < 2
  | [] => ⟨[], .nil, by simp⟩
  | piece :: rest => by
    obtain ⟨counts, runs, few⟩ := runs_none rest
    exact ⟨1 :: counts, .cons (fun _ => rfl) runs, by simpa using few⟩

/-- An access that starts before `reach` barriers have passed is also there if each loop runs at most once. -/
theorem laid_near {reach : Nat} : ∀ {pieces : List (Piece waves)} {counts : List Nat} {start : Nat}, Short reach pieces →
    Runs pieces counts → ∀ use ∈ laid start pieces counts, use.first < start + reach →
      ∃ counts', Runs pieces counts' ∧ (∀ count ∈ counts', count < 2) ∧ use ∈ laid start pieces counts'
  | [], _, _, _, _, _, member, _ | _ :: _, [], _, _, _, _, member, _ => by cases member
  | piece :: rest, count :: counts, start, short, runs, use, member, near => by
    obtain ⟨own, later⟩ := List.forall₂_cons.mp runs
    obtain ⟨wide, -⟩ := short piece List.mem_cons_self
    have short : Short reach rest := fun piece member => short piece (List.mem_cons_of_mem _ member)
    rcases List.mem_append.mp member with member | member
    · obtain ⟨pass, small, member⟩ := List.mem_flatMap.mp member
      have small := List.mem_range.mp small
      have first : pass = 0 := by
        by_contra later
        obtain ⟨use, -, rfl⟩ := List.mem_map.mp member
        change use.first + (start + pass * piece.period) < _ at near
        cases again : piece.repeats with
        | false => have := own again; omega
        | true =>
          have := wide again
          have := Nat.le_mul_of_pos_left piece.period (Nat.pos_of_ne_zero later)
          omega
      subst first
      obtain ⟨others, runs, few⟩ := runs_none rest
      exact ⟨1 :: others, .cons (fun _ => rfl) runs, by simpa using few,
        List.mem_append_left _ (List.mem_flatMap.mpr ⟨0, by simp, member⟩)⟩
    · have late := laid_first use member
      cases again : piece.repeats with
      | false =>
        obtain rfl := own again
        obtain ⟨others, runs, few, member⟩ := laid_near short later use member (by omega)
        exact ⟨1 :: others, .cons (fun _ => rfl) runs, by simpa using few, List.mem_append_right _ member⟩
      | true =>
        have := wide again
        have none : count = 0 := by
          by_contra some
          have := Nat.le_mul_of_pos_left piece.period (Nat.pos_of_ne_zero some)
          omega
        subst none
        obtain ⟨others, runs, few, member⟩ := laid_near short later use member (by omega)
        exact ⟨0 :: others, .cons (fun once => by rw [again] at once; cases once) runs, by simpa using few,
          List.mem_append_right _ member⟩

theorem laid_apart {reach : Nat} (positive : 0 < reach) : ∀ {pieces : List (Piece waves)}, Short reach pieces →
    (∀ counts, Runs pieces counts → (∀ count ∈ counts, count < 3) → (laid 0 pieces counts).Pairwise Never) →
    ∀ {counts : List Nat} {start : Nat}, Runs pieces counts → (laid start pieces counts).Pairwise Never
  | [], _, _, _, _, _ | _ :: _, _, _, [], _, _ => .nil
  | piece :: rest, short, few, count :: counts, start, runs => by
    obtain ⟨own, runs⟩ := List.forall₂_cons.mp runs
    obtain ⟨wide, brief⟩ := short piece List.mem_cons_self
    have short : Short reach rest := fun piece member => short piece (List.mem_cons_of_mem _ member)
    have moved (counts : List Nat) (runs : Runs (piece :: rest) counts) (small : ∀ count ∈ counts, count < 3)
        (start : Nat) : (laid start (piece :: rest) counts).Pairwise Never := by
      have := few counts runs small
      rw [← Nat.zero_add start, laid_shift, List.pairwise_map]
      exact this.imp fun clear => (never_shift start).mpr clear
    obtain ⟨others, otherRuns, otherFew⟩ := runs_none rest
    have small : ∀ count ∈ others, count < 3 := fun count member => by have := otherFew count member; omega
    have pass (start : Nat) : (piece.uses.map (·.shift start)).Pairwise Never := by
      have := (List.pairwise_append.mp (moved (1 :: others) (.cons (fun _ => rfl) otherRuns)
        (by simpa using small) start)).1
      simpa [List.range_succ] using this
    rw [laid, List.pairwise_append]
    refine ⟨List.pairwise_flatMap.mpr ⟨fun k _ => pass _, ?_⟩, ?_, ?_⟩
    · -- two passes
      refine List.pairwise_lt_range.imp_of_mem fun {k k'} inK inK' less a inA b inB => ?_
      have : count ≠ 1 := fun one => by
        have := List.mem_range.mp inK'; omega
      have again : piece.repeats = true := by
        cases again : piece.repeats with
        | false => exact (this (own again)).elim
        | true => rfl
      have := wide again
      by_cases next : k' = k + 1
      · subst next
        have := (List.pairwise_append.mp (moved (2 :: others)
          (.cons (fun once => by rw [again] at once; cases once) otherRuns) (by simpa using small)
          (start + k * piece.period))).1
        have := (List.pairwise_flatMap.mp this).2
        simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.pairwise_cons,
          List.mem_singleton, forall_eq, List.not_mem_nil, false_implies, implies_true, List.Pairwise.nil,
          and_true, Nat.zero_mul, Nat.add_zero, Nat.one_mul] at this
        exact this a inA b (by rwa [Nat.succ_mul, ← Nat.add_assoc] at inB)
      · obtain ⟨a, inside, rfl⟩ := List.mem_map.mp inA
        obtain ⟨b, -, rfl⟩ := List.mem_map.mp inB
        refine never_before ?_
        have := brief a inside
        have far := Nat.mul_le_mul_right piece.period (show k + 2 ≤ k' by omega)
        rw [Nat.add_mul] at far
        show a.last + (start + k * piece.period) < b.first + (start + k' * piece.period); omega
    · -- the other pieces
      refine laid_apart positive short (fun counts runs small => ?_) runs
      cases again : piece.repeats with
      | false =>
        have := (List.pairwise_append.mp (few (1 :: counts) (.cons (fun _ => rfl) runs) (by simpa using small))).2.1
        rw [laid_shift, List.pairwise_map] at this
        exact this.imp fun clear => (never_shift _).mp clear
      | true =>
        have := (List.pairwise_append.mp (few (0 :: counts)
          (.cons (fun once => by rw [again] at once; cases once) runs) (by simpa using small))).2.1
        simpa using this
    · intro a inA b inB
      obtain ⟨k, inK, inA⟩ := List.mem_flatMap.mp inA
      have inK := List.mem_range.mp inK
      obtain ⟨a₀, member, same⟩ := List.mem_map.mp inA
      have := brief a₀ member
      have late := laid_first b inB
      have ends : a.last = a₀.last + (start + k * piece.period) := by rw [← same]; rfl
      by_cases final : k + 1 = count
      · have total : start + count * piece.period = start + k * piece.period + piece.period := by
          rw [← final, Nat.succ_mul, Nat.add_assoc]
        by_cases near : b.first < start + count * piece.period + reach
        · obtain ⟨counts', runs', few', inB⟩ := laid_near short runs b inB near
          have := (List.pairwise_append.mp (moved (1 :: counts') (.cons (fun _ => rfl) runs')
            (by simpa using fun count member => by have := few' count member; omega)
            (start + k * piece.period))).2.2
          exact this a (List.mem_flatMap.mpr ⟨0, by simp, by simpa using inA⟩) b (by rwa [Nat.one_mul, ← total])
        · exact never_before (by omega)
      · have again : piece.repeats = true := by
          cases again : piece.repeats with
          | false => have := own again; omega
          | true => rfl
        have := wide again
        have far := Nat.mul_le_mul_right piece.period (show k + 2 ≤ count by omega)
        rw [Nat.add_mul] at far
        exact never_before (by omega)

theorem check_laid {reach : Nat} {pieces : List (Piece waves)} {counts : List Nat} (short : Short reach pieces) :
    check (barriers pieces counts + reach) (laid 0 pieces counts) = true ↔ (laid 0 pieces counts).Pairwise Never := by
  rw [check_iff]
  constructor
  · refine fun apart => apart.imp_of_mem fun {a b} inA _ clear count t _ a₁ a₂ => ?_
    have := laid_last short a inA
    exact clear t (by omega) a₁ a₂
  · exact fun apart => apart.imp fun clear => clear _

theorem loops_expected : LoopsExpected := by
  intro waves reach pieces positive short
  refine ⟨fun all counts runs _ => all counts runs, fun few counts runs => ?_⟩
  exact (check_laid short).mpr (laid_apart positive short
    (fun counts runs small => (check_laid short).mp (few counts runs small)) runs)

end AMDGPU.Timeline
