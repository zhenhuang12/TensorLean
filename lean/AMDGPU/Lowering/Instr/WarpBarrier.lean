import AMDGPU.Lowering.Instr.WarpBarrierSpec

/-! Proofs for the barrier without a count and for numbers from a counter. -/

namespace AMDGPU.Lowering.Rows

variable {Group : Type} [DecidableEq Group] {waves : Nat}

/-- Words that fit a round, complete or not, fit the settled round. -/
theorem settled {warps : Nat} {round : WarpRound} {words : Nat → Nat}
    (live : ∀ warp < warps, warp ∉ round.ended → words warp = if warp ∈ round.arrived then round.number + 1 else round.number)
    (ended : ∀ warp < warps, warp ∈ round.ended → words warp = endedWord) :
    WordsStand warps (WarpRound.settle warps round) words := by
  unfold WarpRound.settle
  split_ifs with done
  · refine ⟨fun warp small alive => ?_, ended, fun again => again.1 rfl⟩
    rw [live warp small alive, if_pos ((done.2 warp small).resolve_left alive), if_neg List.not_mem_nil]
  · exact ⟨live, ended, done⟩

theorem warp_barrier_expected : WarpBarrierExpected := by
  intro warps some_
  refine ⟨⟨fun _ _ _ => rfl, fun _ _ member => absurd member List.not_mem_nil, fun done => done.1 rfl⟩, ?_⟩
  intro round words stands few warp small alive
  -- No word is below the number of the round.
  have least : ∀ other < warps, round.number ≤ words other := fun other inside => by
    by_cases gone : other ∈ round.ended
    · rw [stands.ended other inside gone]; omega
    · rw [stands.live other inside gone]; split_ifs <;> omega
  -- While somebody has arrived, somebody is missing.
  have missing : round.arrived ≠ [] → ∃ other < warps, words other = round.number := fun some_ => by
    by_contra none
    refine stands.opened ⟨some_, fun other inside => ?_⟩
    by_contra out
    rw [not_or] at out
    exact none ⟨other, inside, by rw [stands.live other inside out.1, if_neg out.2]⟩
  have value : arriveWord warps words warp = round.number + 1 := by
    unfold arriveWord
    have mine := stands.live warp small alive
    by_cases before : warp ∈ round.arrived
    · rw [if_pos before] at mine
      obtain ⟨other, inside, low⟩ := missing (List.ne_nil_of_mem before)
      rw [if_neg fun all => by have := all other inside; omega, mine]
    · rw [if_neg before] at mine
      rw [if_pos fun other inside => by rw [mine]; exact least other inside, mine]
  refine ⟨settled (fun other inside alive' => ?_) (fun other inside gone => ?_),
    settled (fun other inside alive' => ?_) (fun other inside gone => ?_), ⟨value, by omega⟩, fun ticket high positive arrived => ?_⟩
  · by_cases same : other = warp
    · subst same
      rw [Function.update_self, value, if_pos (by simp)]
    · rw [Function.update_of_ne same, stands.live other inside alive']
      simp [same]
  · have same : other ≠ warp := fun same => alive (same ▸ gone)
    rw [Function.update_of_ne same]
    exact stands.ended other inside gone
  · simp only [List.mem_append, List.mem_singleton, not_or] at alive'
    rw [Function.update_of_ne alive'.2]
    exact stands.live other inside alive'.1
  · by_cases same : other = warp
    · rw [same, Function.update_self]
    · rw [Function.update_of_ne same]
      simp only [List.mem_append, List.mem_singleton, same, or_false] at gone
      exact stands.ended other inside gone
  · refine ⟨fun all => ?_, fun low other inside => low.trans (least other inside)⟩
    by_contra above
    obtain ⟨other, inside, low⟩ := missing (arrived (by omega))
    have := all other inside
    omega

theorem claims_expected : ClaimsExpected Group waves := by
  intro program place clusters handed m claims few
  have whole : handed = List.range handed.length ∧ counter m place = handed.length := by
    induction claims with
    | start zero => exact ⟨rfl, zero⟩
    | other _ _ same ih => rw [same]; exact ih few
    | claim _ _ next ih =>
      rw [List.length_append, List.length_singleton] at few ⊢
      obtain ⟨list, value⟩ := ih (by omega)
      refine ⟨?_, by rw [next, value, Nat.mod_eq_of_lt few]⟩
      rw [List.range_succ, value]
      exact congrArg (· ++ _) list
  refine ⟨whole.1, whole.2, fun cluster _ => ?_⟩
  rw [whole.1, List.length_range]
  by_cases taken : cluster < handed.length
  · rw [if_pos taken]
    exact List.count_eq_one_of_mem List.nodup_range (List.mem_range.mpr taken)
  · rw [if_neg taken]
    exact List.count_eq_zero.mpr fun member => taken (List.mem_range.mp member)

theorem cluster_number_expected : ClusterNumberExpected := by
  intro nx ny nz hx hy coordinates
  refine ⟨fun number small => ⟨Nat.mod_lt _ hx, Nat.mod_lt _ hy, ?_⟩, fun a b same => ?_, fun x x_ y y_ z z_ => ⟨?_, ?_⟩⟩
  · change number / nx / ny < nz
    rw [Nat.div_div_eq_div_mul]
    exact Nat.div_lt_of_lt_mul small
  · simp only [coordinates, Prod.mk.injEq] at same
    rw [← Nat.mod_add_div a nx, ← Nat.mod_add_div b nx, same.1, ← Nat.mod_add_div (a / nx) ny, ← Nat.mod_add_div (b / nx) ny,
      same.2.1, same.2.2]
  · have inner : y + ny * z < ny * nz := by
      have := Nat.mul_le_mul_left ny (Nat.succ_le_of_lt z_)
      rw [Nat.mul_succ] at this
      omega
    have outer := Nat.mul_le_mul_left nx (Nat.succ_le_of_lt inner)
    rw [Nat.mul_succ, ← Nat.mul_assoc] at outer
    omega
  · have first : (x + nx * (y + ny * z)) / nx = y + ny * z := by
      rw [Nat.add_mul_div_left _ _ hx, Nat.div_eq_of_lt x_, Nat.zero_add]
    have second : (y + ny * z) / ny = z := by rw [Nat.add_mul_div_left _ _ hy, Nat.div_eq_of_lt y_, Nat.zero_add]
    simp only [coordinates, first, second, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt x_, Nat.mod_eq_of_lt y_]

end AMDGPU.Lowering.Rows
