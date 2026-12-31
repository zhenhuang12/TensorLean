import AMDGPU.Lowering.Instr.GatherSpec
import AMDGPU.Lowering.Instr.ScanRows

namespace AMDGPU.Lowering.Rows

theorem gather_lane (s dst : Nat) (lane : Fin 64) (origin : Origin) (r : Regs) :
    ∃ r', Run (gatherLane s dst lane origin) r r' ∧
      (∀ other : Fin 64, (r'.vgpr dst)[other] = if other = lane then origin.value r else (r.vgpr dst)[other]) ∧
      Keeps r r' [dst] [s] := by
  obtain ⟨r₁, run₁, value₁, keeps₁⟩ : ∃ r₁, Run ((gatherLane s dst lane origin).take 1) r r₁ ∧ r₁.sgpr s = origin.value r ∧
      Keeps r r₁ [] [s] := by
    cases origin with
    | of register from' => exact read_lane r s register from'
    | word value => exact set_scalar r s value
  obtain ⟨r₂, run₂, value₂, keeps₂⟩ := write_lane r₁ dst s lane
  refine ⟨r₂, ?_, fun other => ?_, (keeps₁.append keeps₂).mono (by simp) (by simp)⟩
  · have both := run₁.append run₂
    cases origin <;> exact both
  · rw [value₂ other, value₁]
    simp only [keeps₁.1 dst List.not_mem_nil]

theorem gather_register (s dst : Nat) (origin : Fin 64 → Origin) (lanes : List (Fin 64)) (unique : lanes.Nodup) (r : Regs)
    (apart : ∀ lane register from', origin lane = .of register from' → register ≠ dst) :
    ∃ r', Run (lanes.flatMap fun lane => gatherLane s dst lane (origin lane)) r r' ∧
      (∀ other : Fin 64, (r'.vgpr dst)[other] = if other ∈ lanes then (origin other).value r else (r.vgpr dst)[other]) ∧
      Keeps r r' [dst] [s] := by
  induction lanes generalizing r with
  | nil => exact ⟨r, .nil r, fun _ => by simp, fun _ _ => rfl, fun _ _ => rfl⟩
  | cons lane lanes step =>
    obtain ⟨fresh, unique⟩ := List.nodup_cons.mp unique
    obtain ⟨r₁, run₁, value₁, keeps₁⟩ := gather_lane s dst lane (origin lane) r
    obtain ⟨r₂, run₂, value₂, keeps₂⟩ := step unique r₁
    refine ⟨r₂, run₁.append run₂, fun other => ?_, (keeps₁.append keeps₂).mono (by simp) (by simp)⟩
    rw [value₂ other, value₁ other]
    have same : (origin other).value r₁ = (origin other).value r := by
      cases found : origin other with
      | of register from' => simp only [Origin.value, keeps₁.1 register (by simpa using apart other register from' found)]
      | word value => rfl
    rw [same]
    simp only [List.mem_cons]
    by_cases first : other = lane
    · subst first
      simp [fresh]
    · simp [first]

theorem gather_expected : GatherExpected := by
  intro s first count origin r apart
  suffices some_ : ∀ n ≤ count, ∃ r', Run (gather s first n origin) r r' ∧
      (∀ index < n, ∀ lane : Fin 64, (r'.vgpr (first + index))[lane] = (origin index lane).value r) ∧
      Keeps r r' ((List.range n).map (first + ·)) [s] from some_ count le_rfl
  intro n
  induction n with
  | zero => exact fun _ => ⟨r, .nil r, fun _ impossible => absurd impossible (Nat.not_lt_zero _), fun _ _ => rfl, fun _ _ => rfl⟩
  | succ n step =>
    intro small
    obtain ⟨r₁, run₁, value₁, keeps₁⟩ := step (by omega)
    obtain ⟨r₂, run₂, value₂, keeps₂⟩ := gather_register s (first + n) (origin n) (List.finRange 64) (List.nodup_finRange 64) r₁
      fun lane register from' found => by
        have := apart n (by omega) lane register from' found
        omega
    refine ⟨r₂, ?_, fun index inside lane => ?_, (keeps₁.append keeps₂).mono (fun index member => ?_) (by simp)⟩
    · have both := run₁.append run₂
      rw [gather, List.range_succ, List.flatMap_append, List.flatMap_singleton]
      exact both
    · by_cases last : index = n
      · subst last
        rw [value₂, ite_eq_left (List.mem_finRange lane)]
        cases found : origin index lane with
        | word value => rfl
        | of register from' =>
          have away := apart index (by omega) lane register from' found
          have same : r₁.vgpr register = r.vgpr register := keeps₁.1 register fun member => by
            simp only [List.mem_map, List.mem_range] at member
            omega
          simp only [Origin.value, same]
      · have same : r₂.vgpr (first + index) = r₁.vgpr (first + index) := keeps₂.1 _ (by simp; omega)
        simp only [same]
        exact value₁ index (by omega) lane
    · simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at member ⊢
      rcases member with ⟨k, below, rfl⟩ | rfl
      · exact ⟨k, by omega, rfl⟩
      · exact ⟨n, by omega, rfl⟩

end AMDGPU.Lowering.Rows
