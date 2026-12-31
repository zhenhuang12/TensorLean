import AMDGPU.Reconstruct.BarrierLoopSpec
import AMDGPU.Reconstruct.LdsTimeline

/-! LDS accesses of a loop that contains barriers. -/

namespace AMDGPU.Timeline

variable {waves : Nat}

/-- Two accesses do not meet in the first `count` intervals. -/
def Clear (count : Nat) (a b : Use waves) : Prop := ∀ t < count, a.first ≤ t → t ≤ a.last → b.first ≤ t → t ≤ b.last →
  a.writes = true ∨ b.writes = true → ∀ byte, ¬(a.bytes.testBit byte = true ∧ b.bytes.testBit byte = true)

theorem check_iff (count : Nat) (uses : List (Use waves)) : check count uses = true ↔ uses.Pairwise (Clear count) := by
  rw [decision_expected]
  constructor
  · intro all
    refine List.pairwise_iff_getElem.mpr fun m n boundA boundB less => ?_
    exact all m n _ _ less (List.getElem?_eq_getElem boundA) (List.getElem?_eq_getElem boundB)
  · intro apart m n a b less foundA foundB
    obtain ⟨boundA, rfl⟩ := List.getElem?_eq_some_iff.mp foundA
    obtain ⟨boundB, rfl⟩ := List.getElem?_eq_some_iff.mp foundB
    exact List.pairwise_iff_getElem.mp apart m n boundA boundB less

/-- The same two accesses, moved by a common distance. -/
theorem Clear.move {count count' distance : Nat} {a b a' b' : Use waves} (clear : Clear count a b)
    (firstA : a'.first = a.first + distance) (lastA : a'.last = a.last + distance)
    (firstB : b'.first = b.first + distance) (lastB : b'.last = b.last + distance)
    (writesA : a'.writes = a.writes) (writesB : b'.writes = b.writes) (bytesA : a'.bytes = a.bytes)
    (bytesB : b'.bytes = b.bytes)
    (bound : ∀ t < count', t ≤ a'.last → t ≤ b'.last → t < count + distance) : Clear count' a' b' := by
  intro t less a₁ a₂ b₁ b₂ writes
  have := bound t less a₂ b₂
  rw [bytesA, bytesB]
  exact clear (t - distance) (by omega) (by omega) (by omega) (by omega) (by omega) (writesA ▸ writesB ▸ writes)

theorem loop_expected : LoopExpected := by
  intro waves start period rest enter body leave positive entered repeated
  refine ⟨fun all passes _ => all passes, fun few passes => ?_⟩
  rcases passes with _ | n
  · exact few 0 (by decide)
  have none := (check_iff ..).mp (few 0 (by decide))
  have once := (check_iff ..).mp (few 1 (by decide))
  have twice := (check_iff ..).mp (few 2 (by decide))
  refine (check_iff ..).mpr ?_
  simp only [unroll, List.range_zero, List.flatMap_nil, List.append_nil, List.pairwise_append] at none
  simp only [unroll, List.pairwise_append, List.pairwise_flatMap, List.mem_append, List.mem_flatMap, List.mem_map,
    List.mem_range] at once twice ⊢
  obtain ⟨⟨enter₂, ⟨same₂, next₂⟩, first₂⟩, -, -⟩ := twice
  obtain ⟨-, -, last₁⟩ := once
  obtain ⟨-, leave₀, -⟩ := none
  have wide : start + (n + 1) * period = start + n * period + period := by rw [Nat.succ_mul]; omega
  refine ⟨⟨?_, ⟨fun pass less => ?_, ?_⟩, ?_⟩, ?_, ?_⟩
  · refine enter₂.imp_of_mem fun {a b} inA inB clear => ?_
    refine clear.move (distance := 0) rfl rfl rfl rfl rfl rfl rfl rfl fun t _ ta _ => ?_
    have := entered a inA
    simp only [intervals]; omega
  · have zero := same₂ 0 (by decide)
    rw [List.pairwise_map] at zero ⊢
    refine zero.imp_of_mem fun {a b} inA inB clear => ?_
    refine clear.move (distance := pass * period) ?_ ?_ ?_ ?_ rfl rfl rfl rfl fun t _ ta _ => ?_
    · simp only [Repeated.pass, Use.shift]; omega
    · simp only [Repeated.pass, Use.shift]; omega
    · simp only [Repeated.pass, Use.shift]; omega
    · simp only [Repeated.pass, Use.shift]; omega
    · have := repeated a inA
      simp only [Repeated.pass, Use.shift, intervals] at *; omega
  · refine List.pairwise_iff_getElem.mpr fun k k' boundA boundB less => ?_
    simp only [List.getElem_range]
    rintro _ ⟨a, inA, rfl⟩ _ ⟨b, inB, rfl⟩
    have life := repeated a inA
    by_cases adjacent : k' = k + 1
    · subst adjacent
      have clear := List.pairwise_iff_getElem.mp next₂ 0 1 (by simp) (by simp) (by decide) _ ⟨a, inA, rfl⟩ _ ⟨b, inB, rfl⟩
      simp only [List.getElem_range] at clear
      have : (k + 1) * period = k * period + period := Nat.succ_mul ..
      refine clear.move (distance := k * period) ?_ ?_ ?_ ?_ rfl rfl rfl rfl fun t _ ta _ => ?_ <;>
        simp only [Repeated.pass, Use.shift, intervals] at * <;> omega
    · intro t _ a₁ a₂ b₁ b₂
      have : (k + 2) * period ≤ k' * period := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul] at this
      simp only [Repeated.pass, Use.shift] at a₂ b₁
      omega
  · rintro a inA _ ⟨k, less, b, inB, rfl⟩
    have life := entered a inA
    by_cases zero : k = 0
    · subst zero
      refine (first₂ a inA _ ⟨0, by decide, b, inB, rfl⟩).move (distance := 0) rfl rfl rfl rfl rfl rfl rfl rfl
        fun t _ ta _ => ?_
      simp only [intervals]; omega
    · intro t _ a₁ a₂ b₁ b₂
      have := Nat.mul_le_mul_right period (Nat.one_le_iff_ne_zero.mpr zero)
      simp only [Repeated.pass, Use.shift] at b₁
      omega
  · rw [List.pairwise_map] at leave₀ ⊢
    refine leave₀.imp fun {a b} clear => ?_
    refine clear.move (distance := (n + 1) * period) ?_ ?_ ?_ ?_ rfl rfl rfl rfl fun t _ _ _ => ?_ <;>
      simp only [Use.shift, intervals] at * <;> omega
  · rintro a inA _ ⟨b, inB, rfl⟩
    rcases inA with inA | ⟨k, less, a, inA, rfl⟩
    · intro t _ a₁ a₂ b₁ b₂
      have := entered a inA
      simp only [Use.shift] at b₁
      omega
    · have life := repeated a inA
      by_cases final : k = n
      · subst final
        refine (last₁ _ (.inr ⟨0, by decide, a, inA, rfl⟩) _ ⟨b, inB, rfl⟩).move (distance := k * period) ?_ ?_ ?_ ?_
          rfl rfl rfl rfl fun t _ _ _ => ?_ <;>
          simp only [Repeated.pass, Use.shift, intervals] at * <;> omega
      · intro t _ a₁ a₂ b₁ b₂
        have : (k + 2) * period ≤ (n + 1) * period := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul] at this
        simp only [Repeated.pass, Use.shift] at a₂ b₁
        omega

theorem loop_examples_expected : LoopExamplesExpected := by
  refine ⟨?_, by decide +kernel, fun passes many => ?_, fun passes many => ?_⟩
  · exact (loop_expected 2 0 2 1 [] (filling 0) [] (by decide) (by simp) (by decide)).mpr (by decide +kernel)
  · refine Bool.eq_false_iff.mpr fun passed => ?_
    have apart := (check_iff ..).mp passed
    simp only [unroll, List.pairwise_append, List.pairwise_flatMap] at apart
    have pair := List.pairwise_iff_getElem.mp apart.1.2.1.2 0 1 (by simp; omega) (by simp; omega) (by decide)
    simp only [List.getElem_range] at pair
    exact pair _ (List.mem_map_of_mem (List.mem_cons_of_mem _ List.mem_cons_self)) _ (List.mem_map_of_mem List.mem_cons_self)
      1 (by simp only [intervals]; omega) (by decide) (by decide) (by decide) (by decide) (.inr rfl) 0 (by decide)
  · refine Bool.eq_false_iff.mpr fun passed => ?_
    have apart := (check_iff ..).mp passed
    simp only [unroll, List.pairwise_append, List.pairwise_flatMap] at apart
    have pair := List.pairwise_iff_getElem.mp (apart.1.2.1.1 0 (List.mem_range.mpr many)) 0 1 (by decide) (by decide)
      (by decide)
    exact pair 1 (by simp only [intervals]; omega) (by decide) (by decide) (by decide) (by decide) (.inl rfl) 0 (by decide)

end AMDGPU.Timeline
