import AMDGPU.Reconstruct.Numerics.FoldSpec
import AMDGPU.Reconstruct.Numerics.DotProduct

namespace AMDGPU.Reconstruct.Numerics

section
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

/-- The exact sum after `n` steps is at most the start's magnitude and the steps' terms'. -/
theorem abs_sumFold_le (n : ℕ) (exact termSum : ℕ → 𝕜) (initSize : 𝕜) (hinit : |exact 0| ≤ initSize)
    (hterm : ∀ k < n, |exact (k + 1) - exact k| ≤ termSum k) :
    |exact n| ≤ initSize + ∑ k ∈ Finset.range n, termSum k := by
  induction n with
  | zero => simpa using hinit
  | succ n ih =>
    have ih := ih fun k hk => hterm k (by omega)
    have hstep := hterm n (by omega)
    have : |exact (n + 1)| ≤ |exact n| + |exact (n + 1) - exact n| := by
      have := abs_add_le (exact n) (exact (n + 1) - exact n)
      rwa [add_sub_cancel] at this
    rw [Finset.sum_range_succ]
    linarith

/-- A sum carried through `n` steps, each step's error at most `stepRel` of its magnitude plus
`stepAbs`: its error grows from the start's `initErr` by `1 + stepRel` a step, and adds the steps'
errors relative to the terms' magnitudes. -/
theorem sumFold_error (n : ℕ) (exact hardware termSum : ℕ → 𝕜) (initErr initSize stepRel stepAbs : 𝕜)
    (hrel : 0 ≤ stepRel) (habs : 0 ≤ stepAbs)
    (hinitErr : |hardware 0 - exact 0| ≤ initErr) (hinitSize : |exact 0| ≤ initSize)
    (hterm : ∀ k < n, |exact (k + 1) - exact k| ≤ termSum k)
    (hstep : ∀ k < n, |hardware (k + 1) - (hardware k + (exact (k + 1) - exact k))| ≤
      stepRel * (|hardware k| + termSum k) + stepAbs) :
    |hardware n - exact n| ≤ (1 + stepRel) ^ n * initErr
      + ((1 + stepRel) ^ n - 1) * (initSize + ∑ k ∈ Finset.range n, termSum k)
      + n * (1 + stepRel) ^ n * stepAbs := by
  induction n with
  | zero => simpa using hinitErr
  | succ n ih =>
    have ih := ih (fun k hk => hterm k (by omega)) (fun k hk => hstep k (by omega))
    set grow := 1 + stepRel with hgrow
    set size := initSize + ∑ k ∈ Finset.range n, termSum k with hsize
    have hterms : 0 ≤ termSum n := le_trans (abs_nonneg _) (hterm n (by omega))
    -- the hardware's sum at `n` within the exact one's magnitude plus its error
    have hexact := abs_sumFold_le n exact termSum initSize hinitSize fun k hk => hterm k (by omega)
    have hhardware : |hardware n| ≤ size + |hardware n - exact n| := by
      have := abs_add_le (hardware n - exact n) (exact n)
      rw [sub_add_cancel] at this
      linarith
    -- this step's error and the error carried in
    have htri : |hardware (n + 1) - exact (n + 1)| ≤
        |hardware (n + 1) - (hardware n + (exact (n + 1) - exact n))| + |hardware n - exact n| := by
      have := abs_add_le (hardware (n + 1) - (hardware n + (exact (n + 1) - exact n))) (hardware n - exact n)
      rw [show hardware (n + 1) - (hardware n + (exact (n + 1) - exact n)) + (hardware n - exact n) =
        hardware (n + 1) - exact (n + 1) by ring] at this
      exact this
    have hcur := hstep n (by omega)
    have hgrow1 : 1 ≤ grow := by linarith
    have hpow : 1 ≤ grow ^ n := one_le_pow₀ hgrow1
    have hpow1 : grow ≤ grow ^ (n + 1) := by
      rw [pow_succ]; nlinarith
    have hpowSucc : grow ^ (n + 1) = grow ^ n * grow := pow_succ grow n
    rw [Finset.sum_range_succ, ← add_assoc, ← hsize]
    push_cast
    -- `(1 + ρ) E + ρ (size + G) + α ≤ B(n + 1)`, the `size` terms equal
    have herr : |hardware (n + 1) - exact (n + 1)| ≤
        grow * |hardware n - exact n| + stepRel * (size + termSum n) + stepAbs := by
      nlinarith [abs_nonneg (hardware n - exact n)]
    have hE := abs_nonneg (hardware n - exact n)
    have hrelGrow : stepRel * termSum n ≤ (grow ^ (n + 1) - 1) * termSum n := by
      apply mul_le_mul_of_nonneg_right _ hterms; linarith
    have habsGrow : stepAbs ≤ grow ^ (n + 1) * stepAbs := by
      nlinarith [hpow1]
    have hsizeTerm : grow * ((grow ^ n - 1) * size) + stepRel * size = (grow ^ (n + 1) - 1) * size := by
      rw [hpowSucc, hgrow]; ring
    calc |hardware (n + 1) - exact (n + 1)|
        ≤ grow * |hardware n - exact n| + stepRel * (size + termSum n) + stepAbs := herr
      _ ≤ grow * (grow ^ n * initErr + (grow ^ n - 1) * size + n * grow ^ n * stepAbs)
            + stepRel * (size + termSum n) + stepAbs := by
          have := mul_le_mul_of_nonneg_left ih (by linarith : (0 : 𝕜) ≤ grow)
          linarith
      _ ≤ grow ^ (n + 1) * initErr + (grow ^ (n + 1) - 1) * (size + termSum n)
            + (n + 1) * grow ^ (n + 1) * stepAbs := by
          rw [hpowSucc] at hrelGrow habsGrow ⊢
          nlinarith [hsizeTerm]

end

theorem fold_size_expected : FoldSizeExpected := by
  intro 𝕜 _ _ _ n exact termSum initSize init terms
  exact abs_sumFold_le n exact termSum initSize init terms

theorem fold_error_expected : FoldErrorExpected := by
  intro 𝕜 _ _ _ n exact hardware termSum initErr initSize stepRel stepAbs rel abs err size terms step
  exact sumFold_error n exact hardware termSum initErr initSize stepRel stepAbs rel abs err size
    terms step

theorem fma_loop_expected : FmaLoopExpected := by
  intro target n a b init x y start hinit operands range
  have uPos := unit32_pos
  have etaPos := eta32_pos
  induction n with
  | zero => exact ⟨start, hinit, by simp⟩
  | succ n ih =>
    set g := (1 + unit32) ^ n with hg
    set size := |start| + ∑ k ∈ Finset.range n, |x k * y k| with hsize
    have gOne : 1 ≤ g := one_le_pow₀ (by linarith)
    have sizeNonneg : 0 ≤ size :=
      add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    have termNonneg := abs_nonneg (x n * y n)
    have power : (1 + unit32) ^ (n + 1) = g * (1 + unit32) := pow_succ _ _
    have sizeSum : |start| + ∑ k ∈ Finset.range (n + 1), |x k * y k| = size + |x n * y n| := by
      rw [Finset.sum_range_succ, ← add_assoc]
    rw [sizeSum, power] at range ⊢
    push_cast at range ⊢
    have grow : g ≤ g * (1 + unit32) := by nlinarith
    have etaTerm : 0 ≤ (n : ℚ) * g * eta32 := by positivity
    have etaGrow : (n : ℚ) * g * eta32 + g * eta32 ≤ (n + 1) * (g * (1 + unit32)) * eta32 := by
      have : (n : ℚ) * g * eta32 + g * eta32 = (n + 1) * g * eta32 := by ring
      rw [this]
      gcongr
    have growSize : g * size + |x n * y n| ≤ g * (1 + unit32) * (size + |x n * y n|) := by
      nlinarith [mul_le_mul_of_nonneg_right grow sizeNonneg,
        mul_le_mul_of_nonneg_right (gOne.trans grow) termNonneg]
    have gEta : 0 ≤ g * eta32 := by positivity
    obtain ⟨r, value, error⟩ := ih (fun k hk => operands k (by omega))
      (noOverflow_mono range (by rw [abs_of_nonneg (by positivity)]; linarith))
    have exactSize : |start + ∑ k ∈ Finset.range n, x k * y k| ≤ size :=
      (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
    have rSize : |r| ≤ g * size + n * g * eta32 := by
      have := abs_sub_abs_le_abs_sub r (start + ∑ k ∈ Finset.range n, x k * y k)
      linarith
    have total : |x n * y n + r| ≤ |x n * y n| + (g * size + n * g * eta32) :=
      (abs_add_le _ _).trans (add_le_add le_rfl rSize)
    obtain ⟨ha, hb⟩ := operands n (by omega)
    obtain ⟨r', value', error'⟩ := (operation_error_expected target _ _ _ _ _ _ ha hb value).2.2
      (noOverflow_mono range (total.trans (by linarith)))
    refine ⟨r', value', ?_⟩
    rw [Finset.sum_range_succ]
    have split := abs_sub_le r' (x n * y n + r) (start + (∑ k ∈ Finset.range n, x k * y k + x n * y n))
    have same : x n * y n + r - (start + (∑ k ∈ Finset.range n, x k * y k + x n * y n)) =
        r - (start + ∑ k ∈ Finset.range n, x k * y k) := by ring
    rw [same] at split
    have scaled := mul_le_mul_of_nonneg_left total uPos.le
    have uTerm : unit32 * |x n * y n| ≤ (g * (1 + unit32) - 1) * |x n * y n| :=
      mul_le_mul_of_nonneg_right (by nlinarith) termNonneg
    have etaStep : eta32 ≤ g * (1 + unit32) * eta32 := by nlinarith
    linarith

end AMDGPU.Reconstruct.Numerics
