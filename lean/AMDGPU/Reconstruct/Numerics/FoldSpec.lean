import AMDGPU.Reconstruct.Numerics.StandardModelSpec
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
Expected error of a sum that a loop accumulates. The error is relative to the magnitudes of the
terms, because a sum that cancels keeps the errors of its large partial sums.
-/

namespace AMDGPU.Reconstruct.Numerics

/-- The exact sum is at most the start's magnitude plus the terms'. -/
def FoldSizeExpected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    (n : ℕ) (exact termSum : ℕ → 𝕜) (initSize : 𝕜), |exact 0| ≤ initSize →
    (∀ k < n, |exact (k + 1) - exact k| ≤ termSum k) →
    |exact n| ≤ initSize + ∑ k ∈ Finset.range n, termSum k

/-- Each step errs by at most `stepRel` of its operands' magnitudes plus `stepAbs`. -/
def FoldErrorExpected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    (n : ℕ) (exact hardware termSum : ℕ → 𝕜) (initErr initSize stepRel stepAbs : 𝕜),
    0 ≤ stepRel → 0 ≤ stepAbs → |hardware 0 - exact 0| ≤ initErr → |exact 0| ≤ initSize →
    (∀ k < n, |exact (k + 1) - exact k| ≤ termSum k) →
    (∀ k < n, |hardware (k + 1) - (hardware k + (exact (k + 1) - exact k))| ≤
      stepRel * (|hardware k| + termSum k) + stepAbs) →
    |hardware n - exact n| ≤ (1 + stepRel) ^ n * initErr
      + ((1 + stepRel) ^ n - 1) * (initSize + ∑ k ∈ Finset.range n, termSum k)
      + n * (1 + stepRel) ^ n * stepAbs

/-- The register of a loop `acc = fma(a k, b k, acc)`. -/
def fmaLoop (target : Target) (a b : ℕ → Word) (init : Word) : ℕ → Word
  | 0 => init
  | k + 1 => F32.fma target (a k) (b k) (fmaLoop target a b init k)

/-- After `n` iterations without overflow the register holds the start plus the dot product,
within the fold's bound for one binary32 rounding a step. -/
def FmaLoopExpected : Prop :=
  ∀ (target : Target) (n : ℕ) (a b : ℕ → Word) (init : Word) (x y : ℕ → ℚ) (start : ℚ),
    F32.number? init = some start →
    (∀ k < n, F32.number? (a k) = some (x k) ∧ F32.number? (b k) = some (y k)) →
    F32.NoOverflow ((1 + unit32) ^ n * (|start| + ∑ k ∈ Finset.range n, |x k * y k|) +
      n * (1 + unit32) ^ n * eta32) →
    ∃ r, F32.number? (fmaLoop target a b init n) = some r ∧
      |r - (start + ∑ k ∈ Finset.range n, x k * y k)| ≤
        ((1 + unit32) ^ n - 1) * (|start| + ∑ k ∈ Finset.range n, |x k * y k|) +
          n * (1 + unit32) ^ n * eta32

end AMDGPU.Reconstruct.Numerics
