import AMDGPU.Symbolic.Contracts.MathAccuracySpec
import AMDGPU.Symbolic.Contracts.ValueEval
import AMDGPU.Symbolic.MetaTheory.MathAccuracy

namespace AMDGPU.Symbolic.Contracts

open Reconstruct.Numerics

theorem ofBits_number {a : Word} {x : ℚ} (number : F32.number? a = some x) : Exact.ofBits a = .finite x := by
  obtain ⟨_, _, decoded, rfl⟩ := decode_of_number number
  rw [Exact.ofBits, decoded]
  rfl

theorem exponential_near_expected : ExponentialNearExpected := by
  intro target accurate a x number below small
  refine ⟨?_, exp_error accurate number below small⟩
  simp [Exact.math, ofBits_number number, Exact.power]

theorem logarithm_near_expected : LogarithmNearExpected := by
  intro target accurate a b x m number positive
  have above : (0 : ℝ) < x := by exact_mod_cast positive
  refine ⟨⟨?_, log2_error accurate number positive⟩, ⟨?_, log_error accurate number positive⟩,
    fun addend small => ⟨?_, logAdd_error accurate number positive addend small⟩⟩
  · simp [Exact.math, ofBits_number number, log_eq above]
  · simp [Exact.math, ofBits_number number, log_eq above, natural]
  · simp [Exact.math, ofBits_number number, ofBits_number addend, log_eq above, natural, Exact.add]

theorem quotient_near_expected : QuotientNearExpected := by
  intro target accurate a b x y hx hy xLow yLow yHigh low high
  have nonzero : (y : ℝ) ≠ 0 := by
    have : 0 < |y| := lt_of_lt_of_le (by positivity) yLow
    exact_mod_cast abs_pos.mp this
  refine ⟨?_, ?_⟩
  · simp [Exact.math, ofBits_number hx, ofBits_number hy, Exact.div, nonzero]
  · obtain ⟨r, value, close⟩ := division_error_expected target accurate a b x y hx hy xLow yLow yHigh low high
    refine ⟨r, value, ?_⟩
    have := real_close (gap := 0) (by rwa [add_zero])
    rw [divisionUnit, Rat.cast_zero, add_zero] at this
    push_cast at this
    exact this

end AMDGPU.Symbolic.Contracts
