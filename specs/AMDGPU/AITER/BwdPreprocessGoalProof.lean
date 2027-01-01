import AMDGPU.AITER.BwdPreprocessGoal
import AMDGPU.AITER.BwdPreprocessVerified
import AMDGPU.Reconstruct.Choices
import AMDGPU.Reconstruct.StraightLineMemory

/-! `Correct` and `Satisfiable` imply the statement of every declaration, for any code object. -/

namespace AMDGPU.AITER.BwdPreprocess.Goal

open AMDGPU.Lowering (Firmware)

variable {target : Target} {words descriptor : List Nat} {kernargs : List (Nat × Nat)}
  {num_warps shared : Nat}

theorem launched {abi : Lowering.Abi} {firmware : Firmware} {kernarg : BitVec 64} {grid : Grid}
    {start : Machine grid.Group num_warps} (starts : Starts abi firmware kernarg start) :
    start.Launched where
  status g i := by rw [(starts.wave g i).fresh.2.1]; exact nofun
  idle g i := by
    simp only [Wave.outstanding, (starts.wave g i).fresh.2.2.1, (starts.wave g i).fresh.2.2.2,
      List.append_nil]
  stale := starts.coherent

/-- A property that follows from the machine statement holds of every launch. -/
theorem every_launch {property}
    (correct : Correct target words descriptor kernargs num_warps shared)
    (satisfiable : Satisfiable descriptor kernargs num_warps shared)
    (implied : ∀ (program : Program) (grid : Grid) (a : Args) (kernarg : BitVec 64)
      (start : Machine grid.Group num_warps) (bound : Nat), start.Launched →
      Pre kernargs a grid kernarg start.global →
      start.CorrectWith program (access shared a grid kernarg) (fun _ => False)
        (IsResult target a grid start.global) bound → property program grid a kernarg start) :
    EveryLaunch target words descriptor kernargs num_warps shared property := by
  obtain ⟨entries, abi, decoded, launch, sizes, runs⟩ := correct
  refine ⟨satisfiable, entries, abi, decoded, launch, sizes, fun firmware grid a kernarg start starts pre => ?_⟩
  obtain ⟨bound, meets⟩ := (runs firmware).2.2 grid a kernarg start starts pre
  exact implied _ grid a kernarg start bound (launched starts) pre meets.correct

variable (correct : Correct target words descriptor kernargs num_warps shared)
  (satisfiable : Satisfiable descriptor kernargs num_warps shared)
include correct satisfiable

theorem data_race_free : DataRaceFree target words descriptor kernargs num_warps shared :=
  every_launch correct satisfiable fun _ _ _ _ _ _ launch _ meets m reachable =>
    ⟨((Plan.outcome_frame_expected _ _ _ _ _ _ _ _ _ launch meets).1 m reachable).2.2.2 (fun _ => id) fun _ _ _ => id, meets.no_fault m reachable, meets.progress m reachable⟩

theorem terminates : Terminates target words descriptor kernargs num_warps shared :=
  every_launch correct satisfiable fun _ _ _ _ _ bound _ _ meets => by
    have ends := fun m reachable => Machine.finishes_of_bound (m := m) meets.progress meets.terminates reachable
    refine ⟨⟨bound, meets.terminates⟩, ⟨?_, fun m reachable stopped => ?_⟩, ends⟩
    · rintro ⟨run, first, steps, -⟩
      have := meets.terminates run (bound + 1) first fun k _ => steps k
      omega
    · refine .inr (by_contra fun unfinished => ?_)
      obtain ⟨m', step⟩ := meets.progress m reachable unfinished
      exact stopped m' step

theorem writes_land : WritesLand target words descriptor kernargs num_warps shared := by
  refine every_launch correct satisfiable ?_
  intro program grid a kernarg start bound launch pre meets m reachable g i op member entry written
    part small
  obtain ⟨aligned, inside⟩ := (((Plan.outcome_frame_expected _ _ _ _ _ _ _ _ _ launch meets).1 m reachable).1 g i op
    member).2.1 entry written
  have sizes := op.size_cases
  obtain ⟨t, active, low, high⟩ := inside (4 * part) small
  have delta := pre.pointers_aligned.2.2
  have index := (pre.delta_index t active).1
  refine ⟨t, active, ?_⟩
  simp only [Args.deltaAddress] at low high
  rcases sizes with size | size | size | size <;> rw [size] at aligned small ⊢ <;> omega

theorem frame_and_footprint : FrameAndFootprint target words descriptor kernargs num_warps shared := by
  refine every_launch correct satisfiable ?_
  intro program grid a kernarg start bound launch pre meets m reachable
  obtain ⟨inside, -, -⟩ := (Plan.outcome_frame_expected _ _ _ _ _ _ _ _ _ launch meets).1 m reachable
  refine ⟨inside, fun memory left => ?_⟩
  have kept (byte : Nat) (outside : ¬Written a grid byte) : memory byte = start.global byte :=
    Machine.kept_of_no_fault launch meets.no_fault reachable left outside
  refine ⟨kept, fun accumulator count apart k small => ?_⟩
  have byte (j : Nat) (lt : j < 4) := kept (accumulator + 4 * k + j) (apart _ (by omega) (by omega))
  simp only [Memory.read, byte 3 (by omega), byte 2 (by omega), byte 1 (by omega),
    show memory (accumulator + 4 * k) = _ from byte 0 (by omega), Nat.add_zero]

omit correct satisfiable in
theorem tree_exact (R : Type) [CommSemiring R] (x y : Nat → R) :
    deltaTree.exact x y = ∑ d : Fin 128, x d * y d := by
  have listed (tree : DotTree) : tree.exact x y = (tree.indices.map fun d => x d * y d).sum := by
    induction tree <;> simp only [DotTree.exact, DotTree.indices, List.map_cons, List.map_nil,
      List.map_append, List.sum_cons, List.sum_nil, List.sum_append, add_zero, *]
  rw [listed, (Source.deltaTree_indices.map _).sum_eq, ← Finset.sum_range (fun d => x d * y d)]
  rfl

theorem values : EveryLaunch target words descriptor kernargs num_warps shared
    fun program grid a _ start => ∀ m, Machine.Reachable program start m → m.Finished →
      ∀ memory, m.Leaves memory → ∀ t : Row grid, a.Active t →
        F32.SameNumber (memory.read (a.deltaAddress t)) (deltaValue target a start.global t) :=
  every_launch correct satisfiable fun _ _ _ _ _ _ _ _ meets m reachable done memory left t active =>
    (meets.leaves m reachable done memory left).1 t active

theorem final_values (verified : Source.Verified target words descriptor kernargs num_warps shared) :
    FinalValues target words descriptor kernargs num_warps shared :=
  ⟨tree_exact, values correct satisfiable, verified⟩

omit correct satisfiable in
/-- The bound relative to the products' magnitudes implies the PTX bound for inputs in range. -/
theorem within_ptx {p q : Fin 128 → ℚ} {result : ℚ} (small : ∀ d, |p d| ≤ 6 ∧ |q d| ≤ 6)
    (close : |result - ∑ d, p d * q d| ≤ 9 / 2 ^ 24 * ∑ d, |p d * q d| + 1 / 2 ^ 142) :
    |result - ∑ d, p d * q d| ≤ ptxRelative * |∑ d, p d * q d| + ptxAbsolute := by
  have bounded : ∑ d, |p d * q d| ≤ 4608 := by
    calc ∑ d, |p d * q d| ≤ ∑ _ : Fin 128, (36 : ℚ) := Finset.sum_le_sum fun d _ => by
          rw [abs_mul]
          calc |p d| * |q d| ≤ 6 * 6 := mul_le_mul (small d).1 (small d).2 (abs_nonneg _) (by norm_num)
            _ = 36 := by norm_num
      _ = 4608 := by simp; norm_num
  have relative : 0 ≤ ptxRelative * |∑ d, p d * q d| :=
    mul_nonneg (by norm_num [ptxRelative]) (abs_nonneg _)
  have constant : 9 / 2 ^ 24 * 4608 + 1 / 2 ^ 142 ≤ ptxAbsolute := by norm_num [ptxAbsolute]
  linarith [mul_le_mul_of_nonneg_left bounded (show (0 : ℚ) ≤ 9 / 2 ^ 24 by norm_num)]

omit correct satisfiable in
/-- The value that the machine statement gives an entry meets the error bounds. -/
theorem delta_fits (target : Target) {grid : Grid} (a : Args) (memory : Memory) (t : Row grid) {p q : Fin 128 → ℚ}
    (left : ∀ d : Fin 128, F32.number? (bf16 memory (a.outAddress t + 2 * d)) = some (p d))
    (right : ∀ d : Fin 128, F32.number? (bf16 memory (a.dOutAddress t + 2 * d)) = some (q d))
    (small : ∀ d, |p d| ≤ Spec.Numerics.sigmaRange ∧ |q d| ≤ Spec.Numerics.sigmaRange) :
    ∃ result, F32.number? (deltaValue target a memory t) = some result ∧
      |result - ∑ d, p d * q d| ≤ 9 / 2 ^ 24 * ∑ d, |p d * q d| + 1 / 2 ^ 142 ∧
      |result - ∑ d, p d * q d| ≤ ptxRelative * |∑ d, p d * q d| + ptxAbsolute := by
  simp only [Spec.Numerics.sigmaRange] at small
  obtain ⟨value, number, close⟩ := Source.delta_error target
    (x := fun d => bf16 memory (a.outAddress t + 2 * d))
    (y := fun d => bf16 memory (a.dOutAddress t + 2 * d)) left right small
  exact ⟨value, number, close, within_ptx small close⟩

omit correct satisfiable in
theorem fits_of_eq {word expected : Word} {bounds : ℚ → Prop} (same : F32.SameNumber word expected)
    (fits : ∃ result, F32.number? expected = some result ∧ bounds result) :
    ∃ result, F32.number? word = some result ∧ bounds result := by
  simpa only [F32.number?, same.1] using fits

theorem write_errors_fit : WriteErrorsFit target words descriptor kernargs num_warps shared := by
  have stored := values correct satisfiable
  refine ⟨stored.1, ?_⟩
  obtain ⟨_, entries, abi, decoded, launch, sizes, runs⟩ := stored
  refine ⟨entries, abi, decoded, launch, sizes, ?_⟩
  intro firmware grid a kernarg start starts pre m reachable done memory leaves t active p q left right small
  exact fits_of_eq (runs firmware grid a kernarg start starts pre m reachable done memory leaves t active)
    (delta_fits target a start.global t left right small)

end AMDGPU.AITER.BwdPreprocess.Goal
