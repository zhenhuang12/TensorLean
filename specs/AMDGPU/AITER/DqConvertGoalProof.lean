import AMDGPU.AITER.DqConvertGoal
import AMDGPU.AITER.DqConvertUnwaitedProof
import AMDGPU.Reconstruct.Frame
import AMDGPU.Reconstruct.Numerics.Gemm

/-! `Correct` and `Satisfiable` imply the statement of every declaration, for any code object. -/

namespace AMDGPU.AITER.DqConvert.Goal

open AMDGPU.Lowering (Firmware)
open Spec.Numerics (FloatFormat)
open BwdPreprocess (Grid dispatch Starts)
open Lowering.Contract (starts_launchState)

variable {target : Target} {words descriptor : List Nat} {convert : Word → BitVec 16}

theorem storeExact_aligned {x : Input} (domain : InDomain x) (fixed : x.varlen = false) (b h i : Nat) :
    x.storeExact b h i % 16 = 0 := by
  have even (count : Nat) {stride : Nat} (h : stride % 8 = 0) : count * (2 * stride) % 16 = 0 := by
    obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero h
    rw [show count * (2 * (8 * k)) = 16 * (count * k) by ring]
    exact Nat.mul_mod_right 16 _
  have b1 := even b domain.strides.2.2
  have h1 := even h domain.strides.2.1
  have i1 := even i domain.strides.1
  unfold Input.storeExact
  rw [fixed]
  change (b * (2 * x.batchStride) + h * (2 * x.headStride) + i * (2 * x.rowStride)) % 16 = 0
  omega

theorem launched {abi : Lowering.Abi} {firmware : Firmware} {kernarg : BitVec 64} {grid : Grid}
    {start : Machine grid.Group 4} (starts : Starts abi firmware kernarg start) : start.Launched where
  status g i := by rw [(starts.wave g i).fresh.2.1]; exact nofun
  idle g i := by
    simp only [Wave.outstanding, (starts.wave g i).fresh.2.2.1, (starts.wave g i).fresh.2.2.2,
      List.append_nil]
  stale := starts.coherent

/-- A property that follows from the machine statement holds of every launch. -/
theorem every_launch {property} (correct : Correct target convert words descriptor)
    (satisfiable : Satisfiable target descriptor)
    (implied : ∀ (program : Program) (x : Input) (a : Args) (kernarg : BitVec 64)
      (start : Machine x.grid.Group 4) (final : Memory) (bound : Nat), start.Launched →
      Pre target x a kernarg start.global →
      start.Correct program (access x a kernarg) final bound →
      IsResult convert x a start.global final → property program x a kernarg start) :
    EveryLaunch target words descriptor property := by
  obtain ⟨entries, abi, decoded, launch, runs⟩ := correct
  refine ⟨satisfiable, entries, abi, decoded, launch, fun firmware x a kernarg start starts legal pre => ?_⟩
  obtain ⟨final, bound, meets, result⟩ := (runs firmware).2.2 x a kernarg start starts legal pre
  exact implied _ x a kernarg start final bound (launched starts) pre meets result

section

variable (correct : Correct target convert words descriptor) (satisfiable : Satisfiable target descriptor)
include correct satisfiable

theorem data_race_free : DataRaceFree target words descriptor :=
  every_launch correct satisfiable fun _ _ _ _ _ _ _ _ _ meets _ m reachable =>
    ⟨meets.no_race m reachable, meets.no_fault m reachable, meets.progress m reachable⟩

theorem terminates : Terminates target words descriptor :=
  every_launch correct satisfiable fun _ _ _ _ _ _ bound _ _ meets _ =>
    ⟨⟨bound, meets.terminates⟩, (Machine.termination_expected _ _ _ _ _ _ _ meets).1,
      fun _ reachable => meets.finishes reachable⟩

theorem frame_and_footprint : FrameAndFootprint target words descriptor :=
  every_launch correct satisfiable fun _ _ _ _ _ _ _ launch _ meets _ _ reachable =>
    ⟨Machine.footprint_expected _ _ _ _ _ _ _ _ launch meets reachable, fun _ left _ outside =>
      Machine.kept_of_no_fault launch meets.no_fault reachable left outside⟩

theorem final_values : FinalValues target words descriptor convert :=
  every_launch correct satisfiable fun _ _ _ _ _ _ _ _ _ meets result m reachable done memory left => by
    rw [meets.leaves m reachable done memory left]
    exact result.value

end

theorem size_cases (op : Pending) : op.size = 1 ∨ op.size = 2 ∨ op.size = 4 ∨ op.size = 8 := by
  cases op with
  | nload _ load =>
    change load.size = 1 ∨ load.size = 2 ∨ load.size = 4 ∨ load.size = 8
    unfold NarrowLoad.size
    cases load.short <;> decide
  | nstore _ short =>
    change (if short then 2 else 1) = 1 ∨ (if short then 2 else 1) = 2 ∨ (if short then 2 else 1) = 4 ∨
      (if short then 2 else 1) = 8
    cases short <;> decide
  | lanewise op =>
    change op.size = 1 ∨ op.size = 2 ∨ op.size = 4 ∨ op.size = 8
    unfold Atomic.size
    split
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr rfl))
  | _ => exact .inr (.inr (.inl rfl))

theorem writes_land (correct : Correct target convert words descriptor)
    (satisfiable : Satisfiable target descriptor) : WritesLand target words descriptor := by
  refine every_launch correct satisfiable ?_
  intro program x a kernarg start final bound launch pre meets _ m reachable g i op member entry stored
  have written : entry ∈ op.written .global := by
    cases op <;> first | exact stored | cases stored
  obtain ⟨aligned, inside⟩ := (Machine.footprint_expected _ _ _ _ _ _ _ _ launch meets reachable g i op
    member).2.1 entry written
  have size := size_cases op
  obtain ⟨b, h, r, row, low, high⟩ := inside 0 (by omega)
  have start16 := storeExact_aligned pre.domain pre.fixed b h r
  have pointer := pre.describes.pointers
  have width := pre.domain.headDim
  refine ⟨b, h, r, row, low, ?_⟩
  rcases size with size | size | size | size <;> rw [size] at aligned ⊢ <;> omega

/-- Flushing keeps a number or replaces one below the normal range by zero. -/
theorem flush_number {bits : Word} {held : ℚ} (number : F32.number? bits = some held) :
    F32.number? (F32.flush bits) = some held ∨
      F32.number? (F32.flush bits) = some 0 ∧ |held| ≤ 2 ^ (-126 : ℤ) := by
  unfold F32.flush
  split
  swap
  · exact .inl number
  rename_i denormal
  obtain ⟨negative, magnitude, value, rfl⟩ := F32.number?_eq_some number
  obtain ⟨_, _, same, positive, small⟩ := (F32.classes_expected bits).2.2.2.1 denormal
  cases value.symm.trans same
  refine .inr ⟨?_, by rw [F32.abs_signed positive.le]; exact small.le⟩
  have signs : bits &&& 0x80000000 = 0 ∨ bits &&& 0x80000000 = 0x80000000 := by
    cases top : bits.getLsbD 31
    · refine .inl (BitVec.eq_of_getLsbD_eq fun i lt => ?_)
      rw [BitVec.getLsbD_and]
      interval_cases i <;> simp [← BitVec.getLsbD_eq_getElem, top]
    · refine .inr (BitVec.eq_of_getLsbD_eq fun i lt => ?_)
      rw [BitVec.getLsbD_and]
      interval_cases i <;> simp [← BitVec.getLsbD_eq_getElem, top]
  rcases signs with zero | zero <;> rw [zero]
  · have decoded : F32.isZero 0 = true := by decide
    obtain ⟨sign, read⟩ := (F32.classes_expected _).2.2.1.1 decoded
    rw [F32.number?, read]; cases sign <;> simp [F32.signed]
  · have decoded : F32.isZero 0x80000000 = true := by decide
    obtain ⟨sign, read⟩ := (F32.classes_expected _).2.2.1.1 decoded
    rw [F32.number?, read]; cases sign <;> simp [F32.signed]

/-- BF16 conversion to nearest even of flushed operands keeps the error of `ConvertsTo`. -/
theorem write_errors_fit (correct : Correct target (bf16Flushed target) words descriptor)
    (satisfiable : Satisfiable target descriptor) : WriteErrorsFit target words descriptor := by
  refine every_launch correct satisfiable ?_
  intro program x a kernarg start final bound _ _ meets result m reachable done memory left range b i h d held number
  rw [meets.leaves m reachable done memory left, result.value b h i d ⟨b.2, h.2, i.2⟩ d.2]
  have least : (2 : ℚ) ^ (-134 : ℤ) = 1 / 2 ^ 134 := by rw [zpow_neg, one_div]; norm_cast
  have normal : (2 : ℚ) ^ (-126 : ℤ) = 1 / 2 ^ 126 := by rw [zpow_neg, one_div]; norm_cast
  have unit : (2 : ℚ) ^ (-8 : ℤ) = 1 / 2 ^ 8 := by rw [zpow_neg, one_div]; norm_cast
  have finer : (1 : ℚ) / 2 ^ 134 ≤ 1 / 2 ^ 126 := by norm_num
  suffices ∃ rounded : ℚ, F32.number? (F32.ofBf16 (bf16Flushed target (start.global.read
      (a.accumulator.toNat + x.loadExact b h i + 4 * d)))) = some rounded ∧
      |rounded - held| ≤ |held| / 2 ^ 8 + 1 / 2 ^ 126 by
    obtain ⟨rounded, stored, close⟩ := this
    refine ⟨rounded, stored, ?_⟩
    have real : ((|rounded - held| : ℚ) : ℝ) ≤ ((|held| / 2 ^ 8 + 1 / 2 ^ 126 : ℚ) : ℝ) := Rat.cast_le.mpr close
    unfold roundingError
    push_cast at real
    exact real
  have limit := range b h i d ⟨b.2, h.2, i.2⟩ d.2 held number
  unfold bf16Flushed
  rcases flush_number number with kept | ⟨zero, small⟩
  · obtain ⟨rounded, close⟩ := Reconstruct.Numerics.to_bf16_error target kept limit
    refine ⟨_, rounded, ?_⟩
    unfold Reconstruct.Numerics.bf16Unit Reconstruct.Numerics.bf16Eta at close
    rw [unit, least] at close
    linarith
  · obtain ⟨rounded, close⟩ := Reconstruct.Numerics.to_bf16_error target zero
      ((abs_zero.le.trans (abs_nonneg held)).trans_lt limit)
    have none : FloatFormat.bf16.round (0 : ℚ) = 0 := Rounding.roundTo_zero _ _
    refine ⟨_, rounded, ?_⟩
    rw [none, zero_sub, abs_neg]
    rw [normal] at small
    have share : 0 ≤ |held| / 2 ^ 8 := by positivity
    linarith

/-! ### A launch -/

theorem small_launch (target : Target) (memory : Memory)
    (passed : Unwaited.args.Passed Unwaited.kernarg memory) :
    Pre target Unwaited.input Unwaited.args Unwaited.kernarg memory := by
  have store (b h i : Nat) : Unwaited.input.storeExact b h i = b * 32768 + h * 256 + i * 512 := rfl
  have load (b h i : Nat) : Unwaited.input.loadExact b h i = b * 65536 + h * 32768 + i * 512 := rfl
  have row {b h i : Nat} (r : Unwaited.input.Row b h i) : b < 1 ∧ h < 2 ∧ i < 64 := r
  have dq : Unwaited.args.dq.toNat = 0x50000000000 := rfl
  have accumulator : Unwaited.args.accumulator.toNat = 0x40000000000 := rfl
  have width : Unwaited.input.headDim = 128 := rfl
  have arguments : Unwaited.kernarg.toNat = 0x1000 := rfl
  exact {
    domain := Unwaited.in_domain
    fixed := rfl
    served := Unwaited.served target
    describes := Unwaited.describes
    passed
    kernarg_aligned := rfl
    kernarg_end := by rw [arguments]; decide
    accumulator_end := fun b h i r => by
      have := row r
      rw [load, accumulator, width]; omega
    dq_end := fun b h i r => by
      have := row r
      rw [store, dq, width]; omega
    apart := fun b h i b' h' i' r r' different => by
      have := row r
      have := row r'
      rw [store, store, width]
      by_contra near
      exact different (by rw [show b = b' by omega, show h = h' by omega, show i = i' by omega])
    separate := by
      rintro byte ⟨b, h, i, r, low, high⟩ readable
      have := row r
      rw [store, dq] at low high
      rcases readable with ⟨from_, upto⟩ | ⟨b', h', i', r', from_, upto⟩
      · rw [arguments] at upto; omega
      · have := row r'
        rw [load, accumulator, width] at upto; omega }

theorem satisfiable {abi : Lowering.Abi} (launch : launchAbi descriptor = .ok abi)
    (legal : (dispatch 4 Unwaited.grid Unwaited.kernarg Unwaited.memory).Legal abi) :
    Satisfiable target descriptor :=
  ⟨abi, launch, fun firmware => ⟨Unwaited.input, Unwaited.args, Unwaited.kernarg,
    Unwaited.start abi firmware, starts_launchState 0 Unwaited.memory _ legal, legal,
    small_launch target _ Unwaited.passed⟩⟩

end AMDGPU.AITER.DqConvert.Goal
