import AMDGPU.AITER.AttnFwdNoKeys
import AMDGPU.Lowering.LoweredSimp

/-! A schedule that ends with a zero proves `StoresZero`. -/

namespace AMDGPU.AITER.AttnFwd.NoKeys

open Lowering
open Lowering.Contract (starts_launchState)
open BwdPreprocess (Grid dispatch Starts)
open CUDA.flash_attention_2.src.csrc.flash_attn.src.flash_fwd_launch_template

/-- A query of a sequence without keys sees none. -/
theorem lse_top {B : Nat} {seqlen_q seqlen_k : Fin B → Nat} (b : Fin B) (none : seqlen_k b = 0) (input) (h) (i) :
    ((flash_fwd_kernel_spec (𝕜 := ℝ) B 2 1 128 seqlen_q seqlen_k).f_math () input).softmax_lse b h i = ⊤ := by
  have result := (Shared.Flash2.forward_expected B 2 1 128 seqlen_q seqlen_k input b i h).2
  refine result.trans (ite_eq_right ?_)
  rintro ⟨j, -⟩
  exact absurd j.isLt (by omega)

/-- A zero is not `+∞`. -/
theorem not_top {memory : Memory} {cell : Nat} (zero : memory.read cell = 0) : ¬LseHolds memory cell ⊤ := by
  have code : loadNat memory cell 4 = 0 := by
    rw [Lowering.Contract.loadNat_word, zero]
    rfl
  have stored : read (𝕜 := ℝ) memory cell (.float .fp32) = some (.real (.ofReal 0)) := by
    have value : floatValue .fp32 0 = some (.ofReal 0) := by decide +kernel
    change (floatValue .fp32 (loadNat memory cell 4)).map _ = _
    rw [code, value]
    simp [ExtReal.cast, ExtReal.ofReal]
  intro holds
  have same := holds.1 ()
  simp only [stored, srcValue_upperExtendedReal, Option.bind_some, SrcValue.toReal?, ExtReal.toReal?] at same
  have equal : (some (SrcValue.real (ExtReal.ofReal 0)) : Option (SrcValue ℝ)) =
      some (.real (WithBot.some ⊤)) := by simpa [SrcValue.Same] using same
  cases equal

namespace Launch

theorem advance_reachable {program : Program} {origin : Machine grid.Group 4}
    (agents : List (Machine.Agent grid.Group 4)) (fuel : Nat) {m : Machine grid.Group 4}
    (before : Machine.Reachable program origin m) :
    Machine.Reachable program origin (advance program agents fuel m) := by
  induction fuel generalizing m with
  | zero => exact before
  | succ fuel ih =>
    unfold advance
    split
    · rename_i next found
      obtain ⟨agent, _, acted⟩ := List.exists_of_findSome?_eq_some found
      exact ih (before.step (Machine.act?_sound acted))
    · exact before

theorem foldl_reachable {program : Program} {origin : Machine grid.Group 4}
    (agents : grid.Group × Fin 4 → List (Machine.Agent grid.Group 4)) (fuel : Nat)
    (list : List (grid.Group × Fin 4)) {m : Machine grid.Group 4}
    (before : Machine.Reachable program origin m) :
    Machine.Reachable program origin
      (list.foldl (fun m entry => advance program (agents entry) fuel m) m) := by
  induction list generalizing m with
  | nil => exact before
  | cons entry rest ih => exact ih (advance_reachable _ _ before)

theorem final_reachable (program : Program) (abi : Abi) (firmware : Firmware) :
    Machine.Reachable program (start abi firmware) (final program abi firmware) :=
  foldl_reachable (fun entry => [.issue entry.1 entry.2, .vm entry.1 entry.2]) _ _
    (foldl_reachable (fun entry => [.issue entry.1 entry.2, .lgkm entry.1 entry.2 0]) _ _ .start)

theorem mem_waves : ∀ group index, (group, index) ∈ waves := by decide +kernel

theorem passed : args.Passed kernarg memory := by
  unfold Args.Passed
  decide +kernel

theorem rows : firstRow memory args.queryStarts 0 = 0 ∧ firstRow memory args.queryStarts 1 = 130 ∧
    firstRow memory args.keyStarts 0 = 0 ∧ firstRow memory args.keyStarts 1 = 0 := by decide +kernel

theorem apart : [(kernarg.toNat, 184), (args.queryStarts.toNat, 4 * (1 + 1)),
    (args.keyStarts.toNat, 4 * (1 + 1)), (args.q.toNat, 130 * 512), (args.k.toNat, 0 * 512),
    (args.v.toNat, 0 * 512), (args.lse.toNat, 2 * 130 * 4), (args.out.toNat, 130 * 512)].Pairwise Apart := by
  unfold Apart
  decide +kernel

theorem strides_eq : ∀ s ∈ [args.strideQ, args.strideK, args.strideV, args.strideOut],
    s.batch.toNat = 0 ∧ s.head.toNat = 128 ∧ s.row.toNat = 2 * 128 := by decide +kernel

theorem aligned : ∀ pointer ∈ [args.q, args.k, args.v, args.lse, args.out], pointer.toNat % 16 = 0 := by
  intro pointer member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem contiguous :
    Contiguous args kernarg memory (B := 1) (fun _ => 130) (fun _ => 0) 130 0 where
  first := ⟨rows.1, rows.2.2.1⟩
  lengths b := by
    obtain rfl : b = 0 := Subsingleton.elim _ _
    exact ⟨rows.2.1.trans (congrArg (· + 130) rows.1.symm), rows.2.2.2.trans rows.2.2.1.symm⟩
  last := ⟨rows.2.1, rows.2.2.2⟩
  longest _ := ⟨le_rfl, Nat.zero_le _⟩
  strides := strides_eq
  strideLse := ⟨by decide +kernel, by decide +kernel⟩
  aligned := aligned
  apart := apart

theorem stores_zero {target : Target} {words descriptor : List Nat} {entries : List (Option (Instr × Nat))}
    {abi : Abi} (decoded : Decode.codeInMode target abi.mode words = .ok entries)
    (launch : launchAbi descriptor = .ok abi) (legal : (dispatch 4 grid kernarg memory).Legal abi)
    (ends : ∀ firmware, endsWithZero (Decode.program entries) abi firmware = true) :
    StoresZero target words descriptor := by
  refine ⟨entries, abi, decoded, launch, fun firmware => ?_⟩
  have reached := final_reachable (Decode.program entries) abi firmware
  have both := ends firmware
  unfold endsWithZero at both
  generalize final (Decode.program entries) abi firmware = m at reached both
  obtain ⟨done, zero⟩ := Bool.and_eq_true_iff.mp both
  have finished : m.Finished := fun group index =>
    beq_iff_eq.mp (List.all_eq_true.mp done _ (mem_waves group index))
  have cell : args.lseCell memory 0 0 0 = args.lse.toNat := by decide +kernel
  have stored : m.global.read (args.lseCell memory 0 0 0) = 0 :=
    cell ▸ beq_iff_eq.mp zero
  refine ⟨1, fun _ => 130, fun _ => 0, 130, 0, args, kernarg, start abi firmware, 0, 0,
    (⟨0, by decide⟩ : Fin 130), legal, starts_launchState 0 memory _ legal, passed, contiguous, rfl,
    ⟨_, reached, finished, stored⟩, fun input => ⟨lse_top _ rfl _ _ _, ?_⟩⟩
  rintro ⟨access, last, bound, correct, holds⟩
  rw [lse_top _ rfl] at holds
  exact not_top (correct.result _ reached finished ▸ stored) holds

end Launch

end AMDGPU.AITER.AttnFwd.NoKeys
