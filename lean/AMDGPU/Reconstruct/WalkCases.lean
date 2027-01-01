import AMDGPU.Frontend.DecodeMode
import AMDGPU.Reconstruct.Walk
import AMDGPU.Reconstruct.WalkCasesSpec

/-! The programs with loops over LDS buffers. -/

namespace AMDGPU.Timeline.Turns

open Symbolic

set_option maxRecDepth 100000

theorem turns_checked_expected : TurnsCheckedExpected := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> kernel_rfl

evaluate_def back := (pass good true).elim (Except.error ()) Except.ok
evaluate_def leave := (pass good false).elim (Except.error ()) Except.ok

theorem back_eq : pass good true = some back := by kernel_rfl

theorem leave_eq : pass good false = some leave := by kernel_rfl

evaluate_def entries := Decode.codeInMode .gfx950 .standard good

theorem back_ran : run (Code.ofEntries entries) [0] 100 [true] { regs := .launch [], pc := 0 } = .ok back := by kernel_rfl

theorem leave_ran : run (Code.ofEntries entries) [0] 100 [false] { regs := .launch [], pc := 0 } = .ok leave := by kernel_rfl

theorem passed : flows 1536 128 2 2 id (stretch back leave) next = true := by kernel_rfl

theorem path_chain (count : Nat) : Path next (path count) := by
  rw [path, Path, List.isChain_append]
  refine ⟨?_, List.isChain_singleton _, fun a inA b inB => ?_⟩
  · rw [List.isChain_map]
    refine List.isChain_iff_getElem.mpr fun k bound => ?_
    simp only [List.getElem_range, next]
    have : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases this with h | h | h
    · simp [h, show (k + 1) % 3 = 1 by omega]
    · simp [h, show (k + 1) % 3 = 2 by omega]
    · simp [h, show (k + 1) % 3 = 0 by omega]
  · cases count with
    | zero => simp at inA
    | succ k =>
      simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.getLast?_concat, Option.mem_def,
        Option.some.injEq, List.head?_cons] at inA inB
      subst inA inB
      have : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
      rcases this with h | h | h
      · simp [next, h, show (k + 1) % 3 = 1 by omega]
      · simp [next, h, show (k + 1) % 3 = 2 by omega]
      · simp [next, h, show (k + 1) % 3 = 0 by omega]

theorem first_turn (count : Nat) : ∀ n ∈ (path count).head?, turn n = 0 := by
  intro n member
  cases count with
  | zero => cases member; rfl
  | succ k =>
    rw [path, List.range_succ_eq_map] at member
    cases member; rfl

attribute [local irreducible] Lanes.ones Lanes.full Lanes.ofWords

theorem offsets (word : Word) (packed : Nat) (same : word.toNat * Lanes.ones = packed) :
    Lanes.ofWords (fun _ => word) = packed := by
  rw [← same]; exact (Footprint.ofWords_uniform word.isLt fun _ => rfl).symm

theorem Start.facts {env : Fin 2 → Env} (start : Start env) (wave : Fin 2) : (facts 0 wave).Holds (env wave) := by
  obtain ⟨low, high⟩ := start.full wave
  obtain ⟨five, six, seven⟩ := start.buffers wave
  refine ⟨fun entry member => ?_, nofun⟩
  simp only [Turns.facts, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  · show Lanes.ofWords (fun _ => (env wave).regs.sgpr 126) = _
    rw [low]; exact offsets _ _ (by kernel_rfl)
  · show Lanes.ofWords (fun _ => (env wave).regs.sgpr 127) = _
    rw [high]; exact offsets _ _ (by kernel_rfl)
  · show Lanes.ofWords (fun lane => ((env wave).regs.vgpr 0)[lane]) = _
    exact congrArg Lanes.ofWords (funext (start.items wave))
  · show Lanes.ofWords (fun _ => (env wave).regs.sgpr 5) = _
    rw [five]; exact offsets _ _ (by kernel_rfl)
  · show Lanes.ofWords (fun _ => (env wave).regs.sgpr 6) = _
    rw [six]; exact offsets _ _ (by kernel_rfl)
  · show Lanes.ofWords (fun _ => (env wave).regs.sgpr 7) = _
    rw [seven]; exact offsets _ _ (by kernel_rfl)

theorem turns_expected : TurnsExpected := by
  intro back' leave' isBack isLeave env count start node live
  cases back_eq.symm.trans isBack
  cases leave_eq.symm.trans isLeave
  obtain ⟨flow, short, walked⟩ := flows_expected 2 6 1536 128 2 2 id (stretch back leave) next (fun n => by
    by_cases first : n.val < 3
    · rw [stretch, ite_eq_left first]; exact run_formed back_ran
    · rw [stretch, ite_eq_right first]; exact run_formed leave_ran) passed
  obtain ⟨issued, meet, solo, allowed⟩ := flow_expected 2 6 1536 128 2 2 id node next env (path count) (fun _ => rfl) flow
    (by decide) short walked (path_chain count) start.start (fun n member wave => by
      have zero := first_turn count n member
      refine ⟨?_, ?_⟩
      · show (facts (turn n) wave).Holds (env wave)
        rw [zero]; exact start.facts wave
      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩)
  exact ⟨issued, fun i j other a inA b inB interval meets => other (meet i j other a inA b inB interval meets).2.1, solo, allowed⟩

end AMDGPU.Timeline.Turns

/-! ### A loop in a loop -/

namespace AMDGPU.Timeline.Inner

open Symbolic

set_option maxRecDepth 100000

theorem inner_checked_expected : InnerCheckedExpected := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> kernel_rfl

evaluate_def entries := Decode.codeInMode .gfx950 .standard good
evaluate_def enter := (part good 0 []).elim (Except.error ()) Except.ok
evaluate_def around := (part good 6 [true]).elim (Except.error ()) Except.ok
evaluate_def back := (part good 6 [false, true]).elim (Except.error ()) Except.ok
evaluate_def leave := (part good 6 [false, false]).elim (Except.error ()) Except.ok

theorem parts_eq : parts good = some [enter, around, back, leave] := by kernel_rfl

theorem enter_ran : run (Code.ofEntries entries) [0, 6] 100 [] { regs := .launch [], pc := 0 } = .ok enter := by kernel_rfl

theorem around_ran : run (Code.ofEntries entries) [0, 6] 100 [true] { regs := .launch [], pc := 6 } = .ok around := by kernel_rfl

theorem back_ran : run (Code.ofEntries entries) [0, 6] 100 [false, true] { regs := .launch [], pc := 6 } = .ok back := by
  kernel_rfl

theorem leave_ran : run (Code.ofEntries entries) [0, 6] 100 [false, false] { regs := .launch [], pc := 6 } = .ok leave := by
  kernel_rfl

theorem passed : flows 512 128 1 3 id (stretch fun n => [enter, around, back, leave][n]) next = true := by kernel_rfl

attribute [local irreducible] Lanes.ones Lanes.full Lanes.ofWords

theorem Start.facts {env : Fin 2 → Env} (start : Start env) (wave : Fin 2) : (facts wave).Holds (env wave) := by
  obtain ⟨low, high⟩ := start.full wave
  refine ⟨fun entry member => ?_, nofun⟩
  simp only [Inner.facts, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · show Lanes.ofWords (fun _ => (env wave).regs.sgpr 126) = _
    rw [low]; exact Turns.offsets _ _ (by kernel_rfl)
  · show Lanes.ofWords (fun _ => (env wave).regs.sgpr 127) = _
    rw [high]; exact Turns.offsets _ _ (by kernel_rfl)
  · show Lanes.ofWords (fun lane => ((env wave).regs.vgpr 0)[lane]) = _
    exact congrArg Lanes.ofWords (funext (start.items wave))

theorem inner_expected : InnerExpected := by
  intro a b c d same env path start chain stretch' node live
  cases parts_eq.symm.trans same
  obtain ⟨flow, short, walked⟩ := flows_expected 2 4 512 128 1 3 id stretch' next (fun n => by
    match n with
    | 0 => exact run_formed enter_ran
    | 1 => exact run_formed around_ran
    | 2 => exact run_formed back_ran
    | 3 => exact run_formed leave_ran) passed
  obtain ⟨issued, meet, solo, allowed⟩ := flow_expected 2 4 512 128 1 3 id node next env (0 :: path) (fun _ => rfl) flow
    (by decide) short walked chain start.start (fun n member wave => by
      cases member
      exact ⟨start.facts wave, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩)
  exact ⟨issued, fun i j other a inA b inB interval meets => other (meet i j other a inA b inB interval meets).2.1, solo, allowed⟩

end AMDGPU.Timeline.Inner
