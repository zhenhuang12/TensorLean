import AMDGPU.Lowering.Instr.Bulk
import AMDGPU.Lowering.Instr.ControlRows
import AMDGPU.Lowering.Instr.GuardLoopSpec
import AMDGPU.Lowering.Instr.Sites

/-! Proofs for guarded loops and traps. -/

namespace AMDGPU.Lowering.Rows

open Instr (maxStates wellSpaced)

theorem leaves_once {State : Type} {step : State → State} {again : State → Bool} {first : State} {a b : Nat}
    (left : LeavesAfter step again first a) (right : LeavesAfter step again first b) : a = b := by
  rcases Nat.lt_trichotomy a b with less | same | more
  · exact absurd ((right.2.2 a left.1 less).symm.trans left.2.1) (by decide)
  · exact same
  · exact absurd ((left.2.2 b right.1 more).symm.trans right.2.1) (by decide)

/-- After `t` turns of the wave. `turns` is the number of turns of each lane. -/
structure Looping {State : Type} (saved : Nat) (vregs sregs : List Nat) (valid : Regs → Prop)
    (state : Regs → Fin 64 → State) (step : State → State) (r₀ : Regs) (turns : Fin 64 → Nat) (t : Nat) (r : Regs) :
    Prop where
  valid : valid r
  exec : ∀ lane : Fin 64, r.exec[lane] = (r₀.exec[lane] && decide (t < turns lane))
  state : ∀ lane : Fin 64, state r lane = if r₀.exec[lane] then step^[min t (turns lane)] (state r₀ lane) else state r₀ lane
  entered : ∀ lane, r.mask saved lane = r₀.exec[lane]
  keeps : Keeps r₀ r vregs (sregs ++ [saved, saved + 1, execReg, execReg + 1])

theorem guarded_loop_expected : GuardedLoopExpected := by
  intro State program target saved p start top bottom stop body vregs sregs valid state step again free lanes enter loop
    leave w running here ready ends
  classical
  obtain ⟨turns, own, none⟩ : ∃ turns : Fin 64 → Nat,
      (∀ lane : Fin 64, w.regs.exec[lane] = true → LeavesAfter step again (state w.regs lane) (turns lane)) ∧
      ∀ lane : Fin 64, w.regs.exec[lane] ≠ true → turns lane = 0 := by
    refine ⟨fun lane => if on : w.regs.exec[lane] = true then (ends lane on).choose else 0, fun lane on => ?_,
      fun lane off => ?_⟩
    · simp only [dite_eq_left on]
      exact (ends lane on).choose_spec
    · exact dite_eq_right off
  have control : ∀ low ∈ [saved, execReg], low ∉ sregs ∧ low + 1 ∉ sregs := fun low member => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> exact ⟨lanes.control _ (by simp), lanes.control _ (by simp)⟩
  -- The wave takes as many turns as its slowest lane.
  let longest := Finset.univ.sup turns
  have most : ∀ lane, turns lane ≤ longest := fun lane => Finset.le_sup (Finset.mem_univ lane)
  obtain ⟨r₁, run₁, saves, keeps₁⟩ := copy_pair w.regs saved execReg
  have first := lanes.same _ _ (keeps₁.mono (by simp) (by simp)) ready
  have exec₁ : r₁.exec = w.regs.exec := keeps₁.sameExec (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  let Loop := Looping saved vregs sregs valid state step w.regs turns
  have begin : Loop 0 r₁ := ⟨first.1, fun lane => by
      rw [exec₁]
      cases on : w.regs.exec[lane] with
      | false => rfl
      | true => rw [decide_eq_true (own lane on).1]; rfl,
    fun lane => by rw [first.2, Nat.zero_min]; exact (ite_self _).symm, fun lane => by rw [saves, exec_mask],
    keeps₁.mono (by simp) (by simp)⟩
  have turn : ∀ t r, Loop t r → ∃ r', Run (body ++ [.sand64 execReg (.reg execReg) (.reg p)]) r r' ∧ Loop (t + 1) r' ∧
      (r'.scc = true ↔ ∃ lane : Fin 64, w.regs.exec[lane] = true ∧ t + 1 < turns lane) := fun t r at' => by
    obtain ⟨a, runA, validA, stateA, againA, keepsA⟩ := lanes.run r at'.valid
    obtain ⟨b, runB, both, flag, keepsB⟩ := and_lanes a execReg execReg p
    have last := lanes.same _ _ (keepsB.mono (by simp) (by simp)) validA
    have execA : ∀ lane, a.mask execReg lane = r.exec[lane] := fun lane => by
      rw [keepsA.sameMask execReg (control _ (by simp)).1 (control _ (by simp)).2, exec_mask]
    have after : ∀ lane : Fin 64, state b lane =
        if w.regs.exec[lane] then step^[min (t + 1) (turns lane)] (state w.regs lane) else state w.regs lane := fun lane => by
      rw [last.2, stateA, at'.exec, at'.state]
      cases on : w.regs.exec[lane] with
      | false => rfl
      | true =>
        simp only [Bool.true_and, ite_true, decide_eq_true_eq]
        split_ifs with inside
        · rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega), Function.iterate_succ_apply']
        · rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)]
    have stays : ∀ lane, (a.mask execReg lane && a.mask p lane) = (w.regs.exec[lane] && decide (t + 1 < turns lane)) :=
      fun lane => by
      rw [execA, at'.exec]
      cases on : w.regs.exec[lane] with
      | false => rfl
      | true =>
        simp only [Bool.true_and]
        by_cases inside : t < turns lane
        · have active : r.exec[lane] = true := by rw [at'.exec, on, decide_eq_true inside]; rfl
          have value := after lane
          rw [last.2, on, ite_eq_left rfl, Nat.min_eq_left (by omega)] at value
          rw [againA lane active, value, decide_eq_true inside, Bool.true_and]
          by_cases more : t + 1 < turns lane
          · rw [decide_eq_true more, (own lane on).2.2 (t + 1) (by omega) more]
          · rw [decide_eq_false more, show t + 1 = turns lane by omega, (own lane on).2.1]
        · rw [decide_eq_false inside, decide_eq_false (by omega), Bool.false_and]
    refine ⟨b, runA.append runB, ⟨last.1, fun lane => ?_, after, fun lane => ?_, ?_⟩, ?_⟩
    · rw [exec_mask, both, stays]
    · rw [keepsB.sameMask saved (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega),
        keepsA.sameMask saved (control _ (by simp)).1 (control _ (by simp)).2, at'.entered]
    · refine at'.keeps.trans ((keepsA.append keepsB).mono (by simp) ?_)
      intro index member
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member ⊢
      tauto
    · rw [flag]
      refine exists_congr fun lane => ?_
      rw [stays, Bool.and_eq_true, decide_eq_true_eq]
  obtain ⟨n, total⟩ : ∃ n, max 1 longest = n + 1 := ⟨max 1 longest - 1, by omega⟩
  obtain ⟨paddedRun, spaced₁, -⟩ := padded_expected target _ _ _ run₁
  have walk₁ := (paddedRun.append (run_idle maxStates r₁)).walk enter w running here rfl
  obtain ⟨list, r₂, walk₂, ⟨t, sum, done⟩, spaced₂⟩ := loop_expected program target top bottom _ loop
    (fun n r => ∃ t, t + n = max 1 longest ∧ Loop t r) (fun n r => by
      rintro ⟨t, sum, at'⟩
      obtain ⟨r', run, next, flag⟩ := turn t r at'
      refine ⟨r', run, ⟨t + 1, by omega, next⟩, flag.trans ⟨?_, fun more => ?_⟩⟩
      · rintro ⟨lane, -, further⟩
        have := most lane
        omega
      · have less : t + 1 < longest := by omega
        obtain ⟨lane, -, further⟩ := Finset.lt_sup_iff.mp less
        refine ⟨lane, ?_, further⟩
        by_contra off
        rw [none lane off] at further
        omega)
    n { w with regs := r₁, pc := top } running rfl ⟨0, by omega, begin⟩
  obtain ⟨r₃, run₃, exec₃, keeps₃⟩ := copy_pair r₂ execReg saved
  have walk₃ := ((run_idle maxStates r₂).append run₃).walk leave { w with regs := r₂, pc := bottom } running rfl rfl
  have last := lanes.same _ _ (keeps₃.mono (by simp) (by simp)) done.valid
  have finished : ∀ lane, min t (turns lane) = turns lane := fun lane => Nat.min_eq_right (by have := most lane; omega)
  have execs : r₃.exec = w.regs.exec := exec_of_mask fun lane => by rw [exec₃, done.entered, exec_mask]
  refine ⟨_, r₃, (walk₁.append walk₂).append walk₃, ?_, last.1, execs, fun lane on count leaves => ?_,
    fun lane off => ?_, fun index outside => ?_, fun index outside => ?_⟩
  · rw [← List.append_assoc]
    exact joined_expected target _ _ (joined_expected target _ _ spaced₁ spaced₂) rfl
  · rw [last.2, done.state, on, ite_eq_left rfl, finished, leaves_once leaves (own lane on)]
  · rw [last.2, done.state, off, ite_eq_right Bool.false_ne_true]
  · rw [keeps₃.1 index List.not_mem_nil, done.keeps.1 index outside]
  · by_cases special : index = execReg ∨ index = execReg + 1
    · have pairs : r₃.pair execReg = w.regs.pair execReg := BitVec.eq_of_getLsbD_eq fun i bound => by
        have := congrArg (fun exec : Lanes Bool => exec[(⟨i, bound⟩ : Fin 64)]) execs
        simpa only [exec_get] using this
      have both := (group_loop_expected.pair_eq_iff_of r₃ w.regs execReg).mp pairs
      rcases special with rfl | rfl
      · exact both.1
      · exact both.2
    · rw [keeps₃.2 index (by simpa using special), done.keeps.2 index (by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at outside ⊢
        tauto)]

theorem guarded_trap_expected : GuardedTrapExpected := by
  intro program access temp p id start trap stop skip placed before over w running here
  subst here
  obtain ⟨size, size', size'', fetch, fetch', fetch'', rfl⟩ : ∃ size size' size'',
      program w.pc = some (.sand64 temp (.reg p) (.reg execReg), size) ∧
      program (w.pc + size) = some (.cbranch .scc0 skip, size') ∧
      program (w.pc + size + size') = some (.trap id, size'') ∧ stop = w.pc + size + size' + size'' := by
    cases placed with
    | cons fetch rest => cases rest with
      | cons fetch' rest => cases rest with
        | cons fetch'' rest => cases rest with
          | nil => exact ⟨_, _, _, fetch, fetch', fetch'', rfl⟩
  obtain rfl : trap = w.pc + size + size' := by
    cases before with
    | cons first rest => cases rest with
      | cons second rest => cases rest with
        | nil =>
          obtain rfl : _ = size := (Prod.mk.inj (Option.some.inj (first.symm.trans fetch))).2
          obtain rfl : _ = size' := (Prod.mk.inj (Option.some.inj (second.symm.trans fetch'))).2
          rfl
  obtain ⟨r', run, both, flag, keeps⟩ := and_lanes w.regs temp p execReg
  have placed : PlacedAt program w.pc [.sand64 temp (.reg p) (.reg execReg)] (w.pc + size) := .cons fetch (.nil _)
  have walk := run.walk placed w running rfl rfl
  have some_ : r'.scc = true ↔ ∃ lane : Fin 64, w.regs.exec[lane] = true ∧ w.regs.mask p lane = true := by
    rw [flag]
    refine exists_congr fun lane => ?_
    rw [Bool.and_eq_true, exec_mask]
    exact and_comm
  have jump := (guarded_branch_expected program { w with regs := r', pc := w.pc + size }
    { w with regs := r', pc := if Cond.scc0.eval r' then ((w.pc + size + size' : Nat) + skip).toNat else w.pc + size + size' }
    .scc0 skip size' running fetch').mpr rfl
  refine ⟨r', keeps, fun taken => ?_, fun none => ?_⟩
  · have set : Cond.scc0.eval r' = false := by simp [Cond.eval, some_.mpr taken]
    rw [set] at jump
    refine ⟨_, walk.append (.cons fetch' jump (.nil _)), rfl, trap_expected program access _ id size'' running fetch''⟩
  · have clear : Cond.scc0.eval r' = true := by
      have : r'.scc = false := Bool.eq_false_iff.mpr fun set => by
        obtain ⟨lane, on, holds⟩ := some_.mp set
        rw [none lane on] at holds
        cases holds
      simp [Cond.eval, this]
    rw [clear, ite_eq_left rfl, over] at jump
    exact walk.append (.cons fetch' jump (.nil _))

end AMDGPU.Lowering.Rows
