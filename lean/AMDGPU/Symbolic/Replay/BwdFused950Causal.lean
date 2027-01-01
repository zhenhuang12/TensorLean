import AMDGPU.Reconstruct.FlowRuns
import AMDGPU.Reconstruct.LoopedLds
import AMDGPU.Symbolic.Replay.BwdFused950Paths

/-!
Each run of the fused backward kernel of gfx950 uses LDS only after the barrier that follows its stores. So what a
wave stores to LDS in an interval depends on LDS up to that interval, for any number of passes through the loops.
-/

namespace AMDGPU.Symbolic.Replay.Loops950

open Timeline

set_option maxRecDepth 1000000

evaluate_def enterBounds := (.ok (boundsOf enter) : Except Unit (List Nat))
evaluate_def again₁Bounds := (.ok (boundsOf again₁) : Except Unit (List Nat))
evaluate_def exit₁Bounds := (.ok (boundsOf exit₁) : Except Unit (List Nat))
evaluate_def betweenBounds := (.ok (boundsOf between) : Except Unit (List Nat))
evaluate_def again₂Bounds := (.ok (boundsOf again₂) : Except Unit (List Nat))
evaluate_def exit₂Bounds := (.ok (boundsOf exit₂) : Except Unit (List Nat))
evaluate_def leaveBounds := (.ok (boundsOf leave) : Except Unit (List Nat))
evaluate_def idleBounds := (.ok (boundsOf idle) : Except Unit (List Nat))
evaluate_def noQueriesBounds := (.ok (boundsOf noQueries) : Except Unit (List Nat))
evaluate_def keysOnlyBounds := (.ok (boundsOf keysOnly) : Except Unit (List Nat))
evaluate_def queriesOnlyBounds := (.ok (boundsOf queriesOnly) : Except Unit (List Nat))
evaluate_def noKeysBounds := (.ok (boundsOf noKeys) : Except Unit (List Nat))

theorem enter_causal : causal enterBounds enter = true := by kernel_rfl
theorem again₁_causal : causal again₁Bounds again₁ = true := by kernel_rfl
theorem exit₁_causal : causal exit₁Bounds exit₁ = true := by kernel_rfl
theorem between_causal : causal betweenBounds between = true := by kernel_rfl
theorem again₂_causal : causal again₂Bounds again₂ = true := by kernel_rfl
theorem exit₂_causal : causal exit₂Bounds exit₂ = true := by kernel_rfl
theorem leave_causal : causal leaveBounds leave = true := by kernel_rfl
theorem idle_causal : causal idleBounds idle = true := by kernel_rfl
theorem noQueries_causal : causal noQueriesBounds noQueries = true := by kernel_rfl
theorem keysOnly_causal : causal keysOnlyBounds keysOnly = true := by kernel_rfl
theorem queriesOnly_causal : causal queriesOnlyBounds queriesOnly = true := by kernel_rfl
theorem noKeys_causal : causal noKeysBounds noKeys = true := by kernel_rfl

variable {last : Nat} {env env' : Env}

/-- The run that `run_formed` describes may follow and precede others. -/
private theorem follow {stops : List Nat} {pc : Nat} {decisions : List Bool} {run' : SymPoint × List Event}
    {bounds : List Nat} (close : env.Close last env') (ran : run BwdFused950.code stops 10000 decisions (fresh pc) = .ok run')
    (checked : causal bounds run' = true) :
    (run'.1.after env).Close last (run'.1.after env') ∧
      ldsStoresIn (operations env run'.1.regs.graph run'.2) last = ldsStoresIn (operations env' run'.1.regs.graph run'.2) last :=
  have formed := run_formed ran
  ⟨close.after formed.1 formed.2.1 checked, close.stores formed.1 checked⟩

private theorem repeated {stops : List Nat} {pc : Nat} {decisions : List Bool} {run' : SymPoint × List Event}
    {bounds : List Nat} (close : env.Close last env') (ran : run BwdFused950.code stops 10000 decisions (fresh pc) = .ok run')
    (checked : causal bounds run' = true) (counter bound : SReg) :
    (run'.1.iterate env (trips env counter bound)).Close last (run'.1.iterate env' (trips env' counter bound)) ∧
      ldsStoresIn ((List.range (trips env counter bound)).flatMap fun pass =>
        operations (run'.1.iterate env pass) run'.1.regs.graph run'.2) last =
      ldsStoresIn ((List.range (trips env' counter bound)).flatMap fun pass =>
        operations (run'.1.iterate env' pass) run'.1.regs.graph run'.2) last :=
  have formed := run_formed ran
  close.loop formed.1 formed.2.1 checked (trips · counter bound) fun a b same => by unfold trips; rw [same]

theorem issued_causal (close : env.Close last env') : ldsStoresIn (issued env) last = ldsStoresIn (issued env') last := by
  obtain ⟨close₁, same₁⟩ := follow close enter_ran enter_causal
  obtain ⟨close₂, same₂⟩ := repeated close₁ again₁_ran again₁_causal 91 9
  obtain ⟨close₃, same₃⟩ := follow close₂ exit₁_ran exit₁_causal
  obtain ⟨close₄, same₄⟩ := follow close₃ between_ran between_causal
  obtain ⟨close₅, same₅⟩ := repeated close₄ again₂_ran again₂_causal 28 13
  obtain ⟨close₆, same₆⟩ := follow close₅ exit₂_ran exit₂_causal
  obtain ⟨-, same₇⟩ := follow close₆ leave_ran leave_causal
  simp only [issued, ldsStoresIn_append]
  exact congrArg₂ _ same₁ (congrArg₂ _ (congrArg₂ _ same₂ same₃) (congrArg₂ _ same₄ (congrArg₂ _ (congrArg₂ _ same₅ same₆) same₇)))

theorem keysIssued_causal (close : env.Close last env') :
    ldsStoresIn (keysIssued env) last = ldsStoresIn (keysIssued env') last := by
  obtain ⟨close₁, same₁⟩ := follow close enter_ran enter_causal
  obtain ⟨close₂, same₂⟩ := repeated close₁ again₁_ran again₁_causal 91 9
  obtain ⟨close₃, same₃⟩ := follow close₂ exit₁_ran exit₁_causal
  obtain ⟨-, same₄⟩ := follow close₃ keysOnly_ran keysOnly_causal
  simp only [keysIssued, ldsStoresIn_append]
  exact congrArg₂ _ same₁ (congrArg₂ _ (congrArg₂ _ same₂ same₃) same₄)

theorem queriesIssued_causal (close : env.Close last env') :
    ldsStoresIn (queriesIssued env) last = ldsStoresIn (queriesIssued env') last := by
  obtain ⟨close₁, same₁⟩ := follow close queriesOnly_ran queriesOnly_causal
  obtain ⟨close₂, same₂⟩ := repeated close₁ again₂_ran again₂_causal 28 13
  obtain ⟨close₃, same₃⟩ := follow close₂ exit₂_ran exit₂_causal
  obtain ⟨-, same₄⟩ := follow close₃ leave_ran leave_causal
  simp only [queriesIssued, ldsStoresIn_append]
  exact congrArg₂ _ same₁ (congrArg₂ _ (congrArg₂ _ same₂ same₃) same₄)

/-- A wave that runs from the first instruction to the end without a loop. -/
theorem straight_causal {decisions : List Bool} {stops : List Nat} {run' : SymPoint × List Event} {bounds : List Nat}
    (ran : run BwdFused950.code stops 10000 decisions (fresh 64) = .ok run') (checked : causal bounds run' = true)
    (close : env.Close last env') : ldsStoresIn (operations env run'.1.regs.graph run'.2) last =
      ldsStoresIn (operations env' run'.1.regs.graph run'.2) last :=
  (follow close ran checked).2

/-! ### Memory of the program end -/

private theorem alike_follow {stops : List Nat} {pc : Nat} {decisions : List Bool} {run' : SymPoint × List Event}
    {bounds : List Nat} (alike : env.Alike env') (ran : run BwdFused950.code stops 10000 decisions (fresh pc) = .ok run')
    (checked : causal bounds run' = true) : (run'.1.after env).Alike (run'.1.after env') ∧
      operations env run'.1.regs.graph run'.2 = operations env' run'.1.regs.graph run'.2 :=
  have formed := run_formed ran
  ⟨alike.after formed.1 formed.2.1 checked, alike.operations formed.1 checked⟩

private theorem alike_repeated {stops : List Nat} {pc : Nat} {decisions : List Bool} {run' : SymPoint × List Event}
    {bounds : List Nat} (alike : env.Alike env') (ran : run BwdFused950.code stops 10000 decisions (fresh pc) = .ok run')
    (checked : causal bounds run' = true) (counter bound : SReg) :
    (run'.1.iterate env (trips env counter bound)).Alike (run'.1.iterate env' (trips env' counter bound)) ∧
      ((List.range (trips env counter bound)).flatMap fun pass =>
        operations (run'.1.iterate env pass) run'.1.regs.graph run'.2) =
      (List.range (trips env' counter bound)).flatMap fun pass =>
        operations (run'.1.iterate env' pass) run'.1.regs.graph run'.2 :=
  have formed := run_formed ran
  alike.loop formed.1 formed.2.1 checked (trips · counter bound) fun a b same => by unfold trips; rw [same]

theorem issued_alike (alike : env.Alike env') : issued env = issued env' := by
  obtain ⟨alike₁, same₁⟩ := alike_follow alike enter_ran enter_causal
  obtain ⟨alike₂, same₂⟩ := alike_repeated alike₁ again₁_ran again₁_causal 91 9
  obtain ⟨alike₃, same₃⟩ := alike_follow alike₂ exit₁_ran exit₁_causal
  obtain ⟨alike₄, same₄⟩ := alike_follow alike₃ between_ran between_causal
  obtain ⟨alike₅, same₅⟩ := alike_repeated alike₄ again₂_ran again₂_causal 28 13
  obtain ⟨alike₆, same₆⟩ := alike_follow alike₅ exit₂_ran exit₂_causal
  obtain ⟨-, same₇⟩ := alike_follow alike₆ leave_ran leave_causal
  exact congrArg₂ _ same₁ (congrArg₂ _ (congrArg₂ _ same₂ same₃) (congrArg₂ _ same₄ (congrArg₂ _ (congrArg₂ _ same₅ same₆) same₇)))

theorem keysIssued_alike (alike : env.Alike env') : keysIssued env = keysIssued env' := by
  obtain ⟨alike₁, same₁⟩ := alike_follow alike enter_ran enter_causal
  obtain ⟨alike₂, same₂⟩ := alike_repeated alike₁ again₁_ran again₁_causal 91 9
  obtain ⟨alike₃, same₃⟩ := alike_follow alike₂ exit₁_ran exit₁_causal
  obtain ⟨-, same₄⟩ := alike_follow alike₃ keysOnly_ran keysOnly_causal
  exact congrArg₂ _ same₁ (congrArg₂ _ (congrArg₂ _ same₂ same₃) same₄)

theorem queriesIssued_alike (alike : env.Alike env') : queriesIssued env = queriesIssued env' := by
  obtain ⟨alike₁, same₁⟩ := alike_follow alike queriesOnly_ran queriesOnly_causal
  obtain ⟨alike₂, same₂⟩ := alike_repeated alike₁ again₂_ran again₂_causal 28 13
  obtain ⟨alike₃, same₃⟩ := alike_follow alike₂ exit₂_ran exit₂_causal
  obtain ⟨-, same₄⟩ := alike_follow alike₃ leave_ran leave_causal
  exact congrArg₂ _ same₁ (congrArg₂ _ (congrArg₂ _ same₂ same₃) same₄)

theorem straight_alike {decisions : List Bool} {stops : List Nat} {run' : SymPoint × List Event} {bounds : List Nat}
    (ran : run BwdFused950.code stops 10000 decisions (fresh 64) = .ok run') (checked : causal bounds run' = true)
    (alike : env.Alike env') : operations env run'.1.regs.graph run'.2 = operations env' run'.1.regs.graph run'.2 :=
  (alike_follow alike ran checked).2

end AMDGPU.Symbolic.Replay.Loops950
