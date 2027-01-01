import AMDGPU.Frontend.EnvSpec
import AMDGPU.Frontend.ModeCases
import AMDGPU.Frontend.Programs.AttnFwd942
import AMDGPU.Frontend.Programs.AttnFwd950
import AMDGPU.Frontend.Programs.BwdNoncausal942
import AMDGPU.Frontend.Programs.BwdNoncausal950
import AMDGPU.Frontend.Programs.BwdPreprocess942
import AMDGPU.Frontend.Programs.BwdPreprocess950

/-! Names resolve as expected, and execution stays inside accepted code. -/

namespace AMDGPU.Frontend

theorem symbol_expected : SymbolExpected := by
  intro sections symbols name kind s owner
  constructor
  swap
  · rintro ⟨only, isKind, isGlobal, there, low, inside, high⟩
    unfold File.symbol
    simp only [beq_eq_decide, only, there, isKind, isGlobal, low, inside, high, decide_true, Bool.and_true]
    rfl
  intro found
  unfold File.symbol at found
  split at found
  · rename_i only same
    split at found
    · rename_i place there
      obtain ⟨_, checks, found⟩ := Result.bind_ok found
      obtain ⟨_, bounds, found⟩ := Result.bind_ok found
      cases found
      have checks := require_ok checks
      have bounds := require_ok bounds
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at checks bounds
      simp only [beq_eq_decide] at same
      exact ⟨same, checks.1, checks.2, there, bounds.1.1, bounds.1.2, bounds.2⟩
    · cases found
  · cases found
  · cases found

theorem argument_expected : ArgumentExpected := by
  refine fun k p => ⟨fun index => ?_, fun name => ?_⟩
  · unfold Kernel.argument
    split <;> rename_i found <;> simp [found]
  · unfold Kernel.argumentNamed
    split <;> rename_i found
    · rw [found]; simp
    · rw [found]; simp
    · rename_i several
      exact iff_of_false (by simp) (several p)

/-! ### Execution stays inside the code -/

theorem program_prefix {code padding : Table} {pc : Nat} {entry : Instr × Nat}
    (here : Decode.program code pc = some entry) :
    Decode.program (code ++ padding) pc = some entry := by
  have found := Option.join_eq_some_iff.1 here
  have small := (List.getElem?_eq_some_iff.1 found).1
  exact Option.join_eq_some_iff.2 (by rwa [List.getElem?_append_left small])

/-- What `checkTargets` establishes for every instruction of the code. -/
theorem targets_of_check {code : Table} : ∀ {before rest : Table}, code = before ++ rest →
    checkTargets code rest = .ok () → ∀ pc instr size, before.length ≤ pc →
      Decode.program code pc = some (instr, size) → 0 < size →
        (∀ next ∈ instr.successors (pc + size), isInstruction code next = true) ∧
          ∀ target, branchTarget? instr (pc + size) = some target → 0 ≤ target := by
  intro before rest
  induction rest generalizing before with
  | nil =>
    intro whole _ pc instr size after fetch
    have := (List.getElem?_eq_some_iff.1 (Option.join_eq_some_iff.1 fetch)).1
    simp [whole] at this
    omega
  | cons entry rest ih =>
    intro whole checked pc instr size after fetch positive
    have shifted : code = (before ++ [entry]) ++ rest := by simp [whole]
    have later : checkTargets code rest = .ok () := by
      cases entry with
      | none => exact checked
      | some entry =>
        simp only [checkTargets] at checked
        split at checked
        · split at checked
          · exact checked
          · cases checked
        · split at checked
          · cases checked
          · split at checked
            · cases checked
            · exact checked
    by_cases here : pc = before.length
    · subst here
      have same : entry = some (instr, size) := by
        have := Option.join_eq_some_iff.1 fetch
        simpa [whole] using this
      subst same
      simp only [checkTargets] at checked
      split at checked
      · rename_i plain
        split at checked
        · rename_i follows
          obtain ⟨size, rfl⟩ : ∃ smaller, size = smaller + 1 := ⟨size - 1, by omega⟩
          refine ⟨fun next successor => ?_, fun target named => ?_⟩
          · have : next = before.length + (size + 1) := by
              simpa [(isPlain_cases plain _).1] using successor
            subst this
            unfold isInstruction Decode.program
            rw [shifted, List.getElem?_append_right (by simp)]
            simpa [List.head?_drop,
              show before.length + (size + 1) - (before.length + 1) = size by omega] using follows
          · rw [(isPlain_cases plain _).2] at named
            cases named
        · cases checked
      · have position : code.length - (rest.length + 1) = before.length := by simp [whole]
        rw [position] at checked
        split at checked
        · cases checked
        · rename_i ahead
          split at checked
          · cases checked
          · rename_i none
            rw [List.find?_eq_none] at none
            refine ⟨fun next successor => by simpa using none next successor, fun target named => ?_⟩
            rw [named] at ahead
            simpa using ahead
    · exact ih shifted later pc instr size (by simp; omega) fetch positive

theorem targets_expected : TargetsExpected := by
  intro k table checked entry isEntry list pc flow
  unfold Kernel.checkedCode at checked
  obtain ⟨entries, decoded, checked⟩ := Result.bind_ok checked
  obtain ⟨_, _, checked⟩ := Result.bind_ok checked
  obtain ⟨_, starts, checked⟩ := Result.bind_ok checked
  obtain ⟨_, targets, checked⟩ := Result.bind_ok checked
  cases checked
  obtain ⟨padding, whole⟩ := withoutPadding_prefix table
  have closed := targets_of_check (List.nil_append _).symm targets
  have positive : ∀ pc instr size, Decode.program table pc = some (instr, size) → 0 < size :=
    fun _ _ _ => moded_size decoded
  have extend : ∀ pc entry, Decode.program (withoutPadding table) pc = some entry →
      Decode.program table pc = some entry := by
    intro pc entry here
    rw [whole]
    exact program_prefix here
  have start : isInstruction (withoutPadding table) entry = true := forM_require starts entry isEntry
  suffices ∀ entry stop, Flow (Decode.program table) entry list stop →
      isInstruction (withoutPadding table) entry = true →
      ∀ pc, stop = some pc → isInstruction (withoutPadding table) pc = true by
    obtain ⟨⟨instr, size⟩, here⟩ := Option.isSome_iff_exists.1 (this entry _ flow start pc rfl)
    have ahead := (closed pc instr size (Nat.zero_le _) here (positive _ _ _ (extend _ _ here))).2
    refine ⟨instr, size, extend _ _ here, fun offset same => ?_, fun condition offset same => ?_⟩ <;>
    · subst same
      simpa [branchTarget?] using ahead _ rfl
  clear start flow isEntry
  intro entry stop flow
  induction flow with
  | here => rintro inside pc ⟨⟩; exact inside
  | exit => intro _ pc none; cases none
  | step fetch successor _ ih =>
    intro inside pc same
    obtain ⟨⟨instr, size⟩, here⟩ := Option.isSome_iff_exists.1 inside
    have own := extend _ _ here
    rw [fetch] at own
    cases own
    exact ih ((closed _ _ _ (Nat.zero_le _) here (positive _ _ _ fetch)).1 _ successor) pc same

theorem captured_branches {file : File} {program : Loaded} (loaded : file.load = .ok program) :
    capturedBranches file = .ok (branches program.table) := by
  unfold capturedBranches
  rw [loaded_kernel loaded]
  change (program.kernel.code >>= _) = _
  rw [loaded_code loaded]
  rfl

/-- What is said of another first branch, from one check for the kernel, one for the decoder and one for the
targets. -/
theorem wrong_branch {file : File} {program : Loaded} {start offset : Nat} {message : String}
    (kernel : (file.patch (start + 4 * 7) 2 offset).onlyKernel.isValue
      (program.kernel.redirect 7 offset) = true)
    (mode : program.kernel.descriptor.mode = .standard)
    (decoded : Result.isValue (Decode.code program.kernel.target (program.kernel.redirect 7 offset).words)
      ⟨program.redirect 7 offset⟩ = true)
    (kept : (program.redirect 7 offset).all (!setsMode ·) = true)
    (rejected : errorOf ((program.kernel.redirect 7 offset).accept (program.redirect 7 offset)) =
      some message) :
    branchMessage file start offset = some message := by
  unfold branchMessage
  rw [redirect_checked kernel mode decoded kept]
  exact rejected

set_option Elab.async false
set_option maxHeartbeats 8000000

-- Decoding recurses once for each word, and the longest kernel has 5392.
set_option maxRecDepth 100000

theorem captured_branches_expected : CapturedBranchesExpected :=
  ⟨(captured_branches Captures.attnFwd950_loaded).trans (by decide +kernel),
    (captured_branches Captures.bwdPreprocess950_loaded).trans (by decide +kernel),
    (captured_branches Captures.bwdNoncausal950_loaded).trans (by decide +kernel),
    (captured_branches Captures.attnFwd942_loaded).trans (by decide +kernel),
    (captured_branches Captures.bwdPreprocess942_loaded).trans (by decide +kernel),
    (captured_branches Captures.bwdNoncausal942_loaded).trans (by decide +kernel)⟩

theorem wrong_branches_expected : WrongBranchesExpected := by
  unfold WrongBranchesExpected
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · constructor <;> exact wrong_branch (program := Captures.attnFwd950Program) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · constructor <;> exact wrong_branch (program := Captures.bwdPreprocess950Program) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · constructor <;> exact wrong_branch (program := Captures.bwdNoncausal950Program) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · constructor <;> exact wrong_branch (program := Captures.attnFwd942Program) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · constructor <;> exact wrong_branch (program := Captures.bwdPreprocess942Program) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · constructor <;> exact wrong_branch (program := Captures.bwdNoncausal942Program) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact wrong_branch (program := Captures.bwdPreprocess950Program) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact wrong_branch (program := Captures.bwdPreprocess942Program) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem wrong_arguments_expected : WrongArgumentsExpected := by
  unfold WrongArgumentsExpected
  refine ⟨?_, ?_, ?_⟩ <;> decide_each [argumentMessages]

end AMDGPU.Frontend
