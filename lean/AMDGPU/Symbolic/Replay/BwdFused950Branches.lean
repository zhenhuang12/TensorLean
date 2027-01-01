import AMDGPU.Reconstruct.LoopedLds
import AMDGPU.Symbolic.Replay.BwdFused950Passes

/-!
Which way a wave takes through the fused backward kernel of gfx950, from the numbers of queries and keys and the
position of its workgroup in the grid.
-/

namespace AMDGPU.Symbolic.Replay.Loops950

set_option maxRecDepth 1000000

/-- The numbers of queries `queries` and keys `keys` of the batch and the position `block` of the workgroup. -/
structure Sizes (env : Env) (queries keys block : Nat) : Prop where
  small : queries ≤ 2 ^ 17 ∧ keys ≤ 2 ^ 17 ∧ block < 2 ^ 12
  queries : (argument env 204).toNat = queries
  keys : (argument env 208).toNat = keys
  block : (env.regs.sgpr 17).toNat = block
  exec : env.regs.sgpr 126 = 0xffffffff ∧ env.regs.sgpr 127 = 0xffffffff

/-- The branches of a run, in program order. -/
def branches (events : List Event) : List (Id × Bool) := events.filterMap fun
  | .decided condition taken => some (condition, taken)
  | _ => none

theorem branch_listed {events : List Event} {condition : Id} {taken : Bool} (member : .decided condition taken ∈ events) :
    (condition, taken) ∈ branches events :=
  List.mem_filterMap.mpr ⟨_, member, rfl⟩

/-! ### Conditions -/

private def number (value : Nat) : Term := .app0 (.const value)
private def argumentTerm (offset : Nat) : Term :=
  .app3 (.readGlobal false offset) (.app0 (.sgpr 0)) (.app0 (.sgpr 1)) (number 0)
private def firstTerm : Term := .app2 (.lanes (.bin .shl)) (.app0 (.sgpr 17)) (number 6)
/-- The sequence ends at or before the block of the workgroup. -/
private def pastTerm (offset : Nat) : Term := .app2 (.lanes (.scmp .geI32)) firstTerm (argumentTerm offset)
/-- The sequence is not empty. -/
private def someTerm (length : Term) : Term :=
  .app2 (.lanes (.scmp .gtI32)) (.app2 (.lanes (.bin .add)) length (number 63)) (number 63)
private def activeTerm : Term :=
  .app1 (.lanes .nonzero) (.app2 (.lanes (.bin .or)) (.app0 (.sgpr 126)) (.app0 (.sgpr 127)))
private def laterTerm : Term := .app2 (.lanes (.scmp .geI32)) (.app0 (.sgpr 33)) (.app0 (.sgpr 70))

variable {env : Env} {refs : Id → LaneWord}

private theorem flag_test (b : Bool) : (flag b != 0) = b := by cases b <;> rfl

private theorem sle_small {a b : Word} (first : a.toNat < 2 ^ 31) (second : b.toNat < 2 ^ 31) :
    a.sle b = decide (a.toNat ≤ b.toNat) := by
  rw [BitVec.sle_eq_decide, BitVec.toInt_eq_toNat_of_lt (by omega), BitVec.toInt_eq_toNat_of_lt (by omega)]
  simp only [Int.ofNat_le]

private theorem slt_small {a b : Word} (first : a.toNat < 2 ^ 31) (second : b.toNat < 2 ^ 31) :
    a.slt b = decide (a.toNat < b.toNat) := by
  rw [BitVec.slt_eq_decide, BitVec.toInt_eq_toNat_of_lt (by omega), BitVec.toInt_eq_toNat_of_lt (by omega)]
  simp only [Int.ofNat_lt]

private theorem past_value (offset : Nat) {length block : Nat} (same : (argument env offset).toNat = length)
    (position : (env.regs.sgpr 17).toNat = block) (small : length ≤ 2 ^ 17) (few : block < 2 ^ 12) :
    ((pastTerm offset).eval env refs 0 != 0) = decide (length ≤ 64 * block) := by
  have value : (pastTerm offset).eval env refs 0 =
      flag ((argument env offset).sle (env.regs.sgpr 17 <<< 6)) := by
    simp only [pastTerm, firstTerm, argumentTerm, number, Term.eval, Op.eval, argument, Env.globalAt]
    rfl
  have shifted : (env.regs.sgpr 17 <<< 6).toNat = 64 * block := by
    rw [BitVec.toNat_shiftLeft, position, Nat.shiftLeft_eq]
    omega
  rw [value, flag_test, sle_small (by omega) (by omega), same, shifted]

private theorem some_value {length : Term} {word : Word} {count : Nat} (here : length.eval env refs 0 = word)
    (same : word.toNat = count) (small : count ≤ 2 ^ 17) :
    ((someTerm length).eval env refs 0 != 0) = decide (0 < count) := by
  have value : (someTerm length).eval env refs 0 = flag ((63 : Word).slt (word + 63)) := by
    rw [← here]
    rfl
  have sum : (word + 63).toNat = count + 63 := by
    rw [BitVec.toNat_add, same]
    show (count + 63) % 2 ^ 32 = _
    omega
  rw [value, flag_test, slt_small (by decide) (by omega), sum]
  show decide (63 < count + 63) = _
  exact decide_eq_decide.mpr (by omega)

private theorem argument_value (offset : Nat) : (argumentTerm offset).eval env refs 0 = argument env offset := by
  simp only [argumentTerm, number, Term.eval, Op.eval, argument, Env.globalAt]
  rfl

private theorem active_value (exec : env.regs.sgpr 126 = 0xffffffff ∧ env.regs.sgpr 127 = 0xffffffff) :
    (activeTerm.eval env refs 0 != 0) = true := by
  have value : activeTerm.eval env refs 0 =
      LaneOp.nonzero.eval [env.regs.sgpr 126 ||| env.regs.sgpr 127] := rfl
  rw [value, exec.1, exec.2]
  decide

/-! ### The ways -/

variable {queries keys block : Nat}

/-- A branch whose condition has this term. -/
private theorem branch {run' : SymPoint × List Event} (wf : run'.1.regs.graph.Wf) {condition : Id} {term : Term}
    (same : run'.1.regs.graph.term 12 condition = term) {taken : Bool}
    (value : (term.eval env (run'.1.regs.graph.value env) 0 != 0) = taken) :
    (run'.1.regs.graph.value env condition 0 != 0) = taken := by
  rw [Graph.value_eq env wf same, value]

/-- The branches that the run lists are those that a wave takes from `env`. -/
def Taken (env : Env) (run : SymPoint × List Event) : Prop :=
  ∀ condition taken, .decided condition taken ∈ run.2 → (run.1.regs.graph.value env condition 0 != 0) = taken

private theorem past (sizes : Sizes env queries keys block) :
    ((pastTerm 208).eval env refs 0 != 0) = decide (keys ≤ 64 * block) ∧
      ((pastTerm 204).eval env refs 0 != 0) = decide (queries ≤ 64 * block) :=
  ⟨past_value 208 sizes.keys sizes.block sizes.small.2.1 sizes.small.2.2,
    past_value 204 sizes.queries sizes.block sizes.small.1 sizes.small.2.2⟩

private theorem enter_list : branches enter.2 = [(68, false), (319, true)] := by kernel_rfl
private theorem noQueries_list : branches noQueries.2 = [(68, false), (319, false), (490, true), (995, true)] := by kernel_rfl
private theorem queriesOnly_list : branches queriesOnly.2 = [(68, true), (81, false), (360, true)] := by kernel_rfl
private theorem noKeys_list : branches noKeys.2 = [(68, true), (81, false), (360, false), (533, true)] := by kernel_rfl
private theorem idle_list : branches idle.2 = [(68, true), (81, true)] := by kernel_rfl
private theorem between_list : branches between.2 = [(545, false), (794, true)] := by kernel_rfl
private theorem keysOnly_list : branches keysOnly.2 = [(545, true)] := by kernel_rfl

/-- The last run has no branch. -/
theorem leave_list : branches leave.2 = [] := by kernel_rfl

theorem enter_taken (sizes : Sizes env queries keys block) (inKeys : 64 * block < keys) (some : 0 < queries) :
    Taken env enter := by
  have wf := (Timeline.run_formed enter_ran).1
  intro condition taken member
  have listed := branch_listed member
  rw [enter_list] at listed
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact branch wf (term := pastTerm 208) (by kernel_rfl) ((past sizes).1.trans (decide_eq_false (by omega)))
  · exact branch wf (term := someTerm (argumentTerm 204)) (by kernel_rfl)
      ((some_value (argument_value 204) sizes.queries sizes.small.1).trans (decide_eq_true some))

theorem noQueries_taken (sizes : Sizes env queries keys block) (inKeys : 64 * block < keys) (none : queries = 0) :
    Taken env noQueries := by
  have wf := (Timeline.run_formed noQueries_ran).1
  intro condition taken member
  have listed := branch_listed member
  rw [noQueries_list] at listed
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact branch wf (term := pastTerm 208) (by kernel_rfl) ((past sizes).1.trans (decide_eq_false (by omega)))
  · exact branch wf (term := someTerm (argumentTerm 204)) (by kernel_rfl)
      ((some_value (argument_value 204) sizes.queries sizes.small.1).trans (decide_eq_false (by omega)))
  · exact branch wf (term := activeTerm) (by kernel_rfl) (active_value sizes.exec)
  · exact branch wf (term := pastTerm 204) (by kernel_rfl) ((past sizes).2.trans (decide_eq_true (by omega)))

theorem queriesOnly_taken (sizes : Sizes env queries keys block) (pastKeys : keys ≤ 64 * block)
    (inQueries : 64 * block < queries) (some : 0 < keys) : Taken env queriesOnly := by
  have wf := (Timeline.run_formed queriesOnly_ran).1
  intro condition taken member
  have listed := branch_listed member
  rw [queriesOnly_list] at listed
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact branch wf (term := pastTerm 208) (by kernel_rfl) ((past sizes).1.trans (decide_eq_true pastKeys))
  · exact branch wf (term := pastTerm 204) (by kernel_rfl) ((past sizes).2.trans (decide_eq_false (by omega)))
  · exact branch wf (term := someTerm (argumentTerm 208)) (by kernel_rfl)
      ((some_value (argument_value 208) sizes.keys sizes.small.2.1).trans (decide_eq_true some))

theorem noKeys_taken (sizes : Sizes env queries keys block) (inQueries : 64 * block < queries) (none : keys = 0) :
    Taken env noKeys := by
  have wf := (Timeline.run_formed noKeys_ran).1
  intro condition taken member
  have listed := branch_listed member
  rw [noKeys_list] at listed
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact branch wf (term := pastTerm 208) (by kernel_rfl) ((past sizes).1.trans (decide_eq_true (by omega)))
  · exact branch wf (term := pastTerm 204) (by kernel_rfl) ((past sizes).2.trans (decide_eq_false (by omega)))
  · exact branch wf (term := someTerm (argumentTerm 208)) (by kernel_rfl)
      ((some_value (argument_value 208) sizes.keys sizes.small.2.1).trans (decide_eq_false (by omega)))
  · exact branch wf (term := activeTerm) (by kernel_rfl) (active_value sizes.exec)

theorem idle_taken (sizes : Sizes env queries keys block) (pastKeys : keys ≤ 64 * block)
    (pastQueries : queries ≤ 64 * block) : Taken env idle := by
  have wf := (Timeline.run_formed idle_ran).1
  intro condition taken member
  have listed := branch_listed member
  rw [idle_list] at listed
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact branch wf (term := pastTerm 208) (by kernel_rfl) ((past sizes).1.trans (decide_eq_true pastKeys))
  · exact branch wf (term := pastTerm 204) (by kernel_rfl) ((past sizes).2.trans (decide_eq_true pastQueries))

/-! After the first loop the kernel compares registers that it has kept. -/

variable {wave : Fin 4}

private theorem later_value (entering : Entering wave env) (sizes : Sizes env queries keys block) :
    (laterTerm.eval (middle env) refs 0 != 0) = decide (queries ≤ 64 * block) := by
  obtain ⟨first, length, -⟩ := middle_registers entering
  have value : laterTerm.eval (middle env) refs 0 =
      flag (((middle env).regs.sgpr 70).sle ((middle env).regs.sgpr 33)) := rfl
  have small := sizes.small
  have shifted : (64 * env.regs.sgpr 17).toNat = 64 * block := by
    rw [BitVec.toNat_mul, sizes.block]
    show 64 * block % 2 ^ 32 = _
    omega
  rw [value, flag_test, first, length, sle_small (by rw [sizes.queries]; omega) (by omega), sizes.queries, shifted]

theorem between_taken (entering : Entering wave env) (sizes : Sizes env queries keys block)
    (inQueries : 64 * block < queries) (some : 0 < keys) : Taken (middle env) between := by
  have wf := (Timeline.run_formed between_ran).1
  intro condition taken member
  have listed := branch_listed member
  rw [between_list] at listed
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact branch wf (term := laterTerm) (by kernel_rfl) ((later_value entering sizes).trans (decide_eq_false (by omega)))
  · refine branch wf (term := someTerm (.app0 (.sgpr 71))) (by kernel_rfl) ?_
    exact (some_value (show (Term.app0 (.sgpr 71)).eval (middle env) _ 0 = argument env 208 from
      (middle_registers entering).2.2) sizes.keys sizes.small.2.1).trans
      (decide_eq_true some)

theorem keysOnly_taken (entering : Entering wave env) (sizes : Sizes env queries keys block)
    (pastQueries : queries ≤ 64 * block) : Taken (middle env) keysOnly := by
  have wf := (Timeline.run_formed keysOnly_ran).1
  intro condition taken member
  have listed := branch_listed member
  rw [keysOnly_list] at listed
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  obtain ⟨rfl, rfl⟩ := listed
  exact branch wf (term := laterTerm) (by kernel_rfl) ((later_value entering sizes).trans (decide_eq_true pastQueries))

/-! ### Passes -/

theorem blocks_small {length : Word} (small : length.toNat ≤ 2 ^ 17) :
    (blocksOf length).toNat = (length.toNat + 63) / 64 := by
  have shift {word : Word} (low : word.toNat < 2 ^ 31) (count : Nat) :
      (word.sshiftRight count).toNat = word.toNat / 2 ^ count := by
    rw [BitVec.sshiftRight_eq_of_msb_false (by rw [BitVec.msb_eq_decide]; exact decide_eq_false (by omega)),
      BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have sum : (length + 63).toNat = length.toNat + 63 := by
    rw [BitVec.toNat_add]
    show (length.toNat + 63) % 2 ^ 32 = _
    omega
  have none : (length + 63).sshiftRight 31 = 0 :=
    BitVec.eq_of_toNat_eq (by
      rw [shift (by omega), sum]
      show _ = 0
      omega)
  have whole : length + ((length + 63).sshiftRight 31) >>> 26 + 63 = length + 63 := by
    rw [none]
    simp
  unfold blocksOf
  rw [whole, shift (by omega), sum]
  norm_num

/-- The number of passes before the last one. -/
theorem passes_small {length : Word} (small : length.toNat ≤ 2 ^ 17) (some : 0 < length.toNat) :
    (blocksOf length - 1).toNat + 1 = (length.toNat + 63) / 64 := by
  have count := blocks_small small
  rw [BitVec.toNat_sub, count]
  show (2 ^ 32 - 1 + _) % 2 ^ 32 + 1 = _
  omega

end AMDGPU.Symbolic.Replay.Loops950
