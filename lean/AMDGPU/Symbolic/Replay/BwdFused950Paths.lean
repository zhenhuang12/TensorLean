import AMDGPU.Symbolic.Replay.BwdFused950

/-!
The other ways through the captured `bwd_kernel_fused_noncausal` kernel of gfx950. `Loops950.wave` follows a
wave whose workgroup has a block of keys and a block of queries. A workgroup of the grid may have only one of
them, or none, and the batch may lack queries or keys.

A workgroup has a block of keys if `64 * y < max_seqlen_k`, and of queries if `64 * y < max_seqlen_q`, where `y`
is its position in the grid.
-/

namespace AMDGPU.Symbolic.Replay.Loops950

open BwdFused950 (entries code code_eq)

set_option maxRecDepth 1000000

-- Neither a block of keys nor one of queries.
evaluate_def idle := run code [] 10000 [true, true] (fresh 64)
-- A block of keys in a batch without queries: the first loop has no pass, and `DK` and `DV` are 0.
evaluate_def noQueries := run code [780] 10000 [false, false, true, true] (fresh 64)
-- A block of keys and none of queries, after the first loop.
evaluate_def keysOnly := run code [2632] 10000 [true] (fresh 1917)
-- A block of queries and none of keys, up to the second loop.
evaluate_def queriesOnly := run code [2632] 10000 [true, false, false, false] (fresh 64)
-- A block of queries in a batch without keys: the second loop has no pass, and `DQ` is 0.
evaluate_def noKeys := run code [2632] 10000 [true, false, false, true] (fresh 64)

-- The head of the second loop when the first part was skipped.
evaluate_def entryQueries := (.ok { queriesOnly.1 with
    regs := .launch [], interval := 0, lgkm := queriesOnly.1.lgkm.map (·.forget) } : Except Unit SymPoint)
evaluate_def queriesAgain := run code [2632, 3474] 10000 [true] entryQueries
evaluate_def queriesExit := run code [2632, 3474] 10000 [false] entryQueries

theorem idle_ran : run code [] 10000 [true, true] (fresh 64) = .ok idle := by kernel_rfl
theorem noQueries_ran : run code [780] 10000 [false, false, true, true] (fresh 64) = .ok noQueries := by
  kernel_rfl
theorem keysOnly_ran : run code [2632] 10000 [true] (fresh 1917) = .ok keysOnly := by kernel_rfl
theorem queriesOnly_ran : run code [2632] 10000 [true, false, false, false] (fresh 64) = .ok queriesOnly := by
  kernel_rfl
theorem noKeys_ran : run code [2632] 10000 [true, false, false, true] (fresh 64) = .ok noKeys := by kernel_rfl
theorem queriesAgain_ran : run code [2632, 3474] 10000 [true] entryQueries = .ok queriesAgain := by kernel_rfl
theorem queriesExit_ran : run code [2632, 3474] 10000 [false] entryQueries = .ok queriesExit := by kernel_rfl

theorem idle_finished : idle.1.finished = true := by kernel_rfl
theorem noQueries_finished : noQueries.1.finished = true := by kernel_rfl
theorem keysOnly_finished : keysOnly.1.finished = true := by kernel_rfl
theorem noKeys_finished : noKeys.1.finished = true := by kernel_rfl

theorem queriesAgain_same : Reaches.SameRun queriesAgain again₂ := ⟨by kernel_rfl, by kernel_rfl, by kernel_rfl⟩
theorem queriesExit_same : Reaches.SameRun queriesExit exit₂ := ⟨by kernel_rfl, by kernel_rfl, by kernel_rfl⟩
theorem queriesOnly_ends : queriesOnly.1.continuesAt entryQueries = true := by kernel_rfl
theorem queriesAgain_ends : queriesAgain.1.continuesAt (fresh 2632) = true := by kernel_rfl
theorem queriesExit_ends : queriesExit.1.continuesAt (fresh 3474) = true := by kernel_rfl

/-! ### The waves -/

variable {next : Point → Point → Prop} {holds : Env → Graph → Event → Prop} {fits : Env → Prop} {env : Env}

/-- A run from the first instruction to the program end. -/
theorem straight {decisions : List Bool} {stops : List Nat} {last : SymPoint × List Event}
    (sound : RunsBy code next holds fits) (memory : fits env) (ran : run code stops 10000 decisions (fresh 64) = .ok last)
    (valid : ∀ event ∈ last.2, holds env last.1.regs.graph event) :
    ReachesBy next (fresh 64) env (operations env last.1.regs.graph last.2) last.1
      env :=
  ReachesBy.of_run sound memory ran rfl valid

/-- What a wave with keys and without queries leaves to prove. -/
structure KeysObligations (holds : Env → Graph → Event → Prop) (env : Env) : Prop where
  enter : ∀ event ∈ enter.2, holds env enter.1.regs.graph event
  again₁ : ∀ k < trips (head₁ env) 91 9, ∀ event ∈ again₁.2, event.isDecision = false →
    holds (again₁.1.iterate (head₁ env) k) again₁.1.regs.graph event
  exit₁ : ∀ event ∈ exit₁.2, event.isDecision = false → holds (last₁ env) exit₁.1.regs.graph event
  leave : ∀ event ∈ keysOnly.2, holds (middle env) keysOnly.1.regs.graph event

def keysIssued (env : Env) : List (Nat × Pending) :=
  operations env enter.1.regs.graph enter.2 ++
  ((((List.range (trips (head₁ env) 91 9)).flatMap fun k =>
      operations (again₁.1.iterate (head₁ env) k) again₁.1.regs.graph again₁.2) ++
    operations (last₁ env) exit₁.1.regs.graph exit₁.2) ++
  operations (middle env) keysOnly.1.regs.graph keysOnly.2)

theorem keysWave (sound : RunsBy code next holds fits) (memory : fits env) (obligations : KeysObligations holds env) :
    ReachesBy next (fresh 64) env (keysIssued env) keysOnly.1
      (middle env) := by
  have memory₁ : fits (head₁ env) := sound.after _ memory
  have memory₂ : fits (last₁ env) := sound.iterate _ _ memory₁
  have memory₃ : fits (middle env) := sound.after _ memory₂
  have run₁ := ReachesBy.segment (head := entry₁) sound memory enter_ran rfl obligations.enter enter_ends
    (launch_values _)
  have loop₁ := ReachesBy.counted (after := fresh 1917) (counter := 91) (bound := 9) sound memory₁ rfl rfl
    again₁_ran exit₁_ran firstAgain₁_ran firstExit₁_ran firstAgain₁_same firstExit₁_same again₁_ends
    firstAgain₁_ends rfl exit₁_ends firstExit₁_ends counts₁ again₁_test exit₁_test obligations.again₁ obligations.exit₁
  exact run₁.trans (loop₁.trans (ReachesBy.of_run sound memory₃ keysOnly_ran rfl obligations.leave))

/-- The environments of a wave with queries and without keys. -/
def queriesHead (env : Env) : Env := queriesOnly.1.after env
def queriesLast (env : Env) : Env := again₂.1.iterate (queriesHead env) (trips (queriesHead env) 28 13)
def queriesFinal (env : Env) : Env := exit₂.1.after (queriesLast env)

/-- What a wave with queries and without keys leaves to prove. -/
structure QueriesObligations (holds : Env → Graph → Event → Prop) (env : Env) : Prop where
  enter : ∀ event ∈ queriesOnly.2, holds env queriesOnly.1.regs.graph event
  again₂ : ∀ k < trips (queriesHead env) 28 13, ∀ event ∈ again₂.2, event.isDecision = false →
    holds (again₂.1.iterate (queriesHead env) k) again₂.1.regs.graph event
  exit₂ : ∀ event ∈ exit₂.2, event.isDecision = false →
    holds (queriesLast env) exit₂.1.regs.graph event
  leave : ∀ event ∈ leave.2, holds (queriesFinal env) leave.1.regs.graph event

def queriesIssued (env : Env) : List (Nat × Pending) :=
  operations env queriesOnly.1.regs.graph queriesOnly.2 ++
  ((((List.range (trips (queriesHead env) 28 13)).flatMap fun k =>
      operations (again₂.1.iterate (queriesHead env) k) again₂.1.regs.graph again₂.2) ++
    operations (queriesLast env) exit₂.1.regs.graph exit₂.2) ++
  operations (queriesFinal env) leave.1.regs.graph leave.2)

theorem queriesWave (sound : RunsBy code next holds fits) (memory : fits env)
    (obligations : QueriesObligations holds env) :
    ReachesBy next (fresh 64) env (queriesIssued env) leave.1 (queriesFinal env) := by
  have memory₁ : fits (queriesHead env) := sound.after _ memory
  have memory₂ : fits (queriesLast env) := sound.iterate _ _ memory₁
  have memory₃ : fits (queriesFinal env) := sound.after _ memory₂
  have run₁ := ReachesBy.segment (head := entryQueries) sound memory queriesOnly_ran rfl obligations.enter
    queriesOnly_ends (launch_values _)
  have loop₂ := ReachesBy.counted (after := fresh 3474) (counter := 28) (bound := 13) sound memory₁ rfl rfl
    again₂_ran exit₂_ran queriesAgain_ran queriesExit_ran queriesAgain_same queriesExit_same again₂_ends
    queriesAgain_ends rfl exit₂_ends queriesExit_ends counts₂ again₂_test exit₂_test obligations.again₂ obligations.exit₂
  exact run₁.trans (loop₂.trans (ReachesBy.of_run sound memory₃ leave_ran rfl obligations.leave))

end AMDGPU.Symbolic.Replay.Loops950
