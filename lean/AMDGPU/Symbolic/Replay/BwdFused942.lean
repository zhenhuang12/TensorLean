import AMDGPU.Symbolic.MetaTheory.LoopSound
import AMDGPU.Symbolic.MetaTheory.GridSoundVal
import AMDGPU.Symbolic.Replay.Code.BwdFused942

/-!
The captured `bwd_kernel_fused_noncausal` kernel of gfx942 from its first instruction to `s_endpgm`, with
both of its loops for any number of passes.

The runs cover the waves that take the branches listed in `enter` and `between`. Which waves these are,
and the memory accesses, remain as events. This is no certificate of the kernel.
-/

namespace AMDGPU.Symbolic.Replay.Loops942

open BwdFused942 (entries code code_eq)

set_option maxRecDepth 1000000

/-- Every register is a symbol, `EXEC` included. -/
def fresh (pc : Nat) : SymPoint := { regs := .launch [], pc }

evaluate_def enter := run code [893] 10000 [false, false, false] (fresh 64)
evaluate_def again₁ := run code [893, 2666] 10000 [true] (fresh 893)
evaluate_def exit₁ := run code [893, 2666] 10000 [false] (fresh 893)
evaluate_def entry₁ := (.ok { enter.1 with
    regs := .launch [], interval := 0, lgkm := enter.1.lgkm.map (·.forget) } : Except Unit SymPoint)
evaluate_def firstAgain₁ := run code [893, 2666] 10000 [true] entry₁
evaluate_def firstExit₁ := run code [893, 2666] 10000 [false] entry₁
evaluate_def between := run code [3830] 10000 [false, false, false] (fresh 2666)
evaluate_def again₂ := run code [3830, 4750] 10000 [true] (fresh 3830)
evaluate_def exit₂ := run code [3830, 4750] 10000 [false] (fresh 3830)
evaluate_def entry₂ := (.ok { between.1 with
    regs := .launch [], interval := 0, lgkm := between.1.lgkm.map (·.forget) } : Except Unit SymPoint)
evaluate_def firstAgain₂ := run code [3830, 4750] 10000 [true] entry₂
evaluate_def firstExit₂ := run code [3830, 4750] 10000 [false] entry₂
evaluate_def leave := run code [] 10000 [] (fresh 4750)

theorem enter_ran : run code [893] 10000 [false, false, false] (fresh 64) = .ok enter := by kernel_rfl
theorem again₁_ran : run code [893, 2666] 10000 [true] (fresh 893) = .ok again₁ := by kernel_rfl
theorem exit₁_ran : run code [893, 2666] 10000 [false] (fresh 893) = .ok exit₁ := by kernel_rfl
theorem firstAgain₁_ran : run code [893, 2666] 10000 [true] entry₁ = .ok firstAgain₁ := by
  kernel_rfl
theorem firstExit₁_ran : run code [893, 2666] 10000 [false] entry₁ = .ok firstExit₁ := by
  kernel_rfl
theorem firstAgain₁_same : Reaches.SameRun firstAgain₁ again₁ :=
  ⟨by kernel_rfl, by kernel_rfl, by kernel_rfl⟩
theorem firstExit₁_same : Reaches.SameRun firstExit₁ exit₁ :=
  ⟨by kernel_rfl, by kernel_rfl, by kernel_rfl⟩
theorem between_ran : run code [3830] 10000 [false, false, false] (fresh 2666) = .ok between := by
  kernel_rfl
theorem again₂_ran : run code [3830, 4750] 10000 [true] (fresh 3830) = .ok again₂ := by kernel_rfl
theorem exit₂_ran : run code [3830, 4750] 10000 [false] (fresh 3830) = .ok exit₂ := by kernel_rfl
theorem firstAgain₂_ran : run code [3830, 4750] 10000 [true] entry₂ = .ok firstAgain₂ := by
  kernel_rfl
theorem firstExit₂_ran : run code [3830, 4750] 10000 [false] entry₂ = .ok firstExit₂ := by
  kernel_rfl
theorem firstAgain₂_same : Reaches.SameRun firstAgain₂ again₂ :=
  ⟨by kernel_rfl, by kernel_rfl, by kernel_rfl⟩
theorem firstExit₂_same : Reaches.SameRun firstExit₂ exit₂ :=
  ⟨by kernel_rfl, by kernel_rfl, by kernel_rfl⟩
theorem leave_ran : run code [] 10000 [] (fresh 4750) = .ok leave := by kernel_rfl

theorem finished : leave.1.finished = true := by kernel_rfl

theorem enter_ends :
    enter.1.continuesAt entry₁ = true := by kernel_rfl
theorem again₁_ends :
    again₁.1.continuesAt (fresh 893) = true := by kernel_rfl
theorem counts₁ :
    again₁.1.counts 99 9 = true := by kernel_rfl
theorem again₁_test :
    decidedBy again₁.1.regs.graph 99 9 true again₁.2 = true := by kernel_rfl
theorem exit₁_test :
    decidedBy exit₁.1.regs.graph 99 9 false exit₁.2 = true := by kernel_rfl
theorem exit₁_ends :
    exit₁.1.continuesAt (fresh 2666) = true := by kernel_rfl
theorem firstAgain₁_ends :
    firstAgain₁.1.continuesAt (fresh 893) = true := by kernel_rfl
theorem firstExit₁_ends :
    firstExit₁.1.continuesAt (fresh 2666) = true := by kernel_rfl
theorem again₂_ends :
    again₂.1.continuesAt (fresh 3830) = true := by kernel_rfl
theorem counts₂ :
    again₂.1.counts 29 25 = true := by kernel_rfl
theorem again₂_test :
    decidedBy again₂.1.regs.graph 29 25 true again₂.2 = true := by kernel_rfl
theorem exit₂_test :
    decidedBy exit₂.1.regs.graph 29 25 false exit₂.2 = true := by kernel_rfl
theorem exit₂_ends :
    exit₂.1.continuesAt (fresh 4750) = true := by kernel_rfl
theorem firstAgain₂_ends :
    firstAgain₂.1.continuesAt (fresh 3830) = true := by kernel_rfl
theorem firstExit₂_ends :
    firstExit₂.1.continuesAt (fresh 4750) = true := by kernel_rfl
theorem between_ends :
    between.1.continuesAt entry₂ = true := by kernel_rfl

/-- The environments at the points between the runs. Registers are symbols again at each of them. -/
def head₁ (env : Env) : Env := enter.1.after env
def last₁ (env : Env) : Env := again₁.1.iterate (head₁ env) (trips (head₁ env) 99 9)
def middle (env : Env) : Env := exit₁.1.after (last₁ env)
def head₂ (env : Env) : Env := between.1.after (middle env)
def last₂ (env : Env) : Env := again₂.1.iterate (head₂ env) (trips (head₂ env) 29 25)
def final (env : Env) : Env := exit₂.1.after (last₂ env)

/-- What the runs leave to prove. The tests of both loops are proved. -/
structure Obligations {Group : Type} {waves : Nat} (P : Plan Group waves) (access : Access) (g : Group)
    (i : Fin waves) (env : Env) : Prop where
  enter : ∀ event ∈ enter.2, event.Holds P access g i env enter.1.regs.graph
  again₁ : ∀ k < trips (head₁ env) 99 9, ∀ event ∈ again₁.2, event.isDecision = false →
    event.Holds P access g i (again₁.1.iterate (head₁ env) k) again₁.1.regs.graph
  exit₁ : ∀ event ∈ exit₁.2, event.isDecision = false →
    event.Holds P access g i (last₁ env) exit₁.1.regs.graph
  between : ∀ event ∈ between.2, event.Holds P access g i (middle env) between.1.regs.graph
  again₂ : ∀ k < trips (head₂ env) 29 25, ∀ event ∈ again₂.2, event.isDecision = false →
    event.Holds P access g i (again₂.1.iterate (head₂ env) k) again₂.1.regs.graph
  exit₂ : ∀ event ∈ exit₂.2, event.isDecision = false →
    event.Holds P access g i (last₂ env) exit₂.1.regs.graph
  leave : ∀ event ∈ leave.2, event.Holds P access g i (final env) leave.1.regs.graph

/-- The memory operations of a wave, for any number of passes through each loop. -/
def issued (env : Env) : List (Nat × Pending) :=
  operations env enter.1.regs.graph enter.2 ++
  ((((List.range (trips (head₁ env) 99 9)).flatMap fun k =>
      operations (again₁.1.iterate (head₁ env) k) again₁.1.regs.graph again₁.2) ++
    operations (last₁ env) exit₁.1.regs.graph exit₁.2) ++
  (operations (middle env) between.1.regs.graph between.2 ++
  ((((List.range (trips (head₂ env) 29 25)).flatMap fun k =>
      operations (again₂.1.iterate (head₂ env) k) again₂.1.regs.graph again₂.2) ++
    operations (last₂ env) exit₂.1.regs.graph exit₂.2) ++
  operations (final env) leave.1.regs.graph leave.2)))

/-- A wave that starts at the first instruction reaches the program end. -/
theorem wave {Group : Type} {waves : Nat} {P : Plan Group waves} {access : Access} {g : Group}
    {i : Fin waves} {env : Env} (memory : env.Matches P g) (holds : Obligations P access g i env) :
    Reaches P (Decode.program entries) access g i (fresh 64) env (issued env) leave.1 (final env) := by
  have of : code.Of (Decode.program entries) := code_eq ▸ Code.of_entries entries
  have memory₁ : (head₁ env).Matches P g := memory.after _
  have memory₂ : (last₁ env).Matches P g := memory₁.iterate _ _
  have memory₃ : (middle env).Matches P g := memory₂.after _
  have memory₄ : (head₂ env).Matches P g := memory₃.after _
  have memory₅ : (last₂ env).Matches P g := memory₄.iterate _ _
  have memory₆ : (final env).Matches P g := memory₅.after _
  have run₁ := Reaches.segment (head := entry₁) of memory enter_ran rfl holds.enter
    enter_ends (launch_values _)
  have loop₁ := Reaches.counted (next := fresh 2666) (counter := 99) (bound := 9) of
    memory₁ rfl rfl again₁_ran exit₁_ran firstAgain₁_ran firstExit₁_ran firstAgain₁_same
    firstExit₁_same again₁_ends firstAgain₁_ends rfl exit₁_ends firstExit₁_ends counts₁
    again₁_test exit₁_test holds.again₁ holds.exit₁
  have run₂ := Reaches.segment (head := entry₂) of memory₃ between_ran rfl holds.between
    between_ends (launch_values _)
  have loop₂ := Reaches.counted (next := fresh 4750) (counter := 29) (bound := 25) of
    memory₄ rfl rfl again₂_ran exit₂_ran firstAgain₂_ran firstExit₂_ran firstAgain₂_same
    firstExit₂_same again₂_ends firstAgain₂_ends rfl exit₂_ends firstExit₂_ends counts₂
    again₂_test exit₂_test holds.again₂ holds.exit₂
  have run₃ := Reaches.of_run of memory₆ leave_ran rfl holds.leave
  exact run₁.trans (loop₁.trans (run₂.trans (loop₂.trans run₃)))

/-- One wave for every wave of the grid gives the correctness of the grid, in every interleaving. -/
theorem grid {Group : Type} [Fintype Group] [DecidableEq Group] {waves : Nat} {P : Plan Group waves}
    {access : Access} {machine : Machine Group waves} {barriers : Group → Nat}
    (launch : Launched P machine 64 [])
    (holds : ∀ g i, Machine.Runs machine g i → Obligations P access g i (launchEnv P machine g i))
    (within : ∀ g i, Machine.Runs machine g i →
      (final (launchEnv P machine g i)).start + leave.1.interval ≤ barriers g)
    (covered : Covered P (issuedByWave P machine issued) barriers) :
    ∃ bound, machine.Correct (Decode.program entries) access P.globalEnd bound :=
  grid_of_waves launch finished (fun g i runs => wave ⟨rfl, rfl, rfl⟩ (holds g i runs)) within covered

end AMDGPU.Symbolic.Replay.Loops942
