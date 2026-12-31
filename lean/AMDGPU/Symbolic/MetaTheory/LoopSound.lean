import AMDGPU.Symbolic.MetaTheory.RunSound
import AMDGPU.Symbolic.MetaTheory.Recurrence

/-!
Loops with any number of iterations. One symbolic run from the loop head to the loop head stands for
every iteration. The registers at the head are the symbols of the run, so `SymPoint.iterate` gives
the environment of iteration `k` by recursion, and closed forms follow by induction on `k`. A loop
body may itself be composed from runs and inner loops, because `Reaches` composes.
-/

namespace AMDGPU.Symbolic

variable {Group : Type} {waves : Nat} {P : Plan Group waves} {program : Program} {access : Access}
  {g : Group} {i : Fin waves}

/-- The environment at the loop head after `k` iterations that each end in `last`. -/
def SymPoint.iterate (last : SymPoint) (env : Env) : Nat → Env
  | 0 => env
  | k + 1 => last.after (last.iterate env k)

theorem Env.Matches.iterate {env : Env} (h : env.Matches P g) (last : SymPoint) :
    ∀ k, (last.iterate env k).Matches P g
  | 0 => h
  | k + 1 => (h.iterate last k).after last

theorem SymPoint.iterate_start (last : SymPoint) (env : Env) (k : Nat) :
    (last.iterate env k).start = env.start + k * last.interval := by
  induction k with
  | zero => simp [iterate]
  | succ k ih => simp only [iterate, after, ih, Nat.succ_mul, Nat.add_assoc]

namespace Reaches

/-- A loop of `n` iterations, for every `n`. -/
theorem loop {head : SymPoint} {env : Nat → Env} {ops : Nat → List (Nat × Pending)} (n : Nat)
    (body : ∀ k < n, Reaches P program access g i head (env k) (ops k) head (env (k + 1))) :
    Reaches P program access g i head (env 0) ((List.range n).flatMap ops) head (env n) := by
  induction n with
  | zero => exact refl head (env 0)
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append]
    simpa using (ih fun k lt => body k (by omega)).trans (body n (by omega))

/-- A loop whose body is one symbolic run. -/
theorem loop_run {env : Env} {code : Code} (of : code.Of program) (memory : env.Matches P g)
    {stops readbacks : List Nat} {steps : Nat} {decisions : List Bool} {head last : SymPoint}
    {events : List Event} (ran : run code stops steps decisions head readbacks = .ok (last, events))
    (active : head.finished = false) (ok : last.continuesAt head = true) (n : Nat)
    (known : ∀ k < n, head.regs.Describes (last.iterate env (k + 1))
      (last.iterate env (k + 1)).regs)
    (holds : ∀ k < n, ∀ event ∈ events,
      event.Holds P access g i (last.iterate env k) last.regs.graph) :
    Reaches P program access g i head env
      ((List.range n).flatMap fun k => operations (last.iterate env k) last.regs.graph events) head
      (last.iterate env n) :=
  loop (env := last.iterate env) n fun k lt =>
    segment of (memory.iterate last k) ran active (holds k lt) ok (known k lt)

/-- A loop whose number of iterations is only known to be finite: an invariant holds at the head and
a measure decreases until the exit condition holds. -/
theorem loop_until {head : SymPoint} (invariant exit : Env → Prop) (measure : Env → Nat)
    (body : ∀ env, invariant env → ¬exit env → ∃ env' ops,
      Reaches P program access g i head env ops head env' ∧ invariant env' ∧
        measure env' < measure env) :
    ∀ env, invariant env → ∃ env' ops,
      Reaches P program access g i head env ops head env' ∧ invariant env' ∧ exit env' := by
  intro env
  induction size : measure env using Nat.strongRecOn generalizing env with
  | ind size ih =>
    intro holds
    by_cases stop : exit env
    · exact ⟨env, [], refl head env, holds, stop⟩
    · obtain ⟨env', ops, first, holds', less⟩ := body env holds stop
      obtain ⟨env'', rest, others, final⟩ := ih _ (size ▸ less) env' rfl holds'
      exact ⟨env'', ops ++ rest, first.trans others, final⟩

/-- A loop whose observed values follow an acyclic system of recurrences ends with their closed
forms. -/
theorem loop_closed {head : SymPoint} {env : Nat → Env} {ops : Nat → List (Nat × Pending)} (n : Nat)
    (body : ∀ k < n, Reaches P program access g i head (env k) (ops k) head (env (k + 1)))
    {r : Nat} (system : Recurrence.AcyclicSystem r) (local_ : system.HorizonLocal n)
    (observe : ∀ j : Fin r, Env → system.α j)
    (initial : ∀ j, observe j (env 0) = system.init j)
    (step : ∀ j k, k < n → observe j (env (k + 1)) = (system.S j).add
      ((system.S j).mul (system.a_fn j (fun l _ m => observe l (env m)) k) (observe j (env k)))
      (system.b_fn j (fun l _ m => observe l (env m)) k)) :
    Reaches P program access g i head (env 0) ((List.range n).flatMap ops) head (env n) ∧
      ∀ j, ∀ k ≤ n, observe j (env k) = system.closed j k :=
  ⟨loop n body, fun j k le =>
    system.stratified_dag_sound n local_ (fun l m => observe l (env m)) initial step j k le⟩

end Reaches

end AMDGPU.Symbolic
