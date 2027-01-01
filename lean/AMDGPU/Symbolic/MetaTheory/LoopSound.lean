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

theorem Env.Matches.iterate {env : Env} (h : env.Matches P g) (last : SymPoint) :
    ∀ k, (last.iterate env k).Matches P g
  | 0 => h
  | k + 1 => (h.iterate last k).after last

theorem SymPoint.iterate_start (last : SymPoint) (env : Env) (k : Nat) :
    (last.iterate env k).start = env.start + k * last.interval := by
  induction k with
  | zero => simp [iterate]
  | succ k ih => simp only [iterate, after, ih, Nat.succ_mul, Nat.add_assoc]

/-- The graph at the end of a run is well formed. -/
theorem run_wf {code : Code} {stops readbacks : List Nat} {steps : Nat} {decisions : List Bool} {p last : SymPoint}
    {events : List Event} {env : Env} {x : Point} (start : p.Describes env x) (active : p.finished = false)
    (ran : run code stops steps decisions p readbacks = .ok (last, events)) : last.regs.graph.Wf :=
  let plan : Plan Unit 1 := ⟨env.global, env.final, fun _ => env.lds, fun _ => none, fun _ _ _ => none, fun _ => none⟩
  (run_le (P := plan) (program := fun pc => (code.get pc).join) (g := ())
    { ldsBytes := 0, readable := fun _ => True, writable := fun _ => True } 0 (fun _ _ found => by dsimp only; rw [found]; rfl) ⟨rfl, rfl, rfl⟩ steps start active ran).2.2.choose_spec.regs.wf

theorem RunsBy.iterate {code : Code} {next : Point → Point → Prop} {holds : Env → Graph → Event → Prop}
    {fits : Env → Prop} (sound : RunsBy code next holds fits) (last : SymPoint) {env : Env} :
    ∀ k, fits env → fits (last.iterate env k)
  | 0, memory => memory
  | k + 1, memory => sound.after last (sound.iterate last k memory)

section Counter

open Term

theorem iterate_counter {last : SymPoint} (wf : last.regs.graph.Wf) {counter bound : SReg}
    (counts : last.counts counter bound = true) (env : Env) (k : Nat) :
    (last.iterate env k).regs.sgpr counter = env.regs.sgpr counter + BitVec.ofNat 32 k ∧
      (last.iterate env k).regs.sgpr bound = env.regs.sgpr bound := by
  simp only [SymPoint.counts, Bool.and_eq_true] at counts
  induction k with
  | zero => simp [SymPoint.iterate]
  | succ k ih =>
    simp only [SymPoint.iterate, SymPoint.after, SymRegs.values]
    constructor
    · have step := counts.1
      split at step
      · rename_i id found
        rw [← Graph.eval_term _ wf 2 id, beq_iff_eq.mp step]
        simp only [increment, Term.eval, Op.eval, LaneOp.eval, BinOp.eval, List.map, ih.1]
        rw [BitVec.add_assoc]
        congr 1
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add]
      · cases step
    · have step := counts.2
      split at step
      · rename_i id found
        rw [← Graph.eval_term _ wf 1 id, beq_iff_eq.mp step]
        exact ih.2
      · rename_i found
        exact ih.2

theorem countTest_value {env : Env} {G : Graph} (wf : G.Wf) {counter bound : SReg} {condition : Id}
    (is : G.term 3 condition = countTest counter bound) : (G.value env condition 0 != 0) =
      (env.regs.sgpr counter + 1 != env.regs.sgpr bound) := by
  rw [← Graph.eval_term _ wf 3 condition, is]
  simp only [countTest, increment, Term.eval, Op.eval, LaneOp.eval, BinOp.eval, List.map,
    SCmp.eval, Simplify.flag_ne_zero]
  rfl

/-- The loop test holds in every pass before the last one, and fails in the last one. -/
theorem test_iff {last : SymPoint} (wf : last.regs.graph.Wf) {counter bound : SReg}
    (counts : last.counts counter bound = true) (env : Env) {k : Nat}
    (le : k ≤ trips env counter bound) : ((last.iterate env k).regs.sgpr counter + 1 !=
      (last.iterate env k).regs.sgpr bound) = decide (k < trips env counter bound) := by
  obtain ⟨count, fixed⟩ := iterate_counter wf counts env k
  rw [count, fixed, Bool.eq_iff_iff, bne_iff_ne, decide_eq_true_iff, ← not_iff_not, not_not]
  have small : trips env counter bound < 2 ^ 32 := BitVec.isLt _
  have same : env.regs.sgpr counter + BitVec.ofNat 32 k + 1 = env.regs.sgpr bound ↔
      BitVec.ofNat 32 k = env.regs.sgpr bound - env.regs.sgpr counter - 1 := by
    generalize BitVec.ofNat 32 k = passes
    constructor <;> intro eq <;> bv_omega
  rw [same, ← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  unfold trips at *
  omega

theorem RunsBy.decided_holds {code : Code} {next : Point → Point → Prop} {holds : Env → Graph → Event → Prop}
    {fits : Env → Prop} (sound : RunsBy code next holds fits) {env : Env} {G : Graph} (wf : G.Wf)
    {counter bound : SReg} {taken : Bool}
    {events : List Event} (by_ : decidedBy G counter bound taken events = true)
    (test : (env.regs.sgpr counter + 1 != env.regs.sgpr bound) = taken)
    (others : ∀ event ∈ events, event.isDecision = false → holds env G event) :
    ∀ event ∈ events, holds env G event := by
  intro event member
  cases event with
  | decided condition taken' =>
    have := List.all_eq_true.mp by_ _ member
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    obtain ⟨rfl, is⟩ := this
    exact sound.decided ((countTest_value wf is).trans test)
  | _ => exact others _ member rfl

end Counter

theorem launch_values (env : Env) : (SymRegs.launch []).Describes env env.regs :=
  launch_describes [] (by simp)

namespace ReachesBy

variable {next : Point → Point → Prop} {holds : Env → Graph → Event → Prop} {fits : Env → Prop}

/-- A loop of `n` iterations, for every `n`. -/
theorem loop {head : SymPoint} {env : Nat → Env} {ops : Nat → List (Nat × Pending)} (n : Nat)
    (body : ∀ k < n, ReachesBy next head (env k) (ops k) head (env (k + 1))) :
    ReachesBy next head (env 0) ((List.range n).flatMap ops) head (env n) := by
  induction n with
  | zero => exact refl head (env 0)
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append]
    simpa using (ih fun k lt => body k (by omega)).trans (body n (by omega))

/-- A loop whose first pass starts at `entry`, for example with loads outstanding that the first pass
waits for, and whose other passes start at `head`. -/
theorem loop_from {entry head : SymPoint} {env : Nat → Env} {ops : Nat → List (Nat × Pending)} (n : Nat)
    (first : ReachesBy next entry (env 0) (ops 0) head (env 1))
    (body : ∀ k, 0 < k → k < n + 1 → ReachesBy next head (env k) (ops k) head (env (k + 1))) :
    ReachesBy next entry (env 0) ((List.range (n + 1)).flatMap ops) head (env (n + 1)) := by
  induction n with
  | zero => simpa using first
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append]
    simpa using (ih fun k low high => body k low (by omega)).trans (body (n + 1) (by omega) (by omega))

/-- A loop with any exit test. `again` is a pass that returns to the head and `exit` a pass that leaves.
The first pass starts at `entry`, where other operations may be outstanding than at the head. The events
include the decided branches, so `holdsAgain` and `holdsExit` say that the test succeeds in the first `n`
passes and fails in the next one. -/
theorem tested {env : Env} {code : Code} (sound : RunsBy code next holds fits) (memory : fits env)
    {stops readbacks : List Nat} {steps pc : Nat} {pathAgain pathExit : List Bool} {entry after : SymPoint}
    {again exit firstAgain firstExit : SymPoint × List Event}
    (active : entry.finished = false)
    (ranAgain : run code stops steps pathAgain { regs := .launch [], pc } readbacks = .ok again)
    (ranExit : run code stops steps pathExit { regs := .launch [], pc } readbacks = .ok exit)
    (ranFirstAgain : run code stops steps pathAgain entry readbacks = .ok firstAgain)
    (ranFirstExit : run code stops steps pathExit entry readbacks = .ok firstExit)
    (sameAgain : Reaches.SameRun firstAgain again) (sameExit : Reaches.SameRun firstExit exit)
    (ok : again.1.continuesAt { regs := .launch [], pc } = true)
    (okFirst : firstAgain.1.continuesAt { regs := .launch [], pc } = true)
    (afterPlain : after.regs = .launch []) (leaves : exit.1.continuesAt after = true)
    (leavesFirst : firstExit.1.continuesAt after = true) (n : Nat)
    (holdsAgain : ∀ k < n, ∀ event ∈ again.2,
      holds (again.1.iterate env k) again.1.regs.graph event)
    (holdsExit : ∀ event ∈ exit.2,
      holds (again.1.iterate env n) exit.1.regs.graph event) :
    ReachesBy next entry env
      ((List.range n).flatMap (fun k =>
          operations (again.1.iterate env k) again.1.regs.graph again.2) ++
        operations (again.1.iterate env n) exit.1.regs.graph exit.2)
      after (exit.1.after (again.1.iterate env n)) := by
  obtain ⟨again, eventsAgain⟩ := again
  obtain ⟨exit, eventsExit⟩ := exit
  obtain ⟨firstAgain, _⟩ := firstAgain
  obtain ⟨firstExit, _⟩ := firstExit
  obtain ⟨regsAgain, intervalAgain, eventsSame⟩ := sameAgain
  obtain ⟨regsExit, intervalExit, eventsSame'⟩ := sameExit
  dsimp only at *
  subst eventsSame eventsSame'
  have sameAfter (env : Env) : firstAgain.after env = again.after env := by
    simp only [SymPoint.after, regsAgain, intervalAgain]
  have sameAfterExit (env : Env) : firstExit.after env = exit.after env := by
    simp only [SymPoint.after, regsExit, intervalExit]
  have plainNext (env : Env) : after.regs.Describes env env.regs := afterPlain ▸ launch_values env
  cases n with
  | zero =>
    have all := segment (head := after) sound memory ranFirstExit active (regsExit ▸ holdsExit) leavesFirst
      (plainNext _)
    rw [sameAfterExit, regsExit] at all
    simpa only [SymPoint.iterate, List.range_zero, List.flatMap_nil, List.nil_append] using all
  | succ n =>
    have first := segment (head := { regs := .launch [], pc }) sound memory ranFirstAgain active
      (regsAgain ▸ holdsAgain 0 (by omega)) okFirst (launch_values _)
    rw [sameAfter, regsAgain] at first
    have back := loop_from (env := again.iterate env)
      (ops := fun k => operations (again.iterate env k) again.regs.graph _) n first
      fun k _ lt => segment sound (sound.iterate again k memory) ranAgain rfl (holdsAgain k lt) ok (launch_values _)
    exact back.trans (segment (head := after) sound (sound.iterate again _ memory) ranExit rfl holdsExit leaves
      (plainNext _))

/-- A loop that ends with `s_cmp_lg_u32` of its counter and a conditional branch back. `again` is a pass
that returns to the head and `exit` a pass that leaves. The first pass starts at `entry`, where other
operations may be outstanding than at the head. The number of passes follows from the registers at the
head, whatever they are, so the exit needs no hypothesis. What is left to prove are the events of each
pass other than the loop test. -/
theorem counted {env : Env} {code : Code} (sound : RunsBy code next holds fits) (memory : fits env)
    {stops readbacks : List Nat} {steps pc : Nat} {entry after : SymPoint}
    {again exit firstAgain firstExit : SymPoint × List Event}
    (plain : entry.regs = .launch []) (active : entry.finished = false)
    (ranAgain : run code stops steps [true] { regs := .launch [], pc } readbacks = .ok again)
    (ranExit : run code stops steps [false] { regs := .launch [], pc } readbacks = .ok exit)
    (ranFirstAgain : run code stops steps [true] entry readbacks = .ok firstAgain)
    (ranFirstExit : run code stops steps [false] entry readbacks = .ok firstExit)
    (sameAgain : Reaches.SameRun firstAgain again) (sameExit : Reaches.SameRun firstExit exit)
    (ok : again.1.continuesAt { regs := .launch [], pc } = true)
    (okFirst : firstAgain.1.continuesAt { regs := .launch [], pc } = true)
    (afterPlain : after.regs = .launch []) (leaves : exit.1.continuesAt after = true)
    (leavesFirst : firstExit.1.continuesAt after = true) {counter bound : SReg}
    (counts : again.1.counts counter bound = true)
    (testAgain : decidedBy again.1.regs.graph counter bound true again.2 = true)
    (testExit : decidedBy exit.1.regs.graph counter bound false exit.2 = true)
    (holdsAgain : ∀ k < trips env counter bound, ∀ event ∈ again.2, event.isDecision = false →
      holds (again.1.iterate env k) again.1.regs.graph event)
    (holdsExit : ∀ event ∈ exit.2, event.isDecision = false →
      holds (again.1.iterate env (trips env counter bound)) exit.1.regs.graph event) :
    ReachesBy next entry env
      ((List.range (trips env counter bound)).flatMap (fun k =>
          operations (again.1.iterate env k) again.1.regs.graph again.2) ++
        operations (again.1.iterate env (trips env counter bound)) exit.1.regs.graph exit.2)
      after (exit.1.after (again.1.iterate env (trips env counter bound))) := by
  intro x start
  have wf : again.1.regs.graph.Wf := sameAgain.1 ▸ run_wf start active ranFirstAgain
  have wfExit : exit.1.regs.graph.Wf := sameExit.1 ▸ run_wf start active ranFirstExit
  exact tested sound memory active ranAgain ranExit ranFirstAgain ranFirstExit sameAgain sameExit ok okFirst
    afterPlain leaves leavesFirst (trips env counter bound)
    (fun k lt => sound.decided_holds wf testAgain
      ((test_iff wf counts env lt.le).trans (by simpa using lt)) (holdsAgain k lt))
    (sound.decided_holds wfExit testExit
      ((test_iff wf counts env (Nat.le_refl _)).trans (by simp)) holdsExit) x start

end ReachesBy

namespace Reaches

/-- A loop of `n` iterations, for every `n`. -/
theorem loop {head : SymPoint} {env : Nat → Env} {ops : Nat → List (Nat × Pending)} (n : Nat)
    (body : ∀ k < n, Reaches P program access g i head (env k) (ops k) head (env (k + 1))) :
    Reaches P program access g i head (env 0) ((List.range n).flatMap ops) head (env n) :=
  ReachesBy.loop n body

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

/-- A loop whose first pass starts at `entry`, for example with loads outstanding that the first pass
waits for, and whose other passes start at `head`. -/
theorem loop_from {entry head : SymPoint} {env : Nat → Env} {ops : Nat → List (Nat × Pending)} (n : Nat)
    (first : Reaches P program access g i entry (env 0) (ops 0) head (env 1))
    (body : ∀ k, 0 < k → k < n + 1 → Reaches P program access g i head (env k) (ops k) head (env (k + 1))) :
    Reaches P program access g i entry (env 0) ((List.range (n + 1)).flatMap ops) head (env (n + 1)) :=
  ReachesBy.loop_from n first body

/-- A loop with any exit test. `again` is a pass that returns to the head and `exit` a pass that leaves.
The first pass starts at `entry`, where other operations may be outstanding than at the head. The events
include the decided branches, so `holdsAgain` and `holdsExit` say that the test succeeds in the first `n`
passes and fails in the next one. -/
theorem tested {env : Env} {code : Code} (of : code.Of program) (memory : env.Matches P g)
    {stops readbacks : List Nat} {steps pc : Nat} {pathAgain pathExit : List Bool} {entry next : SymPoint}
    {again exit firstAgain firstExit : SymPoint × List Event}
    (active : entry.finished = false)
    (ranAgain : run code stops steps pathAgain { regs := .launch [], pc } readbacks = .ok again)
    (ranExit : run code stops steps pathExit { regs := .launch [], pc } readbacks = .ok exit)
    (ranFirstAgain : run code stops steps pathAgain entry readbacks = .ok firstAgain)
    (ranFirstExit : run code stops steps pathExit entry readbacks = .ok firstExit)
    (sameAgain : SameRun firstAgain again) (sameExit : SameRun firstExit exit)
    (ok : again.1.continuesAt { regs := .launch [], pc } = true)
    (okFirst : firstAgain.1.continuesAt { regs := .launch [], pc } = true)
    (nextPlain : next.regs = .launch []) (leaves : exit.1.continuesAt next = true)
    (leavesFirst : firstExit.1.continuesAt next = true) (n : Nat)
    (holdsAgain : ∀ k < n, ∀ event ∈ again.2,
      event.Holds P access g i (again.1.iterate env k) again.1.regs.graph)
    (holdsExit : ∀ event ∈ exit.2,
      event.Holds P access g i (again.1.iterate env n) exit.1.regs.graph) :
    Reaches P program access g i entry env
      ((List.range n).flatMap (fun k =>
          operations (again.1.iterate env k) again.1.regs.graph again.2) ++
        operations (again.1.iterate env n) exit.1.regs.graph exit.2)
      next (exit.1.after (again.1.iterate env n)) :=
  ReachesBy.tested (of.runs P access g i) memory active ranAgain ranExit ranFirstAgain ranFirstExit sameAgain sameExit
    ok okFirst nextPlain leaves leavesFirst n holdsAgain holdsExit

/-- A loop that ends with `s_cmp_lg_u32` of its counter and a conditional branch back. `again` is a pass
that returns to the head and `exit` a pass that leaves. The first pass starts at `entry`, where other
operations may be outstanding than at the head. The number of passes follows from the registers at the
head, whatever they are, so the exit needs no hypothesis. What is left to prove are the events of each
pass other than the loop test. -/
theorem counted {env : Env} {code : Code} (of : code.Of program) (memory : env.Matches P g)
    {stops readbacks : List Nat} {steps pc : Nat} {entry next : SymPoint}
    {again exit firstAgain firstExit : SymPoint × List Event}
    (plain : entry.regs = .launch []) (active : entry.finished = false)
    (ranAgain : run code stops steps [true] { regs := .launch [], pc } readbacks = .ok again)
    (ranExit : run code stops steps [false] { regs := .launch [], pc } readbacks = .ok exit)
    (ranFirstAgain : run code stops steps [true] entry readbacks = .ok firstAgain)
    (ranFirstExit : run code stops steps [false] entry readbacks = .ok firstExit)
    (sameAgain : SameRun firstAgain again) (sameExit : SameRun firstExit exit)
    (ok : again.1.continuesAt { regs := .launch [], pc } = true)
    (okFirst : firstAgain.1.continuesAt { regs := .launch [], pc } = true)
    (nextPlain : next.regs = .launch []) (leaves : exit.1.continuesAt next = true)
    (leavesFirst : firstExit.1.continuesAt next = true) {counter bound : SReg}
    (counts : again.1.counts counter bound = true)
    (testAgain : decidedBy again.1.regs.graph counter bound true again.2 = true)
    (testExit : decidedBy exit.1.regs.graph counter bound false exit.2 = true)
    (holdsAgain : ∀ k < trips env counter bound, ∀ event ∈ again.2, event.isDecision = false →
      event.Holds P access g i (again.1.iterate env k) again.1.regs.graph)
    (holdsExit : ∀ event ∈ exit.2, event.isDecision = false →
      event.Holds P access g i (again.1.iterate env (trips env counter bound)) exit.1.regs.graph) :
    Reaches P program access g i entry env
      ((List.range (trips env counter bound)).flatMap (fun k =>
          operations (again.1.iterate env k) again.1.regs.graph again.2) ++
        operations (again.1.iterate env (trips env counter bound)) exit.1.regs.graph exit.2)
      next (exit.1.after (again.1.iterate env (trips env counter bound))) :=
  ReachesBy.counted (of.runs P access g i) memory plain active ranAgain ranExit ranFirstAgain ranFirstExit sameAgain
    sameExit ok okFirst nextPlain leaves leavesFirst counts testAgain testExit holdsAgain holdsExit

/-- A loop in the body of a loop. Pass `k` of the outer loop enters the inner head, goes `inner k` times
around the inner loop and returns to the outer head. The inner count may depend on the pass. -/
theorem nested {outer innerHead innerEnd : SymPoint} {env : Nat → Env} {enter leave : Nat → Env}
    {before within after : Nat → List (Nat × Pending)} (n : Nat)
    (enters : ∀ k < n, Reaches P program access g i outer (env k) (before k) innerHead (enter k))
    (inner : ∀ k < n, Reaches P program access g i innerHead (enter k) (within k) innerEnd (leave k))
    (leaves : ∀ k < n, Reaches P program access g i innerEnd (leave k) (after k) outer (env (k + 1))) :
    Reaches P program access g i outer (env 0)
      ((List.range n).flatMap fun k => before k ++ (within k ++ after k)) outer (env n) :=
  loop n fun k lt => (enters k lt).trans ((inner k lt).trans (leaves k lt))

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
