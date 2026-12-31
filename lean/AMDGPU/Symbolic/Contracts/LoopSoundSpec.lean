import AMDGPU.Symbolic.Meaning.Recurrences
import AMDGPU.Symbolic.Meaning.Steps
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
Expected behaviour of loops with any number of passes, of a loop inside a loop, and of values that follow a
recurrence.
-/

namespace AMDGPU.Symbolic.Contracts

/-- Passes that each lead from the head to the head compose, for any number of them. -/
def LoopExpected : Prop := ∀ (Group : Type) (waves : Nat) (P : Plan Group waves) (program : Program)
    (access : Access) (g : Group) (i : Fin waves)
    (head : SymPoint) (env : Nat → Env) (ops : Nat → List (Nat × Pending)) (n : Nat),
  (∀ k < n, Reaches P program access g i head (env k) (ops k) head (env (k + 1))) →
    Reaches P program access g i head (env 0) ((List.range n).flatMap ops) head (env n)

/-- A loop in the body of a loop. The number of inner passes may depend on the outer pass. -/
def NestedLoopExpected : Prop := ∀ (Group : Type) (waves : Nat) (P : Plan Group waves) (program : Program)
    (access : Access) (g : Group) (i : Fin waves)
    (outer innerHead : SymPoint) (env : Nat → Env) (inner : Nat → Nat → Env) (n : Nat) (m : Nat → Nat)
    (before after : Nat → List (Nat × Pending)) (within : Nat → Nat → List (Nat × Pending)),
  (∀ k < n, Reaches P program access g i outer (env k) (before k) innerHead (inner k 0)) →
  (∀ k < n, ∀ j < m k, Reaches P program access g i innerHead (inner k j) (within k j) innerHead
    (inner k (j + 1))) →
  (∀ k < n, Reaches P program access g i innerHead (inner k (m k)) (after k) outer (env (k + 1))) →
    Reaches P program access g i outer (env 0)
      ((List.range n).flatMap fun k => before k ++ ((List.range (m k)).flatMap (within k) ++ after k))
      outer (env n)

/-- A loop with any exit test and any number of passes, from one run of a pass that returns and one of
the pass that leaves. The decided branches are among the events, so the hypotheses say that the test
succeeds in the first `n` passes and fails in the next. The first pass may start with other operations
outstanding than later passes. -/
def TestedLoopExpected : Prop := ∀ (Group : Type) (waves : Nat) (P : Plan Group waves) (program : Program)
    (access : Access) (g : Group) (i : Fin waves)
    (env : Env) (code : Code) (stops readbacks : List Nat) (steps pc : Nat) (pathAgain pathExit : List Bool)
    (entry next : SymPoint) (again exit firstAgain firstExit : SymPoint × List Event) (n : Nat),
  code.Of program → env.Matches P g → entry.finished = false →
  run code stops steps pathAgain { regs := .launch [], pc } readbacks = .ok again →
  run code stops steps pathExit { regs := .launch [], pc } readbacks = .ok exit →
  run code stops steps pathAgain entry readbacks = .ok firstAgain →
  run code stops steps pathExit entry readbacks = .ok firstExit →
  Reaches.SameRun firstAgain again → Reaches.SameRun firstExit exit →
  again.1.continuesAt { regs := .launch [], pc } = true →
  firstAgain.1.continuesAt { regs := .launch [], pc } = true →
  next.regs = .launch [] → exit.1.continuesAt next = true → firstExit.1.continuesAt next = true →
  (∀ k < n, ∀ event ∈ again.2,
    event.Holds P access g i (again.1.iterate env k) again.1.regs.graph) →
  (∀ event ∈ exit.2, event.Holds P access g i (again.1.iterate env n) exit.1.regs.graph) →
  Reaches P program access g i entry env
    ((List.range n).flatMap (fun k =>
        operations (again.1.iterate env k) again.1.regs.graph again.2) ++
      operations (again.1.iterate env n) exit.1.regs.graph exit.2)
    next (exit.1.after (again.1.iterate env n))

/-- A loop that continues while its incremented counter differs from its bound. One run for a pass that
returns and one for the pass that leaves stand for every pass. The number of passes follows from the
registers at the head, for all their values, so the exit is proved and only the events other than the
loop test are left. The first pass may start with other operations outstanding than later passes. -/
def CountedLoopExpected : Prop := ∀ (Group : Type) (waves : Nat) (P : Plan Group waves) (program : Program)
    (access : Access) (g : Group) (i : Fin waves)
    (env : Env) (code : Code) (stops readbacks : List Nat) (steps pc : Nat) (entry next : SymPoint)
    (again exit firstAgain firstExit : SymPoint × List Event) (counter bound : SReg),
  code.Of program → env.Matches P g → entry.regs = .launch [] → entry.finished = false →
  run code stops steps [true] { regs := .launch [], pc } readbacks = .ok again →
  run code stops steps [false] { regs := .launch [], pc } readbacks = .ok exit →
  run code stops steps [true] entry readbacks = .ok firstAgain →
  run code stops steps [false] entry readbacks = .ok firstExit →
  Reaches.SameRun firstAgain again → Reaches.SameRun firstExit exit →
  again.1.continuesAt { regs := .launch [], pc } = true →
  firstAgain.1.continuesAt { regs := .launch [], pc } = true →
  next.regs = .launch [] → exit.1.continuesAt next = true → firstExit.1.continuesAt next = true →
  again.1.counts counter bound = true →
  decidedBy again.1.regs.graph counter bound true again.2 = true →
  decidedBy exit.1.regs.graph counter bound false exit.2 = true →
  let passes := (env.regs.sgpr bound - env.regs.sgpr counter - 1).toNat
  (∀ k < passes, ∀ event ∈ again.2, event.isDecision = false →
    event.Holds P access g i (again.1.iterate env k) again.1.regs.graph) →
  (∀ event ∈ exit.2, event.isDecision = false →
    event.Holds P access g i (again.1.iterate env passes) exit.1.regs.graph) →
  Reaches P program access g i entry env
    ((List.range passes).flatMap (fun k =>
        operations (again.1.iterate env k) again.1.regs.graph again.2) ++
      operations (again.1.iterate env passes) exit.1.regs.graph exit.2)
    next (exit.1.after (again.1.iterate env passes))

/-- The counter after `k` passes. -/
def CounterExpected : Prop := ∀ (last : SymPoint) (counter bound : SReg) (env : Env) (k : Nat),
  last.regs.graph.Wf → last.counts counter bound = true →
    (last.iterate env k).regs.sgpr counter = env.regs.sgpr counter + BitVec.ofNat 32 k ∧
      (last.iterate env k).regs.sgpr bound = env.regs.sgpr bound

open Recurrence

/-- `f (k + 1) = a k * f k + b k` has the closed form of the semiring, up to any horizon. -/
def ClosedFormExpected : Prop := ∀ (α : Type) (S : SemiringLaw α) (a b f : ℕ → α) (N : ℕ),
  (∀ k < N, f (k + 1) = S.add (S.mul (a k) (f k)) (b k)) →
    ∀ k ≤ N, f k = semiringForm S a b (f 0) k

/-- The same without a factor, for an operation that need not commute. -/
def AccumulatorExpected : Prop := ∀ (α : Type) (O : AssocOpLaw α) (b f : ℕ → α) (N : ℕ),
  (∀ k < N, f (k + 1) = O.add (f k) (b k)) → ∀ k ≤ N, f k = O.add (f 0) (sumUp O.add O.zero b k)

/-- An update under a condition is an update with a zero term. -/
def GuardedStepExpected : Prop := ∀ (α : Type) (S : SemiringLaw α) (p : Prop) [Decidable p] (a b x : α),
  (if p then S.add (S.mul a x) b else S.mul a x) = S.add (S.mul a x) (if p then b else S.zero)

/-- Two updates in one pass are one update. -/
def ComposedStepExpected : Prop := ∀ (α : Type) (S : SemiringLaw α) (a₁ b₁ a₂ b₂ x : α),
  S.add (S.mul a₂ (S.add (S.mul a₁ x) b₁)) b₂ = S.add (S.mul (S.mul a₂ a₁) x) (S.add (S.mul a₂ b₁) b₂)

/-- When the first pass differs from the others, the closed form starts at the value after it. -/
def FirstPassExpected : Prop := ∀ (α : Type) (S : SemiringLaw α) (a b f : ℕ → α) (N : ℕ),
  (∀ k, 1 ≤ k → k < N → f (k + 1) = S.add (S.mul (a k) (f k)) (b k)) →
    ∀ k, 1 ≤ k → k ≤ N →
      f k = semiringForm S (fun j => a (j + 1)) (fun j => b (j + 1)) (f 1) (k - 1)

/-- A cell that some passes write holds its initial value until the first write and afterwards the value
of the latest one. -/
def LastWriteExpected : Prop := ∀ (V : Type) (b f : ℕ → Option V) (N : ℕ),
  (∀ k < N, f (k + 1) = (b k).orElse fun _ => f k) →
    (∀ k ≤ N, (∀ j < k, b j = none) → f k = f 0) ∧
    ∀ k ≤ N, ∀ j < k, ∀ v, b j = some v → (∀ l, j < l → l < k → b l = none) → f k = some v

/-- Several values, each with coefficients from earlier ones, have closed forms in that order. -/
def StratifiedExpected : Prop := ∀ (r : ℕ) (sys : AcyclicSystem r) (N : ℕ), sys.HorizonLocal N →
  ∀ st : ∀ i : Fin r, ℕ → sys.α i, (∀ i, st i 0 = sys.init i) →
    (∀ i k, k < N → st i (k + 1) = (sys.S i).add
      ((sys.S i).mul (sys.a_fn i (fun j _ => st j) k) (st i k)) (sys.b_fn i (fun j _ => st j) k)) →
      ∀ i, ∀ k ≤ N, st i k = sys.closed i k

/-- Online softmax: the running sum, rescaled at every change of the running maximum, is the sum at the
last maximum. -/
def OnlineSoftmaxExpected : Prop := ∀ (m : ℕ → ℝ) (block : ℕ → ℝ → ℝ) (d : ℕ → ℝ) (N : ℕ),
  (∀ j x y, block j x * Real.exp (x - y) = block j y) → d 0 = 0 →
    (∀ k < N, d (k + 1) = Real.exp (m k - m (k + 1)) * d k + block k (m (k + 1))) →
      ∀ k ≤ N, d k = sumUp (· + ·) 0 (fun j => block j (m k)) k

/-- The factors of the rescaling telescope. -/
def RescalingExpected : Prop := ∀ S : SemiringLaw ℝ, S.add = (· + ·) → S.mul = (· * ·) →
  ∀ (m : ℕ → ℝ) (lo hi : ℕ), lo ≤ hi →
    prodDown S (fun i => Real.exp (m i - m (i + 1))) lo hi = Real.exp (m lo - m hi)

/-- A counter in a ring of `S` stages. -/
def RingCounterExpected : Prop := ∀ (S : ℕ) (_ : 0 < S) (step : ℕ) (s : ℕ → Fin S),
  (∀ k, (s (k + 1)).val = ((s k).val + step) % S) → ∀ k, (s k).val = ((s 0).val + k * step) % S

/-- The phase bit that flips each time such a counter wraps. -/
def RingPhaseExpected : Prop := ∀ (S : ℕ) (_ : 0 < S) (step : ℕ) (s : ℕ → Fin S) (phase : ℕ → Bool),
  (∀ k, (s (k + 1)).val = ((s k).val + step) % S) →
    (∀ k, phase (k + 1) = xor (phase k) (decide ((((s k).val + step) / S) % 2 = 1))) →
      ∀ k, phase k = xor (phase 0) (decide ((((s 0).val + k * step) / S) % 2 = 1))

/-- The parity that flips in every second pass, as in the barrier of `append_kv`. -/
def AlternatingPhaseExpected : Prop := ∀ phase : ℕ → Bool,
  (∀ k, phase (k + 1) = xor (phase k) (decide (k % 2 = 1))) →
    ∀ k, phase k = xor (phase 0) (decide (k / 2 % 2 = 1))

/-- The structures that occur in kernels satisfy the laws: sums of products over ℝ and ℤ, running maxima
and minima, parity, reductions of conditions, and counters modulo `S`. -/
def SemiringsExpected : Prop :=
  (∃ S : SemiringLaw ℝ, S.add = (· + ·) ∧ S.mul = (· * ·)) ∧
  (∃ S : SemiringLaw ℤ, S.add = (· + ·) ∧ S.mul = (· * ·)) ∧
  (∃ S : SemiringLaw (WithBot ℝ), S.add = max ∧ S.mul = (· + ·)) ∧
  (∃ S : SemiringLaw (WithTop ℝ), S.add = min ∧ S.mul = (· + ·)) ∧
  (∃ S : SemiringLaw Bool, S.add = xor ∧ S.mul = (· && ·)) ∧
  (∃ S : SemiringLaw Bool, S.add = (· || ·) ∧ S.mul = (· && ·)) ∧
  (∃ S : SemiringLaw Bool, S.add = (· && ·) ∧ S.mul = (· || ·)) ∧
  ∀ n : ℕ, 0 < n → ∃ S : SemiringLaw (Fin n),
    (∀ x y, (S.add x y).val = (x.val + y.val) % n) ∧ ∀ x y, (S.mul x y).val = (x.val * y.val) % n

/-- Values that the passes of a loop observe and that follow such a system end with their closed forms. -/
def LoopClosedFormExpected : Prop := ∀ (Group : Type) (waves : Nat) (P : Plan Group waves) (program : Program)
    (access : Access) (g : Group) (i : Fin waves)
    (head : SymPoint) (env : Nat → Env) (ops : Nat → List (Nat × Pending)) (n r : Nat)
    (system : AcyclicSystem r) (observe : ∀ j : Fin r, Env → system.α j),
  (∀ k < n, Reaches P program access g i head (env k) (ops k) head (env (k + 1))) →
  system.HorizonLocal n → (∀ j, observe j (env 0) = system.init j) →
  (∀ j k, k < n → observe j (env (k + 1)) = (system.S j).add
    ((system.S j).mul (system.a_fn j (fun l _ m => observe l (env m)) k) (observe j (env k)))
    (system.b_fn j (fun l _ m => observe l (env m)) k)) →
  Reaches P program access g i head (env 0) ((List.range n).flatMap ops) head (env n) ∧
    ∀ j, observe j (env n) = system.closed j n

end AMDGPU.Symbolic.Contracts
