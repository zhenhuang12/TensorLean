import AMDGPU.Semantics.Float32NaN
import AMDGPU.Semantics.Machine

/-!
Executions of the machine: what is proved about a launch, who takes each step, fair termination,
and schedules that compute a concrete execution.
-/

namespace AMDGPU

variable {Group : Type} [DecidableEq Group] {waves : Nat}

namespace Machine

/-- Every execution from `start` is free of faults and races, never gets stuck, ends within
`bound` steps, and leaves `final` in global memory. No fairness is assumed. -/
structure Correct (program : Program) (access : Access) (start : Machine Group waves)
    (final : Memory) (bound : Nat) : Prop where
  no_fault : ∀ m, Reachable program start m → ∀ g i, ¬(m.wave g i).Faulty program access
  no_race : ∀ m, Reachable program start m → ¬m.Race
  progress : ∀ m, Reachable program start m → ¬m.Finished → ∃ m', m.Step program m'
  terminates : ∀ (run : Nat → Machine Group waves) (steps : Nat), run 0 = start →
    (∀ k < steps, (run k).Step program (run (k + 1))) → steps ≤ bound
  result : ∀ m, Reachable program start m → m.Finished → m.global = final
  /-- In whatever order the L2 caches are written back after the dispatch. -/
  leaves : ∀ m, Reachable program start m → m.Finished → ∀ memory, m.Leaves memory → memory = final

/-- Two operations store to one global cell that contains the byte, with the same address and size,
and the second does not read it. -/
def _root_.AMDGPU.Pending.SameCell (a b : Pending) (byte : Nat) : Prop :=
  ¬b.ReadsAt .global byte ∧ ∃ x ∈ a.stores .global, ∃ y ∈ b.stores .global,
    x.1 = y.1 ∧ a.size = b.size ∧ x.1 ≤ byte ∧ byte < x.1 + a.size

/-- Two words leave the same when a store of `size` bytes writes them. Whole words are compared as numbers,
so two NaNs may have other bits. Of a half word every bit has to agree. -/
def _root_.AMDGPU.SameStored (size : Nat) (a b : Word) : Prop :=
  if size = 4 then F32.SameNumber a b else ∀ k < size, wordByte a k = wordByte b k

/-- Two operations store one number to the LDS word or half word that contains the byte. Both write all of
it at once, whatever lanes write it, and neither reads it. The order of the stores shows at most in the
bits of a NaN. PTX admits the same case (`BenignSharedOverlap` in `Reconstruct/DlfDrf/Summary.lean`: one
address, one width and one value). -/
structure _root_.AMDGPU.Pending.SameWord (a b : Pending) (byte : Nat) : Prop where
  plain : a.isLate = false ∧ b.isLate = false
  silent : ¬a.ReadsAt .lds byte ∧ ¬b.ReadsAt .lds byte
  words : a.size = b.size ∧ (a.size = 4 ∨ a.size = 2)
  same : ∀ x ∈ a.stores .lds, ∀ y ∈ b.stores .lds, x.1 ≤ byte → byte < x.1 + a.size → y.1 ≤ byte →
    byte < y.1 + b.size → x.1 = y.1 ∧ SameStored a.size x.2 y.2

/-- No two waves conflict, except where both store one number to an LDS word. -/
def Harmless (m : Machine Group waves) : Prop :=
  ∀ g i h j, (g, i) ≠ (h, j) → ∀ a ∈ (m.wave g i).outstanding, ∀ b ∈ (m.wave h j).outstanding,
    ∀ space byte, (space = .lds → g = h) → a.Conflicts b space byte → space = .lds ∧ a.SameWord b byte

/-- `Correct` for a program in which several waves store to one global cell. `Race` holds in some of
its executions, but only for stores to the same cell, on bytes of `shared`, and for stores of one number
to an LDS word, on bytes of `joined`. The final memory satisfies `outcome`, which may leave open whose
value such a cell has. -/
structure CorrectWith (program : Program) (access : Access) (start : Machine Group waves)
    (shared : Nat → Prop) (outcome : Memory → Prop) (bound : Nat)
    (joined : Group → Nat → Prop := fun _ _ => False) : Prop where
  no_fault : ∀ m, Reachable program start m → ∀ g i, ¬(m.wave g i).Faulty program access
  races : ∀ m, Reachable program start m → ∀ g i h j, (g, i) ≠ (h, j) →
    ∀ a ∈ (m.wave g i).outstanding, ∀ b ∈ (m.wave h j).outstanding, ∀ space byte,
      (space = .lds → g = h) → a.Conflicts b space byte →
        (space = .global ∧ shared byte ∧ a.SameCell b byte) ∨
          space = .lds ∧ joined g byte ∧ a.SameWord b byte
  progress : ∀ m, Reachable program start m → ¬m.Finished → ∃ m', m.Step program m'
  terminates : ∀ (run : Nat → Machine Group waves) (steps : Nat), run 0 = start →
    (∀ k < steps, (run k).Step program (run (k + 1))) → steps ≤ bound
  result : ∀ m, Reachable program start m → m.Finished → outcome m.global
  leaves : ∀ m, Reachable program start m → m.Finished → ∀ memory, m.Leaves memory → outcome memory

/-- A launch: every wave is about to run, or was never created because its workgroup is partial.
Nothing is outstanding or overwritten, and no L2 cache holds a store from before the launch (`Cache.l2`). -/
structure Launched (m : Machine Group waves) : Prop where
  status : ∀ g i, (m.wave g i).status ≠ .barrier
  idle : ∀ g i, (m.wave g i).outstanding = []
  stale : ∀ cache g byte value, ¬m.stale cache g byte value

omit [DecidableEq Group] in
/-- Without values in any cache, every workgroup finds what `global` has. -/
theorem settled_of_stale {m : Machine Group waves} (stale : ∀ cache g byte value, ¬m.stale cache g byte value)
    (byte : Nat) : m.Settled byte :=
  ⟨fun h value => stale .l2 h byte value, fun value ⟨g, old⟩ => (stale .memory g byte value old).elim⟩

/-- An execution of `count` steps. -/
inductive Steps (program : Program) (start : Machine Group waves) :
    Nat → Machine Group waves → Prop where
  | zero : Steps program start 0 start
  | succ {count m m'} (steps : Steps program start count m) (step : Step program m m') :
      Steps program start (count + 1) m'

/-- What takes a step. -/
inductive Agent (Group : Type) (waves : Nat) where
  | issue (g : Group) (i : Fin waves)
  /-- Completes the oldest vector memory operation. -/
  | vm (g : Group) (i : Fin waves)
  /-- Completes the LDS or scalar memory operation at a position of the queue. -/
  | lgkm (g : Group) (i : Fin waves) (position : Nat)
  /-- Completes the flat operation at a position of its list. -/
  | flat (g : Group) (i : Fin waves) (position : Nat)
  | barrier (g : Group)
  deriving DecidableEq

def Agent.Acts (program : Program) (m m' : Machine Group waves) : Agent Group waves → Prop
  | .issue g i => ∃ w, Issue program (m.wave g i) w ∧ m' = m.setWave g i w
  | .vm g i => ∃ op rest result, (m.wave g i).vm = op :: rest ∧ m.Allows g op result ∧
      m' = m.complete g i op { m.wave g i with vm := rest } result
  | .lgkm g i position => ∃ before op after result, before.length = position ∧
      (m.wave g i).lgkm = before ++ op :: after ∧
      (op.cache = .scalar ∨ ∀ old ∈ before, old.cache = .scalar) ∧ m.Allows g op result ∧
      m' = m.complete g i op { m.wave g i with lgkm := before ++ after } result
  | .flat g i position => ∃ before op after result, before.length = position ∧
      (m.wave g i).flat = before ++ op :: after ∧ m.Allows g op result ∧
      m' = m.complete g i op { m.wave g i with flat := before ++ after } result
  | .barrier g => (∃ i, (m.wave g i).status = .barrier) ∧
      (∀ i, (m.wave g i).status ≠ .running) ∧
      m' = m.openBarrier g

/-- The agent completes an operation of wave `i` with the property. -/
def Agent.Completes (m : Machine Group waves) (g : Group) (i : Fin waves)
    (property : Pending → Prop) : Agent Group waves → Prop
  | .vm h j => (h, j) = (g, i) ∧ ∃ op, (m.wave g i).vm.head? = some op ∧ property op
  | .lgkm h j position => (h, j) = (g, i) ∧
      ∃ op, (m.wave g i).lgkm[position]? = some op ∧ property op
  | .flat h j position => (h, j) = (g, i) ∧
      ∃ op, (m.wave g i).flat[position]? = some op ∧ property op
  | .issue .. | .barrier .. => False

/-- No agent stays able to step from some point on without stepping after it. -/
def Fair (program : Program) (run : Nat → Machine Group waves) : Prop :=
  ∀ (agent : Agent Group waves) (from' : Nat),
    (∀ k, from' ≤ k → ∃ m', agent.Acts program (run k) m') →
    ∃ k, from' ≤ k ∧ agent.Acts program (run k) (run (k + 1))

/-- Something undefined is about to happen. -/
def GoesWrong (program : Program) (access : Access) (m : Machine Group waves) : Prop :=
  ∃ g i, (m.wave g i).Faulty program access

/-- No fair run goes on forever, and a run that cannot go on has finished or goes wrong. -/
def Terminates (program : Program) (access : Access) (start : Machine Group waves) : Prop :=
  (¬∃ run : Nat → Machine Group waves, run 0 = start ∧
    (∀ k, (run k).Step program (run (k + 1))) ∧ Fair program run) ∧
  ∀ m, Reachable program start m → (∀ m', ¬m.Step program m') →
    m.GoesWrong program access ∨ m.Finished

/-- From every reachable state some execution finishes or goes wrong. -/
def DeadlockFree (program : Program) (access : Access) (start : Machine Group waves) : Prop :=
  ∀ m, Reachable program start m → ∃ m', Reachable program m m' ∧
    (m'.GoesWrong program access ∨ m'.Finished)

/-- An unfinished state from which nothing happens and nothing undefined is about to. -/
def Stuck (program : Program) (access : Access) (m : Machine Group waves) : Prop :=
  ¬m.Finished ∧ (∀ m', ¬m.Step program m') ∧ ¬m.GoesWrong program access

/-! ### Schedules -/

/-- What an outstanding operation adds to `LGKM_CNT` when nothing of it has returned. -/
def _root_.AMDGPU.Pending.lgkmCount : Pending → Nat
  | .sload _ addresses => if addresses.length ≤ 1 then 1 else 2
  | _ => 1

/-- The effect of issuing the current instruction, if the wave can issue it. Longer scalar
loads count twice here, so a wait passes only where every reading of the manual lets it. -/
def issue? (program : Program) (w : Wave) : Option Wave :=
  match w.status, program w.pc with
  | .running, some (instr, size) =>
    match instr.effect w.regs (w.pc + size) with
    | .regs writes pc => some { w with regs := w.regs.setAll writes, pc := pc }
    | .memory queue op => some { w.enqueue queue op with pc := w.pc + size }
    | .wait vm lgkm =>
      if vm.all (w.vm.length + w.flat.length ≤ ·) &&
          lgkm.all ((w.lgkm.map Pending.lgkmCount).sum + w.flat.length ≤ ·) then
        some { w with pc := w.pc + size }
      else none
    | .barrier => some { w with pc := w.pc + size, status := .barrier }
    | .exit => if w.outstanding.isEmpty then some { w with status := .done } else none
    | .fault => none
  | _, _ => none

/-- The step of one agent on coherent memory. LDS operations complete in issue order and only
scalar loads overtake. -/
def act? (program : Program) (m : Machine Group waves) :
    Agent Group waves → Option (Machine Group waves)
  | .issue g i => (issue? program (m.wave g i)).map (m.setWave g i)
  | .vm g i =>
    match (m.wave g i).vm with
    | op :: rest => some (m.complete g i op { m.wave g i with vm := rest } (m.coherent g op))
    | [] => none
  | .lgkm g i position =>
    let queue := (m.wave g i).lgkm
    match queue.drop position with
    | op :: after =>
      if op.cache = .scalar ∨ ∀ old ∈ queue.take position, old.cache = .scalar then
        some (m.complete g i op { m.wave g i with lgkm := queue.take position ++ after }
          (m.coherent g op))
      else none
    | [] => none
  | .flat g i position =>
    match (m.wave g i).flat.drop position with
    | op :: after =>
      some (m.complete g i op { m.wave g i with flat := (m.wave g i).flat.take position ++ after }
        (m.coherent g op))
    | [] => none
  | .barrier g =>
    if (∃ i, (m.wave g i).status = .barrier) ∧ ∀ i, (m.wave g i).status ≠ .running then
      some (m.openBarrier g)
    else none

def run? (program : Program) (m : Machine Group waves) :
    List (Agent Group waves) → Option (Machine Group waves)
  | [] => some m
  | agent :: rest => (m.act? program agent).bind (run? program · rest)

end Machine

end AMDGPU
