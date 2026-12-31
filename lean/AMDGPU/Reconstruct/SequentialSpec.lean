import AMDGPU.Reconstruct.Plan
import AMDGPU.Semantics.MachineRun

/-!
Expected statements for sequential consistency of data-race-free launches. They state on the machine
what `drf_read_unique_last_write`, `drf_sc_traces_agree` and `ptx_output_atomics_drf_sc` of
`Reconstruct/DlfDrf/DrfModel.lean` conclude about PTX event graphs. The machine lets a load return
early and stale values and lets the words of a store land in any order. A launch with a valid plan
shows none of this.
-/

namespace AMDGPU

/-- A step on coherent memory: loads return the current memory, and stores land in lane order. -/
def Machine.Agent.Sequential {Group : Type} [DecidableEq Group] {waves : Nat} (program : Program)
    (m m' : Machine Group waves) : Agent Group waves → Prop
  | .vm g i => ∃ op rest, (m.wave g i).vm = op :: rest ∧
      m' = m.complete g i op { m.wave g i with vm := rest } (m.coherent g op)
  | .lgkm g i position => ∃ before op after, before.length = position ∧
      (m.wave g i).lgkm = before ++ op :: after ∧
      (op.cache = .scalar ∨ ∀ old ∈ before, old.cache = .scalar) ∧
      m' = m.complete g i op { m.wave g i with lgkm := before ++ after } (m.coherent g op)
  | .flat g i position => ∃ before op after, before.length = position ∧
      (m.wave g i).flat = before ++ op :: after ∧
      m' = m.complete g i op { m.wave g i with flat := before ++ after } (m.coherent g op)
  | .issue g i => Agent.Acts program m m' (.issue g i)
  | .barrier g => Agent.Acts program m m' (.barrier g)

namespace Plan

/-- A byte that an outstanding operation reads has one visible value, the one in memory. -/
def ReadUniqueExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] [Fintype Group] (waves : Nat) (P : Plan Group waves)
    (program : Program) (access : Access) (start m : Machine Group waves) (path : Path Group waves),
    P.Valid program access start path → Machine.Reachable program start m →
    ∀ g i, ∀ op ∈ (m.wave g i).outstanding, ∀ entry ∈ op.reads, ∀ k < op.size, ∀ value,
      m.Visible g op.cache entry.1 (entry.2 + k) value → value = m.memory g entry.1 (entry.2 + k)

/-- Every step of every execution is a step on coherent memory, atomic operations included. -/
def SequentialExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] [Fintype Group] (waves : Nat) (P : Plan Group waves)
    (program : Program) (access : Access) (start m m' : Machine Group waves)
    (path : Path Group waves), P.Valid program access start path →
    Machine.Reachable program start m → ∀ agent : Machine.Agent Group waves,
      agent.Acts program m m' ↔ agent.Sequential program m m'

end Plan

end AMDGPU
