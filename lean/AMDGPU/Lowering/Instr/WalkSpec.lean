import AMDGPU.Lowering.Instr.SpacedSpec

/-!
Execution of one wave through a program with branches. `Run` covers straight-line code that writes
registers. `Walk` also follows branches, issues memory operations and records what was issued, so that
the wait states of a loop can be checked on every path that is taken.
-/

namespace AMDGPU.Lowering.Rows

/-- The wave issues `list` in order. Other waves and completions of memory operations are not part of a
walk. -/
inductive Walk (program : Program) : Wave → List Instr → Wave → Prop where
  | nil (w : Wave) : Walk program w [] w
  | cons {w w' w'' instr size list} (fetch : program w.pc = some (instr, size))
      (issue : Machine.Issue program w w') (rest : Walk program w' list w'') :
      Walk program w (instr :: list) w''

/-- A walk is a sequence of steps of the machine that changes one wave. -/
def WalkReachableExpected (Group : Type) [DecidableEq Group] (waves : Nat) : Prop :=
  ∀ (program : Program) (start m : Machine Group waves) (g : Group) (i : Fin waves) (list : List Instr)
    (w : Wave), start.Reachable program m → Walk program (m.wave g i) list w →
    start.Reachable program (m.setWave g i w)

/-- A loop that is entered at the top and closed by `s_cbranch_scc1`. -/
structure LoopAt (program : Program) (top : Nat) (body : List Instr) (stop : Nat) : Prop where
  body : ∃ branch offset size, PlacedAt program top body branch ∧
    program branch = some (.cbranch .scc1 offset, size) ∧
    ((branch + size : Nat) + offset).toNat = top ∧ branch + size = stop

/-- The body runs once for each `n` down from `turns` and leaves `SCC` set until the last turn. -/
def LoopExpected : Prop :=
  ∀ (program : Program) (target : Target) (top stop : Nat) (body : List Instr),
    LoopAt program top (idle Instr.maxStates ++ padded target body ++ idle Instr.maxStates) stop →
    ∀ (state : Nat → Regs → Prop),
      (∀ n r, state (n + 1) r → ∃ r', Run body r r' ∧ state n r' ∧ (r'.scc = true ↔ n ≠ 0)) →
      ∀ (n : Nat) (w : Wave), w.status = .running → w.pc = top → state (n + 1) w.regs →
        ∃ (list : List Instr) (r' : Regs), Walk program w list { w with regs := r', pc := stop } ∧
          state 0 r' ∧ Instr.wellSpaced target list = true

end AMDGPU.Lowering.Rows
