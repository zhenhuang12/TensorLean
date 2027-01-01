import AMDGPU.Lowering.Instr.AmongSpec

/-!
`bar.sync` and `barrier.sync` of a whole workgroup as one row: `s_waitcnt` for everything, then `s_barrier`. The
waves may be at different places in the code and arrive at different times.
-/

namespace AMDGPU.Lowering.Rows

variable {Group : Type} [DecidableEq Group] {waves : Nat}

def barCode : List Instr := [waitAll, .barrier]

/-- A wave has come to its `barCode`, which ends at `stop`, and has not passed it: it waits for its memory
operations, or it is about to issue `s_barrier`, or it waits at the barrier. -/
inductive Arriving (program : Program) (stop : Nat) (w : Wave) : Prop where
  | waits (running : w.status = .running) (placed : PlacedAt program w.pc barCode stop)
  | idle (running : w.status = .running) (idle : w.outstanding = []) (placed : PlacedAt program w.pc [.barrier] stop)
  | arrived (waiting : w.status = .barrier) (idle : w.outstanding = []) (pc : w.pc = stop)

/-- The wave has ended. -/
def Ended (w : Wave) : Prop := w.status = .done ∧ w.outstanding = []

/-- The barrier has just opened: every wave that takes part runs behind it, and no memory operation of the
workgroup is outstanding. `members` are the waves that had not ended. -/
def Opened (g : Group) (members : Fin waves → Prop) (stop : Fin waves → Nat) (m : Machine Group waves) : Prop :=
  ∀ i, (members i → Rests g i (stop i) m) ∧ (¬members i → Ended (m.wave g i))

/-- No wave gets past its barrier before a state in which every wave has arrived and every earlier memory operation
of the workgroup is complete. In every reachable state that state has been passed, or it can be reached. Other
workgroups take any steps. -/
def BarRowExpected (Group : Type) [DecidableEq Group] (waves : Nat) : Prop :=
  ∀ (program : Program) (start : Machine Group waves) (g : Group) (members : Fin waves → Prop)
    (stop : Fin waves → Nat), (∃ i, members i) →
    (∀ i, (members i → Arriving program (stop i) (start.wave g i)) ∧ (¬members i → Ended (start.wave g i))) →
    ∀ m, start.Reachable program m →
      ((∀ i, members i → Arriving program (stop i) (m.wave g i)) ∧
        ∃ opened, m.Reachable program opened ∧ Opened g members stop opened) ∨
      ∃ opened, start.Reachable program opened ∧ opened.Reachable program m ∧ Opened g members stop opened

/-- The premises hold at the start of a run that ends. One wave is at the row, and the other one has ended before. -/
def BarRowEndsExpected : Prop :=
  ∃ (program : Program) (start : Machine Unit 2) (members : Fin 2 → Prop) (stop : Fin 2 → Nat), (∃ i, members i) ∧ (∃ i, ¬members i) ∧
    (∀ i, (members i → Arriving program (stop i) (start.wave () i)) ∧ (¬members i → Ended (start.wave () i))) ∧
    (∃ opened, start.Reachable program opened ∧ Opened () members stop opened) ∧ ∃ last, start.Reachable program last ∧ last.Finished

end AMDGPU.Lowering.Rows
