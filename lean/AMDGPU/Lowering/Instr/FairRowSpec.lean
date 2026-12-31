import AMDGPU.Lowering.Instr.ArriveRowSpec

/-!
Progress of the rows. `Reaches` says that the wave can always go on. In a fair run it does, so every row that is stated
with `Reaches` or `Performs` ends. The wait of `barrier.sync` with a number, and any loop around
`mbarrier.try_wait.parity`, then ends once the phase is over.
-/

namespace AMDGPU.Lowering.Rows

/-- `run` is an execution from step `from'` on, in which nobody else writes the bytes of `own`. -/
structure RunsFrom {Group : Type} [DecidableEq Group] {waves : Nat} (program : Program) (g : Group) (i : Fin waves)
    (own : Space → Nat → Prop) (run : Nat → Machine Group waves) (from' : Nat) : Prop where
  steps : ∀ k, (run k).Step program (run (k + 1))
  same : ∀ k, from' ≤ k → (run (k + 1)).wave g i = (run k).wave g i → OwnSame own g (run k) (run (k + 1))
  fair : Machine.Fair program run

/-- The wave stays running while the row has instructions left. A row with a barrier waits for others there. -/
def Awake {Group : Type} [DecidableEq Group] {waves : Nat} (program : Program) (g : Group) (i : Fin waves)
    (own : Space → Nat → Prop) (start : Machine Group waves) (count : Nat) : Prop :=
  ∀ issued m, Among program g i own start issued m → issued < count → (m.wave g i).status = .running

/-- The instruction goes on to the next one, and does not end the wave or stop it at a barrier. -/
def _root_.AMDGPU.Instr.Plain (instr : Instr) : Prop :=
  ∀ (r : Regs) (next : Nat), match instr.effect r next with
    | .regs _ next' => next' = next
    | .memory .. | .wait .. => True
    | _ => False

def AwakeExpected (Group : Type) [DecidableEq Group] (waves : Nat) : Prop :=
  ∀ (program : Program) (g : Group) (i : Fin waves) (own : Space → Nat → Prop) (start : Machine Group waves) (code : List Instr)
    (pc stop : Nat), PlacedAt program pc code stop → Rests g i pc start → (∀ instr ∈ code, instr.Plain) →
    Awake program g i own start code.length

/-- In a fair run the wave comes to the end of the row at some step `n`. `mid` is the state at the last instruction of the
row. Only others take steps from there to `n`. -/
def FairReachesExpected (Group : Type) [DecidableEq Group] (waves : Nat) : Prop :=
  ∀ (program : Program) (g : Group) (i : Fin waves) (own : Space → Nat → Prop) (run : Nat → Machine Group waves)
    (from' count stop : Nat) (post : Machine Group waves → Prop), RunsFrom program g i own run from' →
    Awake program g i own (run from') count → Reaches program g i own (run from') count stop post →
    ∃ n mid, from' + count ≤ n ∧ Among program g i own (run from') count mid ∧ Among program g i own mid 0 (run n) ∧
      Rests g i stop mid ∧ post mid ∧ Rests g i stop (run n)

/-- A loop closed by `s_cbranch_scc1`, in a fair run. Each turn ends with `state` and `SCC` set, or with `post` and `SCC` clear.
If only turns that begin before step `reached` can go back, the wave leaves the loop. -/
def FairLoopExpected (Group : Type) [DecidableEq Group] (waves : Nat) : Prop :=
  ∀ (program : Program) (g : Group) (i : Fin waves) (own : Space → Nat → Prop) (run : Nat → Machine Group waves)
    (from' reached count top branch size : Nat) (offset : Int) (state post : Regs → Prop), RunsFrom program g i own run from' →
    program branch = some (.cbranch .scc1 offset, size) → ((branch + size : Nat) + offset).toNat = top →
    (∀ k, from' ≤ k → Rests g i top (run k) → state ((run k).wave g i).regs →
      Awake program g i own (run k) count ∧ Reaches program g i own (run k) count branch fun m =>
        ((m.wave g i).regs.scc = true ∧ state (m.wave g i).regs ∧ k < reached) ∨
          ((m.wave g i).regs.scc = false ∧ post (m.wave g i).regs)) →
    Rests g i top (run from') → state ((run from').wave g i).regs →
    ∃ n, from' ≤ n ∧ Rests g i (branch + size) (run n) ∧ post ((run n).wave g i).regs

end AMDGPU.Lowering.Rows
