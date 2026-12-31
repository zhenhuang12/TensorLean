import AMDGPU.Lowering.Instr.Sequence

/-!
Expected behaviour of PTX synchronization and control flow in the interleaved machine: `bar.warp.sync`,
the workgroup barrier, `bra`, `ret` and the instructions without effect. The lanes of a wave share
one program counter, so they always meet. What a warp barrier still has to give is that the memory
operations of every lane before it are complete.
-/

namespace AMDGPU.Lowering.Rows

variable {Group : Type} [DecidableEq Group] {waves : Nat}

/-- `s_waitcnt vmcnt(0) lgkmcnt(0)`. -/
def waitAll : Instr := .waitcnt (some 0) true

/-- `bar.warp.sync`. A wave passes the wait only when nothing of any lane is outstanding, and from
every reachable state it can pass. All other waves stay where they are. -/
def WarpSyncExpected (Group : Type) [DecidableEq Group] (waves : Nat) : Prop :=
  ∀ (program : Program) (start m : Machine Group waves) (g : Group) (i : Fin waves) (size : Nat),
    start.Reachable program m → (m.wave g i).status = .running →
    program (m.wave g i).pc = some (waitAll, size) →
    (∀ w', Machine.Issue program (m.wave g i) w' →
      (m.wave g i).outstanding = [] ∧ w' = { m.wave g i with pc := (m.wave g i).pc + size }) ∧
    ∃ m', start.Reachable program m' ∧ (m'.wave g i).outstanding = [] ∧
      (m'.wave g i).pc = (m.wave g i).pc + size ∧ (m'.wave g i).status = .running ∧
      ∀ h j, (h, j) ≠ (g, i) → m'.wave h j = m.wave h j

/-- `s_waitcnt vmcnt(count)`, the part of `cp.async.wait_group` that concerns one wave. It passes exactly
when at most `count` vector-memory operations are outstanding. A step of the machine only appends a new
operation or completes the oldest, so those left are the most recent ones. -/
def WaitGroupExpected (Group : Type) [DecidableEq Group] (waves : Nat) : Prop :=
  (∀ (program : Program) (w w' : Wave) (count size : Nat), w.status = .running →
    program w.pc = some (.waitcnt (some count) false, size) →
    (Machine.Issue program w w' ↔ w.vm.length ≤ count ∧ w' = { w with pc := w.pc + size })) ∧
  ∀ (program : Program) (m m' : Machine Group waves) (g : Group) (i : Fin waves),
    m.Step program m' →
    (m'.wave g i).vm = (m.wave g i).vm ∨ (∃ op, (m'.wave g i).vm = (m.wave g i).vm ++ [op]) ∨
      ∃ op, (m.wave g i).vm = op :: (m'.wave g i).vm

/-- `bar.sync` of a whole workgroup: `s_barrier` stops the wave. The wave goes on only in a step where
every wave of its workgroup waits at the barrier or has ended. When that holds, the step exists and lets
every waiting wave continue. -/
def BarrierExpected (Group : Type) [DecidableEq Group] (waves : Nat) : Prop :=
  ∀ (program : Program) (m : Machine Group waves) (g : Group) (i : Fin waves),
    (∀ size w', (m.wave g i).status = .running →
      program (m.wave g i).pc = some (.barrier, size) → Machine.Issue program (m.wave g i) w' →
      w' = { m.wave g i with pc := (m.wave g i).pc + size, status := .barrier }) ∧
    (∀ m', m.Step program m' → (m.wave g i).status = .barrier →
      (m'.wave g i).pc = (m.wave g i).pc ∧
      ((m'.wave g i).status ≠ .barrier →
        (m'.wave g i).status = .running ∧ ∀ j, (m.wave g j).status ≠ .running)) ∧
    ((m.wave g i).status = .barrier → (∀ j, (m.wave g j).status ≠ .running) →
      ∃ m', m.Step program m' ∧
        ∀ j, (m.wave g j).status = .barrier → (m'.wave g j).status = .running)

/-- Unguarded `bra`: every lane continues at the target. -/
def BranchExpected : Prop :=
  ∀ (program : Program) (w w' : Wave) (offset : Int) (size : Nat), w.status = .running →
    program w.pc = some (.branch offset, size) →
    (Machine.Issue program w w' ↔ w' = { w with pc := ((w.pc + size : Nat) + offset).toNat })

/-- `ret` of all lanes: the wave ends when its outstanding operations are complete, and no later step
changes it. -/
def ReturnExpected (Group : Type) [DecidableEq Group] (waves : Nat) : Prop :=
  ∀ (program : Program) (m : Machine Group waves) (g : Group) (i : Fin waves),
    (∀ size w', (m.wave g i).status = .running → program (m.wave g i).pc = some (.endpgm, size) →
      (Machine.Issue program (m.wave g i) w' ↔
        (m.wave g i).outstanding = [] ∧ w' = { m.wave g i with status := .done })) ∧
    (∀ m', m.Step program m' → (m.wave g i).status = .done → (m.wave g i).outstanding = [] →
      m'.wave g i = m.wave g i)

/-- `s_nop` changes nothing but the program counter. -/
def NoEffectExpected : Prop :=
  ∀ (program : Program) (w w' : Wave) (states size : Nat), w.status = .running →
    program w.pc = some (.nop states, size) →
    (Machine.Issue program w w' ↔ w' = { w with pc := w.pc + size })

end AMDGPU.Lowering.Rows
