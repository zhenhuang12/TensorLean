import AMDGPU.Semantics.MachineRun

/-!
Expected behaviour of the grid machine, written from the CDNA ISA manuals (sections 3, 4.3, 4.4 and
the `S_BARRIER`, `S_WAITCNT` and `S_ENDPGM` entries) and the LLVM memory model for GFX942, without
importing proofs. Each section names the PTX file and declarations whose obligation it states.
-/

namespace AMDGPU.Machine

/-! ### PtxSem/Semantics/GridStep.lean, CTAStep.lean, CTAState.lean

`GridStep`, `CTAStep`, `releaseBar`, `barDone`: which steps exist, and what each may change.
`CTAGoesWrong`, `CTAStuck` correspond to `GoesWrong` and `Stuck`. AMD has no `clusterlaunchcontrol`,
warp allocator or asynchronous copy agent. Outstanding operations take the place of `inflight`. -/

/-- A barrier opens exactly when a wave waits and every other wave waits or has ended, which
includes the absent waves of a partial workgroup. Only waiting waves of that workgroup change, and
memory operations may stay outstanding. -/
def BarrierExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat) (program : Program)
    (m : Machine Group waves) (g : Group),
    ((∃ m', (Agent.barrier g).Acts program m m') ↔
      (∃ i, (m.wave g i).status = .barrier) ∧
        ∀ i, (m.wave g i).status = .barrier ∨ (m.wave g i).status = .done) ∧
    (m.openBarrier g).global = m.global ∧ (m.openBarrier g).lds = m.lds ∧
    (∀ h, h ≠ g → (m.openBarrier g).wave h = m.wave h) ∧
    ∀ i, ((m.openBarrier g).wave g i).outstanding = (m.wave g i).outstanding ∧
      ((m.openBarrier g).wave g i).regs = (m.wave g i).regs ∧
      ((m.wave g i).status = .barrier → ((m.openBarrier g).wave g i).status = .running) ∧
      ((m.wave g i).status = .done → ((m.openBarrier g).wave g i).status = .done)

/-- `s_barrier` issues whatever is outstanding. -/
def BarrierIgnoresCounters : Prop :=
  ∀ (program : Program) (w : Wave) (size : Nat), w.status = .running →
    program w.pc = some (.barrier, size) →
    Issue program w { w with pc := w.pc + size, status := .barrier }

/-- `s_endpgm` ends a wave only when all its operations are complete, so the stores of an ended wave
are in memory. An ended wave never changes again. -/
def EndExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat) (program : Program)
    (start m : Machine Group waves), start.Launched → Reachable program start m →
    ∀ g i, (m.wave g i).status = .done → (m.wave g i).outstanding = [] ∧
      ∀ m', Step program m m' → m'.wave g i = m.wave g i

/-- `VM_CNT` counts loads and stores together and completes them in issue order: a step removes the
oldest operation, appends one, or leaves the queue unchanged. -/
def VectorOrderExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat) (program : Program)
    (m m' : Machine Group waves), Step program m m' → ∀ g i,
    (m'.wave g i).vm = (m.wave g i).vm ∨ (∃ op, (m.wave g i).vm = op :: (m'.wave g i).vm) ∨
      ∃ op, (m'.wave g i).vm = (m.wave g i).vm ++ [op]

/-- A wave changes only its own registers, and nothing changes the LDS of another workgroup. -/
def LocalityExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat) (program : Program)
    (m m' : Machine Group waves) (agent : Agent Group waves), agent.Acts program m m' →
    match agent with
    | .issue g i => m'.global = m.global ∧ m'.lds = m.lds ∧
        ∀ h j, (h, j) ≠ (g, i) → m'.wave h j = m.wave h j
    | .vm g i | .lgkm g i _ | .flat g i _ => (∀ h, h ≠ g → m'.lds h = m.lds h) ∧
        ∀ h j, (h, j) ≠ (g, i) → m'.wave h j = m.wave h j
    | .barrier g => m'.global = m.global ∧ m'.lds = m.lds ∧ ∀ h, h ≠ g → m'.wave h = m.wave h

/-! ### PtxSem/Semantics/Structured/Accesses.lean, visibility

A load may return stale and early values. `MachineCoherenceSpec` says what `buffer_wbl2` and `buffer_inv` change
about that. -/

/-- Every value a global byte ever held stays visible to scalar loads, also after the store that
replaced it completed. For vector loads of a workgroup it stays visible until that workgroup
completes a store to the byte or an invalidation. -/
def StaleExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat) (program : Program)
    (m m' : Machine Group waves) (g : Group) (byte : Nat),
    (Reachable program m m' → m'.Visible g .scalar .global byte (m.global byte)) ∧
    ∀ agent : Agent Group waves, agent.Acts program m m' →
      ∀ value, value = m.global byte ∨ m.stale .vector g byte value →
        (value = m'.global byte ∨ m'.stale .vector g byte value) ∨
          ∃ i, agent.Completes m g i fun op => op.StoresAt .global byte ∨ op = .cacheControl .invalidate

/-- Once a workgroup has completed a store to a byte, its vector loads return that value, one that another
workgroup stored before and that may still be written back over it, or that of a store still outstanding. -/
def OwnStoreExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat) (m : Machine Group waves) (g : Group)
    (i : Fin waves) (op : Pending) (rest : Wave) (result : Completion) (byte : Nat),
    op.StoresAt .global byte →
    let m' := m.complete g i op rest result
    ∀ value, m'.Visible g .vector .global byte value → value = m'.global byte ∨
      (∃ h, h ≠ g ∧ m.dirty h byte value) ∨ ∃ h j, ∃ op ∈ (m'.wave h j).outstanding, op.Early .global byte value

/-- A store is visible before it completes, to every workgroup in global memory and to its own in
LDS. LDS has no cache, so its other visible value is the current one. -/
def EarlyExpected : Prop :=
  ∀ (Group : Type) (waves : Nat) (m : Machine Group waves) (g h : Group)
    (i : Fin waves) (space : Space) (op : Pending), (space = .lds → h = g) →
    op ∈ (m.wave h i).outstanding → ∀ entry ∈ op.stores space, ∀ k < op.size,
      ∀ cache, m.Visible g cache space (entry.1 + k) (wordByte entry.2 k)

def LdsVisibleExpected : Prop :=
  ∀ (Group : Type) (waves : Nat) (m : Machine Group waves) (g : Group)
    (cache : Cache) (byte : Nat) (value : BitVec 8), m.Visible g cache .lds byte value →
    value = m.lds g byte ∨ ∃ i, ∃ op ∈ (m.wave g i).outstanding, op.Early .lds byte value

/-- Two lanes of one store that write one address may leave either value. -/
def LaneOrderExpected : Prop :=
  ∀ (Group : Type) (waves : Nat) (m : Machine Group waves) (g : Group)
    (address : Nat) (a b : Word),
    let op := Pending.store .global [(address, a), (address, b)]
    ∃ first second : Completion, m.Allows g op first ∧ m.Allows g op second ∧
      (m.global.writes (first.order .global)).read address = a ∧
      (m.global.writes (second.order .global)).read address = b

/-- Atomics of one kind may complete in either order. -/
def AtomicOrderExpected : Prop :=
  ∀ (kind : Rmw) (memory : Memory) (a b : List (Nat × Word)),
    (∀ entry ∈ a ++ b, entry.1 % 4 = 0) → ∀ word, word % 4 = 0 →
    ((memory.updates kind a).updates kind b).read word =
      ((memory.updates kind b).updates kind a).read word

/-- The lanes an atomic operation runs for. -/
def _root_.AMDGPU.Atomic.lanes (op : Atomic) : List (Fin 64) :=
  (List.finRange 64).filter fun lane => (op.address? lane).isSome

/-- An access of workgroup `g` behind its L1 caches finds the value of `global` for the byte. -/
def Current {Group : Type} {waves : Nat} (m : Machine Group waves) (g : Group) (byte : Nat) : Prop :=
  ∀ value, m.Held g byte value → value = m.global byte

/-- Only workgroup `g` may have a store to the byte that is not written back, and that is the last one. So its own
accesses find it (`Private.current`). This holds of every byte at a launch. -/
structure Private {Group : Type} {waves : Nat} (m : Machine Group waves) (g : Group) (byte : Nat) : Prop where
  own : ∀ h value, m.dirty h byte value → h = g ∧ value = m.global byte
  mine : ∀ value, m.stale .memory g byte value → value = m.global byte
  behind : ∀ value, m.behind byte value → value = m.global byte ∨ ∃ own, m.dirty g byte own

/-- Memory as an atomic operation may find it: the current one, and at its words in global memory any value that other
L2 caches have not written back yet or that they will overwrite. -/
def Finds {Group : Type} {waves : Nat} (m : Machine Group waves) (g : Group) (op : Pending) (memory : Memory) : Prop :=
  ∀ byte, memory byte = m.memory g op.space byte ∨
    op.space = .global ∧ op.WritesAt .global byte ∧ m.Held g byte (memory byte)

/-- An atomic that returns the old value or depends on order runs its lanes one after the other on
the memory it finds, in any order and with nothing in between. Each lane returns the value it found. -/
def LanewiseExpected : Prop :=
  ∀ (Group : Type) (waves : Nat) (m : Machine Group waves) (g : Group) (op : Atomic),
    (∀ result, m.Allows g (.lanewise op) result → ∃ memory lanes, m.Finds g (.lanewise op) memory ∧
      lanes.Perm op.lanes ∧
      (Pending.lanewise op).land (m.found g (.lanewise op) result op.space) (result.order op.space) =
        op.run memory lanes ∧
      (Pending.lanewise op).loaded result.views = op.regWrites memory lanes) ∧
    ∀ memory lanes, m.Finds g (.lanewise op) memory → lanes.Perm op.lanes →
      ∃ result, m.Allows g (.lanewise op) result ∧
        (Pending.lanewise op).land (m.found g (.lanewise op) result op.space) (result.order op.space) =
          op.run memory lanes ∧
        (Pending.lanewise op).loaded result.views = op.regWrites memory lanes

/-- An atomic that completes as one commuting operation leaves what its lanes leave in any order. -/
def CommutingExpected : Prop :=
  ∀ (op : Atomic) (space : Space) (kind : Rmw) (writes : List (Nat × Word)),
    op.pending = .rmw space kind writes → op.result = none ∧ space = op.space ∧
    ((∀ lane address, op.address? lane = some address → address % 4 = 0) →
      ∀ (memory : Memory) (lanes : List (Fin 64)) (order : List (Nat × Word)),
        lanes.Perm op.lanes → order.Perm writes → ∀ word, word % 4 = 0 →
        (op.run memory lanes).read word = (memory.updates kind order).read word)

/-! ### PtxSem/Semantics/Structured/Fairness.lean, Structured/GridStep.lean

`sctaStep_iff_agent`, `SCTATerminates`, `SCTADeadlockFree.not_stuck`, `SCTADeadlockFree.final`.
PTX termination quantifies over fair runs and lets a stopped run go wrong. `Correct` bounds every
run and excludes going wrong, so it implies the PTX form. -/

def AgentExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat) (program : Program)
    (m m' : Machine Group waves),
    Step program m m' ↔ ∃ agent : Agent Group waves, agent.Acts program m m'

/-- No program can deadlock. Outstanding operations always complete, waits then succeed, and a
barrier opens once the other waves wait or have ended. A launch can only fail to finish by going
wrong or by looping. -/
def NoStuckExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat) (program : Program) (access : Access)
    (m : Machine Group waves), ¬m.Stuck program access

/-- Where execution stops, a deadlock-free launch has finished or goes wrong. -/
def DeadlockExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat) (program : Program) (access : Access)
    (start m : Machine Group waves), start.DeadlockFree program access →
    Reachable program start m → (∀ m', ¬Step program m m') →
      m.GoesWrong program access ∨ m.Finished

def TerminationExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat) (program : Program) (access : Access)
    (start : Machine Group waves) (final : Memory) (bound : Nat),
    start.Correct program access final bound →
    start.Terminates program access ∧ start.DeadlockFree program access ∧
    (∀ m, Reachable program start m → ¬m.GoesWrong program access) ∧
    ∀ m, Reachable program start m → ∃ m', Reachable program m m' ∧ m'.Finished ∧
      m'.global = final ∧ ∀ memory, m'.Leaves memory → memory = final

/-! ### PtxSem/Semantics/Structured/Accesses.lean, races

`SCTARace` also counts two agents about to access memory. `Machine.Race` counts outstanding
operations only, and in a race-free launch the next operations do not conflict either. -/

/-- An operation the wave has outstanding or would issue next. -/
def Upcoming (program : Program) (w : Wave) (op : Pending) : Prop :=
  op ∈ w.outstanding ∨ w.status = .running ∧ ∃ instr size queue,
    program w.pc = some (instr, size) ∧ instr.effect w.regs (w.pc + size) = .memory queue op

def ConflictExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat) (program : Program)
    (start m : Machine Group waves), (∀ m, Reachable program start m → ¬m.Race) →
    Reachable program start m → ∀ g i h j, (g, i) ≠ (h, j) → ∀ a b,
      Upcoming program (m.wave g i) a → Upcoming program (m.wave h j) b →
      ∀ space byte, (space = .lds → g = h) → ¬a.Conflicts b space byte

/-! ### Waves without active lanes and partial waves

`EXEC` of a partial wave clears the lanes without a work-item. -/

/-- `V_WRITELANE_B32` writes whatever `EXEC` holds (CDNA4 ISA, its entry). A matrix product faults
unless every lane is active. -/
def IgnoresExec : Instr → Prop
  | .writelane .. => True
  | _ => False

/-- A lane that `EXEC` disables keeps its vector registers, through vector instructions and
completed loads alike. -/
def InactiveLaneExpected : Prop :=
  ∀ (instr : Instr) (r : Regs) (next : Nat) (lane : Fin 64), ¬IgnoresExec instr →
    r.exec[lane] = false →
    (∀ writes pc, instr.effect r next = .regs writes pc →
      ∀ v, ((r.setAll writes).vgpr v)[lane] = (r.vgpr v)[lane]) ∧
    ∀ queue op, instr.effect r next = .memory queue op → ∀ (later : Regs) views v,
      ((later.setAll (op.loaded views)).vgpr v)[lane] = (later.vgpr v)[lane]

/-- With `EXEC` zero a vector or LDS operation still counts as outstanding, but accesses nothing. -/
def ExecZeroExpected : Prop :=
  ∀ (instr : Instr) (r : Regs) (next : Nat) queue op, (∀ lane : Fin 64, r.exec[lane] = false) →
    instr.effect r next = .memory queue op →
    (∃ dst addresses, op = .sload dst addresses) ∨
      op.reads = [] ∧ ∀ space, op.written space = []

end AMDGPU.Machine
