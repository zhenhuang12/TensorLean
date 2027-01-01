import AMDGPU.Lowering.Instr.PollSpec
import AMDGPU.Reconstruct.HandOffSpec

/-!
`barrier.cluster.arrive` and `barrier.cluster.wait` as whole rows, in any run of the machine.

A member is a wave that stands for one warp of the cluster. To arrive it waits for its own operations (`waitAll`) and adds 1 to a
counter in global memory from one lane. To wait it runs the loop `PollAt` until the counter has the arrivals of its round. Other waves
of its workgroup are not involved, as in PTX, where a warp goes on after its arrival. The launch sets the counter to 0.

`ClusterRun` asks for the sequences and for what PTX asks of the program: a warp waits before it arrives again. The numbers of arrivals
are counted from the run, so the hypothesis `Counts` of `PollExpected` is proved here.

`.release` and `.acquire` are about memory. A completed plain store may stay in the L2 cache of the writer, where another workgroup does not
see it. So the third part is about bytes that are written back (`Machine.Settled`) when the arrival is issued. A member has to run
`buffer_wbl2 sc1` after its stores and before the `s_waitcnt` in front of the arrival. Without it the reader may find an old value, as
measured on gfx942 and gfx950 (`docs/amdgpu/evidence/memory-model.md`). A plain load of another workgroup may also return an old value of its
L1 cache, so a word that another workgroup may have written is read with an atomic operation that adds 0. `.relaxed` needs only the first two
parts of the statement.
-/

namespace AMDGPU.Lowering.Rows

variable {Group : Type} [DecidableEq Group] {waves members : Nat}

/-- The instruction that arrives: the register `one` holds 1 in the active lane. -/
def arriveInstr (one addr : Nat) : Instr := .atomic .add none (.global addr 0) one 0

/-- The operation of an arrival. -/
def arrival (place : Nat) : Pending := .rmw .global .add [(place, 1)]

/-- `arriveInstr` in one lane issues this operation. -/
def ArrivalExpected : Prop :=
  ∀ (r : Regs) (one addr place next : Nat) (lane : Fin 64), (∀ other : Fin 64, r.exec[other] = decide (other = lane)) →
    (r.vgpr one)[lane] = 1 → ((r.vgpr (addr + 1))[lane] ++ (r.vgpr addr)[lane]).toNat = place →
    (arriveInstr one addr).effect r next = .memory .vm (arrival place)

open Classical in
/-- How many arrivals of a wave have not reached the counter. -/
noncomputable def onWay (place : Nat) (w : Wave) : Nat := (w.outstanding.filter fun op => decide (op = arrival place)).length

/-- The wave of a member. -/
def waveAt (m : Machine Group waves) (site : Group × Fin waves) : Wave := m.wave site.1 site.2

/-- How many arrivals of each member have reached the counter after `n` steps. -/
noncomputable def landed (run : Nat → Machine Group waves) (place : Nat) (site : Fin members → Group × Fin waves) :
    Nat → Fin members → Nat
  | 0, _ => 0
  | n + 1, member => landed run place site n member +
      (onWay place (waveAt (run n) (site member)) - onWay place (waveAt (run (n + 1)) (site member)))

/-- The wave is at the top of a wait for the round `round`. -/
def WaitsFor (program : Program) (w : Wave) (place members round stop value s : Nat) : Prop :=
  ∃ top blank addr limit lane, PollAt program top stop blank value addr s limit ∧ PollRegs blank value addr s limit ∧
    (w.regs.ssrc limit).toNat = round * members % 2 ^ 32 ∧ w.pc = top ∧ PollReady w blank addr place lane

/-- A run in which the waves `site` use the counter at `place` for a cluster barrier. -/
structure ClusterRun (program : Program) (run : Nat → Machine Group waves) (place : Nat) (site : Fin members → Group × Fin waves) :
    Prop where
  steps : ∀ k, (run k).Step program (run (k + 1))
  few : members ≤ 2 ^ 30
  apart : Function.Injective site
  /-- The counter starts at 0. -/
  start : counter (run 0) place = 0 ∧ ∀ member, onWay place (waveAt (run 0) (site member)) = 0
  /-- No workgroup holds another value of the counter. This is so at a launch. -/
  settled : ∀ k < 4, (run 0).Settled (place + k)
  /-- The program uses the counter only for arrivals of members and for waits. -/
  own : ∀ n h j, ∀ op ∈ ((run n).wave h j).outstanding, (op = arrival place ∧ ∃ member, site member = (h, j)) ∨
    ∀ byte, place ≤ byte → byte < place + 4 → Pipeline.Leaves Group waves op .global byte
  /-- An arrival comes from `arriveInstr`, after `waitAll`. If it is not the first of the member, the member has begun a wait for the
  round of the arrival before. -/
  code : ∀ n member, onWay place (waveAt (run n) (site member)) < onWay place (waveAt (run (n + 1)) (site member)) →
    (∃ one addr size, program (waveAt (run n) (site member)).pc = some (arriveInstr one addr, size)) ∧
    (waveAt (run n) (site member)).outstanding = [] ∧
    (landed run place site n member = 0 ∨ ∃ from' stop value s, from' ≤ n ∧
      landed run place site from' member = landed run place site n member ∧
      WaitsFor program (waveAt (run from') (site member)) place members (landed run place site from' member) stop value s)

/-- The member has left the wait that it began at step `from'`, and every member has arrived in its round. -/
structure ClusterLeft (run : Nat → Machine Group waves) (place : Nat) (site : Fin members → Group × Fin waves) (member : Fin members)
    (from' n stop value s : Nat) : Prop where
  later : from' ≤ n
  pc : (waveAt (run n) (site member)).pc = stop
  running : (waveAt (run n) (site member)).status = .running
  idle : (waveAt (run n) (site member)).outstanding = []
  keeps : Keeps (waveAt (run from') (site member)).regs (waveAt (run n) (site member)).regs [value] [s]
  all : ∀ other, landed run place site from' member ≤ landed run place site n other

/-- From step `since` to step `n` every operation that is to write the byte leaves it as it is. -/
def Untouched (run : Nat → Machine Group waves) (since n byte : Nat) : Prop :=
  ∀ k, since ≤ k → k < n → ∀ h j, ∀ op ∈ ((run k).wave h j).outstanding, op.WritesAt .global byte →
    Pipeline.Leaves Group waves op .global byte

/-- The rounds of the barrier, its waits, and the memory that they hand over. -/
def ClusterSyncExpected (Group : Type) [DecidableEq Group] (waves : Nat) : Prop :=
  ∀ {members : Nat} (program : Program) (run : Nat → Machine Group waves) (place : Nat) (site : Fin members → Group × Fin waves),
    ClusterRun program run place site →
    let arrived := landed run place site
    -- The counter has the arrivals, which come in rounds.
    (∀ n, Arrivals (arrived n) ∧ counter (run n) place = (∑ member, arrived n member) % 2 ^ 32) ∧
    (∀ member from' stop value s, WaitsFor program (waveAt (run from') (site member)) place members (arrived from' member) stop value s →
      -- A member passes its wait only after every member has arrived in the round.
      (∀ n, from' ≤ n → (∃ before, before ≤ n ∧ ClusterLeft run place site member from' before stop value s) ∨
        (waveAt (run n) (site member)).status = .running) ∧
      -- It does pass when every member has issued its arrival.
      (Machine.Fair program run →
        (∃ n, ∀ other, arrived from' member ≤ arrived n other + onWay place (waveAt (run n) (site other))) →
        ∃ n, ClusterLeft run place site member from' n stop value s)) ∧
    -- After that, memory has what each member had stored and written back before its arrival in the round, and a read that adds 0 returns it.
    ∀ round n other, 0 < round → round ≤ arrived n other → ∃ since < n,
      arrived since other + 1 = round ∧ (waveAt (run since) (site other)).outstanding = [] ∧
      (∃ one addr size, program (waveAt (run since) (site other)).pc = some (arriveInstr one addr, size)) ∧
      ∀ t, since ≤ t → (∀ byte, (run since).Settled byte → Untouched run since t byte →
        (run t).global byte = (run since).global byte ∧ (run t).Settled byte) ∧
        ∀ (r : Regs) (dst blank addr offset next : Nat), (∀ lane : Fin 64, r.exec[lane] = true → (r.vgpr blank)[lane] = 0) →
          ∃ op location, r.locate (.global addr offset) = some location ∧
            (Instr.atomic .add (some dst) (.global addr offset) blank 0).effect r next = .memory .vm op ∧
            ∀ g i rest result, (run t).Allows g op result → ∀ (lane : Fin 64) word, r.exec[lane] = true →
              (location.address 0)[lane] = some word → (∀ k < 4, (run since).Settled (word + k) ∧ Untouched run since t (word + k)) →
                ((((run t).complete g i op rest result).wave g i).regs.vgpr dst)[lane] = (run since).global.read word

end AMDGPU.Lowering.Rows
