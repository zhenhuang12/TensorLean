import AMDGPU.Lowering.Instr.AmongSpec
import AMDGPU.Lowering.Instr.MemoryRowsSpec
import AMDGPU.Lowering.Instr.SyncSpec
import AMDGPU.Semantics.MachineRun
import Mathlib.Algebra.BigOperators.Fin

/-!
`barrier.cluster.arrive` and `barrier.cluster.wait` through a counter in global memory, the scheme of
`workgroup_barrier.hpp` in Composable Kernel. `inc` is a barrier of the workgroup followed by an atomic
`+ 1` in one lane. `wait_lt` reads the counter in one lane until it has the number of arrivals, and then
passes a barrier of the workgroup. One counter serves all rounds: it is the number of all arrivals modulo
2 ^ 32, and the wait for round `round` is for `(round + 1) * count` arrivals. Composable Kernel compares the
two numbers. The loop here looks at the sign of their difference, so it also works after the counter wraps.

Composable Kernel reads with a relaxed atomic load. A plain load of the machine may return an old value
of the vector L1 cache forever, so the loop here reads with an atomic operation that adds 0.
-/

namespace AMDGPU.Lowering.Rows

variable {Group : Type} [DecidableEq Group] {waves : Nat}

/-- The word at an address in global memory. -/
def counter (m : Machine Group waves) (place : Nat) : Nat := (m.global.read place).toNat

/-- One turn of the wait: the register `blank` holds 0, `value` gets the counter, `s` its distance to the
limit. -/
def pollTurn (blank value addr s : Nat) (limit : SSrc) : List Instr :=
  [.atomic .add (some value) (.global addr 0) blank 0, waitAll, .readfirstlane s value,
    .sop2 .subU32 s (.reg s) limit, .scmp .ltI32 (.reg s) (.lit 0)]

/-- The loop at `top`, closed by a branch back while the counter is below the limit. -/
def PollAt (program : Program) (top stop blank value addr s : Nat) (limit : SSrc) : Prop :=
  ∃ branch offset size, PlacedAt program top (pollTurn blank value addr s limit) branch ∧
    program branch = some (.cbranch .scc1 offset, size) ∧ ((branch + size : Nat) + offset).toNat = top ∧
    branch + size = stop

/-- The registers of the loop. The words `blank` and `addr` are read in every turn. -/
def PollRegs (blank value addr s : Nat) (limit : SSrc) : Prop :=
  value ≠ blank ∧ value ≠ addr ∧ value ≠ addr + 1 ∧ s < execReg ∧ limit ≠ .reg s

/-- The wave is about to read the counter at `place`, in one lane. -/
structure PollReady (w : Wave) (blank addr place : Nat) (lane : Fin 64) : Prop where
  running : w.status = .running
  idle : w.outstanding = []
  one : ∀ other : Fin 64, w.regs.exec[other] = decide (other = lane)
  blank : (w.regs.vgpr blank)[lane] = 0
  place : ((w.regs.vgpr (addr + 1))[lane] ++ (w.regs.vgpr addr)[lane]).toNat = place

/-- The wave has left the loop at step `n`. Between `from'` and `n` there were enough arrivals. -/
def PollLeft (run : Nat → Machine Group waves) (g : Group) (i : Fin waves) (from' n stop value s : Nat)
    (arrivals : Nat → Nat) (enough : Nat) : Prop :=
  let w := (run n).wave g i
  from' ≤ n ∧ w.pc = stop ∧ w.status = .running ∧ w.outstanding = [] ∧
    Keeps ((run from').wave g i).regs w.regs [value] [s] ∧
    ∃ seen, from' ≤ seen ∧ seen ≤ n ∧ enough ≤ arrivals seen

/-- `arrivals` counts without a bound what the counter at `place` counts modulo `2 ^ 32`. Until the wave has
left the loop, their number is less than `2 ^ 31` away from `enough`. `RoundsExpected` shows this for the rounds
of a barrier. -/
structure Counts (run : Nat → Machine Group waves) (place enough from' : Nat) (arrivals : Nat → Nat)
    (left : Nat → Prop) : Prop where
  counter : ∀ k, from' ≤ k → counter (run k) place = arrivals k % 2 ^ 32
  /-- Every workgroup finds the counter of the machine, since only atomic operations change it. -/
  settled : ∀ k, from' ≤ k → ∀ byte, place ≤ byte → byte < place + 4 → (run k).Settled byte
  near : ∀ k, from' ≤ k → (∀ n, n ≤ k → ¬left n) → enough < arrivals k + 2 ^ 31 ∧ arrivals k < enough + 2 ^ 31

/-- The wave passes the loop only after there were enough arrivals, whatever the other waves do. In a fair
execution it does pass when there are enough arrivals from some step on. The limit is their number modulo
`2 ^ 32`. -/
def PollExpected (Group : Type) [DecidableEq Group] (waves : Nat) : Prop :=
  ∀ (program : Program) (top stop blank value addr s place enough : Nat) (limit : SSrc) (lane : Fin 64)
    (run : Nat → Machine Group waves) (arrivals : Nat → Nat) (g : Group) (i : Fin waves) (from' : Nat),
    let left := fun n => PollLeft run g i from' n stop value s arrivals enough
    PollAt program top stop blank value addr s limit → PollRegs blank value addr s limit →
    (((run from').wave g i).regs.ssrc limit).toNat = enough % 2 ^ 32 →
    Machine.Trace program run → Counts run place enough from' arrivals left →
    ((run from').wave g i).pc = top → PollReady ((run from').wave g i) blank addr place lane →
    (∀ n, from' ≤ n → (∃ before, before ≤ n ∧ left before) ∨
      ((run n).wave g i).status = .running ∧
        ∃ passed, passed <+: pollTurn blank value addr s limit ∧ PlacedAt program top passed ((run n).wave g i).pc) ∧
    (Machine.Fair program run → (∃ reached, ∀ n, reached ≤ n → enough ≤ arrivals n) → ∃ n, left n)

/-- The arrivals of the workgroups of a cluster at its barrier, `rounds member` for each. A workgroup arrives
again only after it has waited, so when there were enough arrivals for its last round. -/
inductive Arrivals {members : Nat} : (Fin members → Nat) → Prop where
  | start : Arrivals fun _ => 0
  | arrive {rounds} (member : Fin members) : Arrivals rounds → rounds member * members ≤ ∑ other, rounds other →
      Arrivals (Function.update rounds member (rounds member + 1))

/-- The wait of a member for its last round. The number of arrivals is enough exactly when every member has
arrived in that round, which is when `PtxSem` has completed it, and it is never more than `members` away. -/
def RoundsExpected : Prop :=
  ∀ {members : Nat} (rounds : Fin members → Nat), Arrivals rounds → ∀ member : Fin members,
    let enough := rounds member * members
    let arrivals := ∑ other, rounds other
    (enough ≤ arrivals ↔ ∀ other, rounds member ≤ rounds other) ∧
      enough ≤ arrivals + members ∧ arrivals ≤ enough + members ∧
      ∀ other, rounds other ≤ rounds member + 1

/-- `barrier.cluster.arrive` after the barrier of the workgroup (`BarrierExpected`): in the one active lane
the atomic adds 1 to the counter in one step, and changes nothing else. The workgroup has to find
the counter of the machine, which it does if no other workgroup has a store to it that is not written back. -/
def ArriveExpected (Group : Type) [DecidableEq Group] (waves : Nat) : Prop :=
  ∀ (r : Regs) (one addr place next : Nat) (lane : Fin 64),
    (∀ other : Fin 64, r.exec[other] = decide (other = lane)) → (r.vgpr one)[lane] = 1 →
    ((r.vgpr (addr + 1))[lane] ++ (r.vgpr addr)[lane]).toNat = place →
    ∃ op, (Instr.atomic .add none (.global addr 0) one 0).effect r next = .memory .vm op ∧
      ∀ (m : Machine Group waves) (g : Group) (i : Fin waves) (rest : Wave) (result : Completion),
        m.Allows g op result → (∀ byte, place ≤ byte → byte < place + 4 → m.Current g byte) →
        let m' := m.complete g i op rest result
        counter m' place = (counter m place + 1) % 2 ^ 32 ∧
          (∀ byte, byte < place ∨ place + 4 ≤ byte → m'.global byte = m.global byte) ∧
          m'.lds = m.lds ∧ (m'.wave g i).regs = rest.regs

end AMDGPU.Lowering.Rows
