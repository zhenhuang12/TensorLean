import AMDGPU.Lowering.Instr.NamedBarrierSpec
import AMDGPU.Lowering.Instr.PollSpec
import AMDGPU.Lowering.Instr.SwapLoopSpec

/-!
The wait of `barrier.sync id, count` as a whole row. A word of LDS counts the arrivals at the barrier modulo `period`, a
multiple of the arrivals of one round. `DS_INC_U32` with the limit `period - 1` is one arrival (`ArriveRowExpected`), and gives
the warp the count before its own. The multiple of `expected` below that count is where its round began, and the warp waits
while the count is still in that round. In contrast to the parity of `testCode`, this also ends if later rounds are complete
before the warp looks.

One lane waits for its warp. A wave with several warps waits for one after the other.
-/

namespace AMDGPU.Lowering.Rows

variable {Group : Type} [DecidableEq Group] {waves : Nat}

/-- One turn of the wait: `value` gets the count, and `s` its distance to `base`, the count at the start of the round. -/
def roundTurn (blank value addr s expected : Nat) (base : SSrc) : List Instr :=
  [.atomic .add (some value) (.lds addr 0) blank 0, waitAll, .readfirstlane s value, .sop2 .subU32 s (.reg s) base,
    .scmp .ltU32 (.reg s) (.lit (BitVec.ofNat 32 expected))]

/-- The number of arrivals at a barrier, in all rounds together. -/
def BarRound.total (state : Nat × BarRound) : Nat := state.1 * (state.2.count / 32) + state.2.warps.length

/-- A round between two arrivals: it is not complete. -/
structure BarRound.Open (state : Nat × BarRound) : Prop where
  positive : 0 < state.2.count
  whole : state.2.count % 32 = 0
  few : 32 * state.2.warps.length < state.2.count

/-- For every thread count of PTX: an arrival adds 1 to the number of arrivals. Its quotient by the arrivals of a round is the
number of the round, so the count at the start of the round is that of the last arrival without the remainder. A warp that
arrived in round `number` may go on exactly when that number of arrivals is passed by those of a round. -/
def RoundTotalExpected : Prop :=
  ∀ (state : Nat × BarRound) (warp : Nat), BarRound.Open state →
    let expected := state.2.count / 32
    BarRound.Open (BarRound.arrive state warp) ∧ (BarRound.arrive state warp).2.count = state.2.count ∧
      BarRound.total (BarRound.arrive state warp) = BarRound.total state + 1 ∧
      BarRound.total state - BarRound.total state % expected = state.1 * expected ∧
      ∀ number, (number < state.1 ↔ (number + 1) * expected ≤ BarRound.total state)

/-- The wait. `state k` is the barrier of PTX at step `k`, and the warp arrived in round `number`. It passes the loop only after
that round has ended, whatever the other waves do. In a fair run it passes when the round has ended. The other warps do fewer
than `period` arrivals between two looks, which `near` asks for the time of the wait. -/
def RoundWaitExpected (Group : Type) [DecidableEq Group] (waves : Nat) : Prop :=
  ∀ (program : Program) (top stop blank value addr s place period number expected : Nat) (base : SSrc) (lane : Fin 64)
    (run : Nat → Machine Group waves) (state : Nat → Nat × BarRound) (g : Group) (i : Fin waves) (from' : Nat),
    let left := fun n =>
      let w := (run n).wave g i
      from' ≤ n ∧ w.pc = stop ∧ w.status = .running ∧ w.outstanding = [] ∧
        Keeps ((run from').wave g i).regs w.regs [value] [s] ∧ ∃ seen, from' ≤ seen ∧ seen ≤ n ∧ number < (state seen).1
    (∃ branch offset size, PlacedAt program top (roundTurn blank value addr s expected base) branch ∧
      program branch = some (.cbranch .scc1 offset, size) ∧ ((branch + size : Nat) + offset).toNat = top ∧ branch + size = stop) →
    PollRegs blank value addr s base → 0 < expected → expected ∣ period → 0 < period → period ≤ 2 ^ 32 → expected < 2 ^ 32 →
    (((run from').wave g i).regs.ssrc base).toNat = number * expected % period →
    (∀ k, (run k).Step program (run (k + 1))) →
    (∀ k, from' ≤ k → BarRound.Open (state k) ∧ (state k).2.count = 32 * expected ∧ number ≤ (state k).1 ∧
      (((run k).lds g).read place).toNat = BarRound.total (state k) % period) →
    (∀ k, from' ≤ k → (∀ n, n ≤ k → ¬left n) → BarRound.total (state k) < number * expected + period) →
    Rests g i top (run from') → (∀ other : Fin 64, ((run from').wave g i).regs.exec[other] = decide (other = lane)) →
    (((run from').wave g i).regs.vgpr blank)[lane] = 0 → ((((run from').wave g i).regs.vgpr addr)[lane]).toNat = place →
    (∀ n, from' ≤ n → (∃ before, before ≤ n ∧ left before) ∨ ((run n).wave g i).status = .running) ∧
      (Machine.Fair program run → (∃ reached, ∀ n, reached ≤ n → number < (state n).1) → ∃ n, left n)

/-- The arrival of one warp, by one lane, with `period - 1` in the register `limit`: in one step the count goes up by 1, and
`old` gets the count before. Nothing else in LDS changes. The wave waits before it for its earlier operations, as `arriveCode`
does. -/
def RoundArriveExpected (Group : Type) [DecidableEq Group] (waves : Nat) : Prop :=
  ∀ (r : Regs) (old limit addr place period next : Nat) (lane : Fin 64), 0 < period → period ≤ 2 ^ 32 →
    (∀ other : Fin 64, r.exec[other] = decide (other = lane)) → (r.vgpr limit)[lane] = BitVec.ofNat 32 (period - 1) →
    ((r.vgpr addr)[lane]).toNat = place →
    ∃ op, (Instr.atomic .inc (some old) (.lds addr 0) limit 0).effect r next = .memory .lgkm op ∧
      ∀ (m : Machine Group waves) (g : Group) (i : Fin waves) (rest : Wave) (result : Completion),
        m.Allows g op result →
        let m' := m.complete g i op rest result
        (∀ total, ((m.lds g).read place).toNat = total % period →
          ((m'.lds g).read place).toNat = (total + 1) % period ∧ (((m'.wave g i).regs.vgpr old)[lane]).toNat = total % period) ∧
          (∀ byte, byte < place ∨ place + 4 ≤ byte → m'.lds g byte = m.lds g byte) ∧
          (∀ h, h ≠ g → m'.lds h = m.lds h) ∧ m'.global = m.global ∧ Keeps rest.regs (m'.wave g i).regs [old] []

/-- The count before the arrival gives the start of the round: without its remainder it is the operand `base` of
`RoundWaitExpected`. -/
def RoundBaseExpected : Prop :=
  ∀ (state : Nat × BarRound) (expected period : Nat), BarRound.Open state → state.2.count = 32 * expected → expected ∣ period →
    let old := BarRound.total state % period
    old - old % expected = state.1 * expected % period

end AMDGPU.Lowering.Rows
