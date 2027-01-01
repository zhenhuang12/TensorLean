import AMDGPU.Lowering.Instr.ArriveRowSpec
import AMDGPU.Lowering.Instr.PollSpec

/-!
`barrier.sync id, count` and `barrier.arrive id, count` as one row: the arrival, the start of its round, and the wait.

PTX gives the thread count with each instruction. All arrivals of one round must have the same count, and the next round may
have another one. `HistoryExpected` shows that the arrivals with one count then form a barrier of their own. So each pair of
an id and a count has a word of LDS. It counts its arrivals modulo `period = 2 ^ m * expected`, where a round has
`expected = count / 32` arrivals.

`DS_INC_U32` with the limit `period - 1` arrives and returns the count before. The code subtracts the remainder of the
division by `expected`, which gives the count at the start of the round. Then the warp waits while the word is still in that
round. `barrier.arrive` ends after the arrival.

One lane acts for the warp, which `elect.sync` picks. The warp is alone in its wave, so that it can wait while other warps go on.
-/

namespace AMDGPU.Lowering.Rows

/-! ### The barrier of PTX -/

/-- A barrier of PTX as `PtxSem.Semantics.BarRound`, with the number of rounds that have ended. -/
structure Rounds where
  warps : List Nat := []
  count : Option Nat := none
  ended : Nat := 0

/-- A warp arrives with a thread count. In a round that has begun with another count this is undefined. A round that is complete is
reset before the next arrival, since `CTAConfig.early` holds back an arrival until then. -/
def Rounds.arrive (state : Rounds) (arrival : Nat × Nat) : Option Rounds :=
  if state.warps ≠ [] ∧ state.count ≠ some arrival.2 then none
  else if arrival.2 ≤ 32 * (state.warps ++ [arrival.1]).length then some { ended := state.ended + 1 }
  else some { state with warps := state.warps ++ [arrival.1], count := some arrival.2 }

/-- The barrier after some arrivals, each a warp and a thread count. -/
def Rounds.after (arrivals : List (Nat × Nat)) : Option Rounds := arrivals.foldlM Rounds.arrive {}

/-- The arrivals with the thread count `count`. -/
def withCount (arrivals : List (Nat × Nat)) (count : Nat) : Nat := (arrivals.filter (·.2 = count)).length

/-- The round of an arrival has ended exactly when the arrivals with its own count have filled the group of `count / 32` of them
to which it belongs. Arrivals with other counts do not matter. -/
def HistoryExpected : Prop :=
  ∀ (before later : List (Nat × Nat)) (warp count : Nat) (state state' : Rounds),
    (∀ arrival ∈ before ++ (warp, count) :: later, 0 < arrival.2 ∧ arrival.2 % 32 = 0) →
    Rounds.after before = some state → Rounds.after (before ++ (warp, count) :: later) = some state' →
    (state.ended < state'.ended ↔
      (withCount before count / (count / 32) + 1) * (count / 32) ≤ withCount (before ++ (warp, count) :: later) count)

/-! ### The code -/

/-- VGPRs: `blank` holds 0, `limit` the last count of the word, `addr` its address, and `old` is a temporary. SGPRs: `expected` holds
the arrivals of a round, and `s`, `t` and `base` are temporaries. -/
structure CountRegs where
  blank : Nat
  limit : Nat
  addr : Nat
  old : Nat
  expected : Nat
  s : Nat
  t : Nat
  base : Nat

structure CountRegs.Apart (c : CountRegs) : Prop where
  blank : c.old ≠ c.blank
  addr : c.old ≠ c.addr
  high : c.old ≠ c.addr + 1
  s : c.s < execReg
  t : c.t < execReg
  base : c.base < execReg
  expectedS : c.expected ≠ c.s
  expectedT : c.expected ≠ c.t
  expectedBase : c.expected ≠ c.base
  sT : c.s ≠ c.t
  sBase : c.s ≠ c.base
  tBase : c.t ≠ c.base

/-- Take `s` modulo `expected`, if `s` is below `2 ^ m * expected`. Each turn subtracts a multiple if that does not wrap around. -/
def CountRegs.remainder (c : CountRegs) : Nat → List Instr
  | 0 => []
  | m + 1 => [.sop2 .lshlB32 c.t (.reg c.expected) (.lit (BitVec.ofNat 32 m)), .sop2 .subU32 c.t (.reg c.s) (.reg c.t),
      .sop2 .minU32 c.s (.reg c.s) (.reg c.t)] ++ c.remainder m

/-- `base` gets the count at the start of the round. -/
def CountRegs.origin (c : CountRegs) (m : Nat) : List Instr :=
  [.readfirstlane c.s c.old, .smov c.base (.reg c.s)] ++ c.remainder m ++ [.sop2 .subU32 c.base (.reg c.base) (.reg c.s)]

/-- Read the word, and compare its distance to the start of the round. -/
def CountRegs.turn (c : CountRegs) : List Instr :=
  [.atomic .add (some c.old) (.lds c.addr 0) c.blank 0, waitAll, .readfirstlane c.s c.old,
    .sop2 .subU32 c.s (.reg c.s) (.reg c.base), .scmp .ltU32 (.reg c.s) (.reg c.expected)]

/-- The instructions up to the branch that closes the wait. -/
def CountRegs.code (c : CountRegs) (sync : Bool) (m : Nat) : List Instr :=
  arriveCode (some c.old) c.limit c.addr ++ if sync then c.origin m ++ c.turn else []

/-- The row is placed from `pc` to `stop`. -/
def CountRegs.Placed (c : CountRegs) (program : Program) (sync : Bool) (m pc stop : Nat) : Prop :=
  if sync then ∃ top branch offset size,
    PlacedAt program pc (arriveCode (some c.old) c.limit c.addr ++ c.origin m) top ∧ PlacedAt program top c.turn branch ∧
      program branch = some (.cbranch .scc1 offset, size) ∧ ((branch + size : Nat) + offset).toNat = top ∧ branch + size = stop
  else PlacedAt program pc (arriveCode (some c.old) c.limit c.addr) stop

/-! ### The row -/

variable {Group : Type} [DecidableEq Group] {waves : Nat}

/-- At step `t` the arrival of the wave takes effect. Every earlier operation of the wave is complete then. `arrivals` counts the
arrivals of all warps at the word. -/
structure Arrives (run : Nat → Machine Group waves) (arrivals : Nat → Nat) (g : Group) (i : Fin waves) (from' t : Nat) :
    Prop where
  after : from' ≤ t
  before : ((run t).wave g i).outstanding.length = 1
  complete : ((run (t + 1)).wave g i).outstanding = []
  counts : arrivals (t + 1) = arrivals t + 1

/-- At step `n` the wave is behind the row. It has arrived at step `t`. For `barrier.sync` the round of that arrival has ended. Only
the temporaries have changed since the earlier operations of the wave were complete, at step `settled`. -/
def Behind (run : Nat → Machine Group waves) (arrivals : Nat → Nat) (g : Group) (i : Fin waves) (c : CountRegs) (sync : Bool)
    (expected from' stop n : Nat) : Prop :=
  Rests g i stop (run n) ∧ ∃ settled t, from' ≤ settled ∧ settled ≤ t ∧ t < n ∧ Arrives run arrivals g i from' t ∧
    ((run settled).wave g i).outstanding = [] ∧ Keeps ((run settled).wave g i).regs ((run n).wave g i).regs [c.old] [c.s, c.t, c.base] ∧
    (sync = true → ∃ seen, t < seen ∧ seen ≤ n ∧ (arrivals t / expected + 1) * expected ≤ arrivals seen)

/-- The wave starts with any operations outstanding that leave the operands alone. The word counts the arrivals of all warps, one
at a time. `CountRowExpected` derives this from the run.

The wave is inside the row until it is behind it, so it never passes a barrier whose round has not ended. In a fair run it
gets behind the row, for `barrier.sync` if its round ends and the wave, while it still waits after that, does not fall a whole `period`
behind. A wave that is not served for that many arrivals finds the word of its own round again. -/
def CountBarrierExpected (Group : Type) [DecidableEq Group] (waves : Nat) : Prop :=
  ∀ (program : Program) (g : Group) (i : Fin waves) (run : Nat → Machine Group waves) (arrivals : Nat → Nat) (c : CountRegs)
    (sync : Bool) (m expected place from' pc stop : Nat) (lane : Fin 64),
    let r := ((run from').wave g i).regs
    let behind := Behind run arrivals g i c sync expected from' stop
    c.Placed program sync m pc stop → c.Apart → 0 < m → 0 < expected → 2 ^ m * expected ≤ 2 ^ 32 →
    (∀ k, (run k).Step program (run (k + 1))) →
    ((run from').wave g i).status = .running → ((run from').wave g i).pc = pc →
    (∀ op ∈ ((run from').wave g i).outstanding, ∀ (q : Regs) views, (q.setAll (op.loaded views)).exec = q.exec ∧
      (q.setAll (op.loaded views)).sgpr c.expected = q.sgpr c.expected ∧
      ∀ register ∈ [c.blank, c.limit, c.addr], (q.setAll (op.loaded views)).vgpr register = q.vgpr register) →
    (∀ other : Fin 64, r.exec[other] = decide (other = lane)) → (r.vgpr c.blank)[lane] = 0 →
    (r.vgpr c.limit)[lane] = BitVec.ofNat 32 (2 ^ m * expected - 1) → ((r.vgpr c.addr)[lane]).toNat = place →
    (r.sgpr c.expected).toNat = expected →
    (∀ k, from' ≤ k → (((run k).lds g).read place).toNat = arrivals k % (2 ^ m * expected) ∧
      (arrivals (k + 1) = arrivals k ∨ arrivals (k + 1) = arrivals k + 1)) →
    (∀ n, from' ≤ n → (∃ before, before ≤ n ∧ behind before) ∨
      ((run n).wave g i).status = .running ∧ ∃ passed, passed <+: c.code sync m ∧
        PlacedAt program pc passed ((run n).wave g i).pc) ∧
    (Machine.Fair program run →
      (sync = true → ∀ t, Arrives run arrivals g i from' t → (∀ n, n ≤ t → ¬behind n) →
        ∃ n, t < n ∧ (arrivals t / expected + 1) * expected ≤ arrivals n ∧ ∀ k, n ≤ k → (∀ j, j ≤ k → ¬behind j) →
          arrivals k < arrivals t / expected * expected + 2 ^ m * expected) →
      ∃ n, behind n)

end AMDGPU.Lowering.Rows
