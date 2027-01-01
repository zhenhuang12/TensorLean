import AMDGPU.Lowering.Instr.CountBarrierSpec
import AMDGPU.Reconstruct.HandOffSpec

/-!
`barrier.sync id, count` and `barrier.arrive id, count` in a run of the machine. `CountBarrierExpected` is about a word that counts
arrivals. Here the arrivals are those of the run: the operations of `DS_INC_U32` at the word that waves have issued and that have
completed. The program uses the word for nothing else. That the word counts them, one at a time, is proved.
-/

namespace AMDGPU.Lowering.Rows

variable {Group : Type} [DecidableEq Group] {waves : Nat}

/-- The operation that the arrival of a row issues, from one lane, at the word `place` with `period` counts. -/
def IsArrival (place period : Nat) (op : Pending) : Prop :=
  ∃ (r : Regs) (old limit addr next : Nat) (lane : Fin 64), (∀ other : Fin 64, r.exec[other] = decide (other = lane)) ∧
    (r.vgpr limit)[lane] = BitVec.ofNat 32 (period - 1) ∧ ((r.vgpr addr)[lane]).toNat = place ∧
    (Instr.atomic .inc (some old) (.lds addr 0) limit 0).effect r next = .memory .lgkm op

open Classical in
/-- How many arrivals of a wave have not reached the word. -/
noncomputable def underWay (place period : Nat) (w : Wave) : Nat := (w.outstanding.filter fun op => decide (IsArrival place period op)).length

/-- How many arrivals of each wave of the workgroup have reached the word after `n` steps. -/
noncomputable def arrivedBy (run : Nat → Machine Group waves) (g : Group) (place period : Nat) : Nat → Fin waves → Nat
  | 0, _ => 0
  | n + 1, i => arrivedBy run g place period n i +
      (underWay place period ((run n).wave g i) - underWay place period ((run (n + 1)).wave g i))

/-- The arrivals of all waves. -/
noncomputable def arrivedIn (run : Nat → Machine Group waves) (g : Group) (place period n : Nat) : Nat :=
  ∑ i, arrivedBy run g place period n i

/-- A run in which the workgroup uses the word as the barrier. -/
structure CountRun (program : Program) (run : Nat → Machine Group waves) (g : Group) (place period : Nat) : Prop where
  steps : ∀ k, (run k).Step program (run (k + 1))
  /-- The word starts at 0. -/
  start : (((run 0).lds g).read place).toNat = 0 ∧ ∀ i, underWay place period ((run 0).wave g i) = 0
  /-- The program uses the word only for arrivals, and to read it with operations that leave it. -/
  own : ∀ n i, ∀ op ∈ ((run n).wave g i).outstanding, IsArrival place period op ∨
    ∀ byte, place ≤ byte → byte < place + 4 → Pipeline.Leaves Group waves op .lds byte

/-- The word has the arrivals of the run, which reach it one at a time. -/
def CountTotalExpected (Group : Type) [DecidableEq Group] (waves : Nat) : Prop :=
  ∀ (program : Program) (run : Nat → Machine Group waves) (g : Group) (place period : Nat), 1 < period → period ≤ 2 ^ 32 →
    CountRun program run g place period → ∀ n,
      (((run n).lds g).read place).toNat = arrivedIn run g place period n % period ∧
      (arrivedIn run g place period (n + 1) = arrivedIn run g place period n ∨
        arrivedIn run g place period (n + 1) = arrivedIn run g place period n + 1)

/-- The whole row in such a run. The wave is inside the row until it is behind it, and then, for `barrier.sync`, the round of its
arrival has ended: the arrivals of all warps have filled the group of `expected` to which its own belongs. In a fair run it gets
there, if for `barrier.sync` the round ends and the wave then does not fall `period` arrivals behind while it waits. -/
def CountRowExpected (Group : Type) [DecidableEq Group] (waves : Nat) : Prop :=
  ∀ (program : Program) (run : Nat → Machine Group waves) (g : Group) (i : Fin waves) (c : CountRegs) (sync : Bool)
    (m expected place from' pc stop : Nat) (lane : Fin 64),
    let r := ((run from').wave g i).regs
    let arrivals := arrivedIn run g place (2 ^ m * expected)
    let behind := Behind run arrivals g i c sync expected from' stop
    CountRun program run g place (2 ^ m * expected) →
    c.Placed program sync m pc stop → c.Apart → 0 < m → 0 < expected → 2 ^ m * expected ≤ 2 ^ 32 →
    ((run from').wave g i).status = .running → ((run from').wave g i).pc = pc →
    (∀ op ∈ ((run from').wave g i).outstanding, ∀ (q : Regs) views, (q.setAll (op.loaded views)).exec = q.exec ∧
      (q.setAll (op.loaded views)).sgpr c.expected = q.sgpr c.expected ∧
      ∀ register ∈ [c.blank, c.limit, c.addr], (q.setAll (op.loaded views)).vgpr register = q.vgpr register) →
    (∀ other : Fin 64, r.exec[other] = decide (other = lane)) → (r.vgpr c.blank)[lane] = 0 →
    (r.vgpr c.limit)[lane] = BitVec.ofNat 32 (2 ^ m * expected - 1) → ((r.vgpr c.addr)[lane]).toNat = place →
    (r.sgpr c.expected).toNat = expected →
    (∀ n, from' ≤ n → (∃ before, before ≤ n ∧ behind before) ∨
      ((run n).wave g i).status = .running ∧ ∃ passed, passed <+: c.code sync m ∧
        PlacedAt program pc passed ((run n).wave g i).pc) ∧
    (Machine.Fair program run →
      (sync = true → ∀ t, Arrives run arrivals g i from' t → (∀ n, n ≤ t → ¬behind n) →
        ∃ n, t < n ∧ (arrivals t / expected + 1) * expected ≤ arrivals n ∧ ∀ k, n ≤ k → (∀ j, j ≤ k → ¬behind j) →
          arrivals k < arrivals t / expected * expected + 2 ^ m * expected) →
      ∃ n, behind n)

end AMDGPU.Lowering.Rows
