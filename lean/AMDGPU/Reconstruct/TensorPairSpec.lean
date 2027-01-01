import AMDGPU.Lowering.Instr.PollSpec
import AMDGPU.Reconstruct.TensorAllocSpec
import AMDGPU.Reconstruct.WordCodeSpec

/-! Expected statements for `tcgen05.alloc`, `tcgen05.dealloc` and `tcgen05.relinquish_alloc_permit` with `.cta_group::2`, which a warp of each
CTA of a pair does together.

PTX keeps the half of the warp that comes first until the warp of the other CTA comes, and then does the operation in both CTAs. Here the
warp of the odd CTA, the follower, says in the global word `ask` that it has come, and waits for the word `answer`. The warp of the even CTA,
the leader, waits for `ask`, does the operation, and answers. Both words grow by 512 with each operation of the two warps, and the answer also has
the first column, which is below 512. After an `alloc` each of the two warps stores the column to its own LDS, which the other cannot reach. PTX also
lets the first warp go on early (`pairEarly`). `PairedExpected` has the code that waits. In `EarlyExpected` and `CollectExpected` the follower goes on after its
arrival, does anything else, and takes the column later. The operation takes effect at any time in between. The leader, which does the operation, always waits.

One lane acts for each warp, which is alone in its wave. -/

namespace AMDGPU.Lowering.Rows

variable {Group : Type} [DecidableEq Group] {waves : Nat}

/-- The operations of the allocator. -/
inductive AllocOp | alloc | dealloc | relinquish
  deriving DecidableEq

/-- The registers of the allocator, `unit`, which holds 512, `target`, the address in LDS for the column, and the SGPR `want`, which holds 512 times the
number of this operation from 1 on, modulo `2 ^ 32`. The words of global memory have constant addresses. -/
structure PairRegs extends AllocRegs where
  unit : Nat
  target : Nat
  want : Nat
  ask : Nat
  answer : Nat
  columns : Nat

namespace PairRegs

variable (c : PairRegs)

structure Apart : Prop where
  alloc : c.toAllocRegs.Apart
  blank : c.addr ≠ c.blank ∧ c.addr + 1 ≠ c.blank
  kept : ∀ register ∈ [c.unit, c.target], register ∉ [c.addr, c.addr + 1, c.seen, c.fresh, c.old]
  want : c.want ∉ c.toAllocRegs.scalar
  words : ∀ place ∈ [c.ask, c.answer, c.columns], place < 2 ^ 64
  places : [c.ask, c.answer, c.columns].Pairwise fun a b => a + 4 ≤ b ∨ b + 4 ≤ a

/-- The registers of the code for single words. -/
def word : WordRegs := ⟨c.blank, c.addr, c.old, c.t, c.want⟩

/-- `addr` gets the address of a word. -/
def aim (place : Nat) : List Instr := c.word.aim .global place

/-- Wait until the word has come to `want`. `t` has how far it is past it. -/
def Awaits (program : Program) (place pc stop : Nat) : Prop := c.word.Waits program place pc stop

/-- Store the column in the SGPR `from'` to the address in LDS. -/
def deliver (from' : Nat) : List Instr := [.vop1 .mov c.fresh (.scalar (.reg from'))] ++ [.atomic .swap none (.lds c.target 0) c.fresh 0, waitAll]

/-- The follower says that it has come. -/
def arrival : List Instr := c.aim c.ask ++ [.atomic .add none (.global c.addr 0) c.unit 0, waitAll]

/-- The follower waits for the answer, which is as far past `want` as the column. -/
def Collects (program : Program) (op : AllocOp) (pc stop : Nat) : Prop := ∃ last, c.Awaits program c.answer pc last ∧
  PlacedAt program last (if op = .alloc then c.deliver c.t else []) stop

def Follows (program : Program) (op : AllocOp) (pc stop : Nat) : Prop := ∃ middle, PlacedAt program pc c.arrival middle ∧ c.Collects program op middle stop

/-- The operation in both CTAs. `best` has the first column after `alloc` and before `dealloc`. -/
def Works (program : Program) : AllocOp → Nat → Nat → Prop
  | .alloc, pc, stop => ∃ word, PlacedAt program pc (c.aim c.columns) word ∧ c.toAllocRegs.AllocAt program none word stop
  | .dealloc, pc, stop => PlacedAt program pc (c.aim c.columns ++ c.toAllocRegs.free none) stop
  | .relinquish, pc, stop => PlacedAt program pc [.smov c.best (.lit 0)] stop

/-- The leader waits for the follower, does the operation, and answers. -/
def Leads (program : Program) (op : AllocOp) (pc stop : Nat) : Prop := ∃ middle work last, c.Awaits program c.ask pc middle ∧
  c.Works program op middle work ∧
  PlacedAt program work (([.sop2 .addU32 c.t (.reg c.best) (.reg c.want), .vop1 .mov c.fresh (.scalar (.reg c.t))] ++ c.aim c.answer) ++
    [.atomic .swap none (.global c.addr 0) c.fresh 0, waitAll]) last ∧
  PlacedAt program last (if op = .alloc then c.deliver c.best else []) stop

/-- One lane acts for the warp. -/
structure Ready (r : Regs) (lane : Fin 64) (n round target : Nat) : Prop where
  one : ∀ other : Fin 64, r.exec[other] = decide (other = lane)
  blank : (r.vgpr c.blank)[lane] = 0
  unit : (r.vgpr c.unit)[lane] = 512
  target : ((r.vgpr c.target)[lane]).toNat = target
  count : (r.sgpr c.n).toNat = n
  want : (r.sgpr c.want).toNat = 512 * (round + 1) % 2 ^ 32

end PairRegs

/-- What the operation does to the live allocations, as `allocOp` with the ranks of the pair. `held` is the first column for `dealloc`. -/
def AllocOp.Does (op : AllocOp) (n held first : Nat) (live live' : Live) : Prop :=
  match op with
  | .alloc => Lowest live [false, true] n first ∧ live' = live.alloc [false, true] first n
  | .dealloc => first = held ∧ live' = live.dealloc [false, true] first n
  | .relinquish => live' = live

/-- The step at which the operation takes effect, after both warps have come. For `relinquish` any such step will do. -/
structure PairStep (c : PairRegs) (op : AllocOp) (run : Nat → Machine Group waves) (asked : Nat → Nat) (n held round t first : Nat) : Prop where
  came : 512 * (round + 1) ≤ asked t
  lds : op ≠ .relinquish → (run (t + 1)).lds = (run t).lds
  other : op ≠ .relinquish → ∀ byte, byte < c.columns ∨ c.columns + 4 ≤ byte → (run (t + 1)).global byte = (run t).global byte
  both : op ≠ .relinquish → ∀ live, Columns live (columnWord (run t) c.columns) → (op = .dealloc → ∀ rank, (held, n) ∈ live rank) →
    ∃ live', op.Does n held first live live' ∧ Columns live' (columnWord (run (t + 1)) c.columns)

/-- What the two warps may assume of each other and of all others. Until the leader is past the operation, only the leader writes `answer` and its
target. Until the follower is past it, only the follower writes `ask` and its target. `asked` and `answered` are the totals of the two words, which may wrap, and before the operation they are from the operation before.
`before` is the total of `ask` when the follower begins. Once the leader is past the operation, `answer` changes only after the follower has asked again. -/
structure PairRules (c : PairRegs) (run : Nat → Machine Group waves) (asked answered : Nat → Nat) (leader follower : Group × Fin waves) (round goLead goFollow stopLead stopFollow : Nat)
    (targetLead targetFollow before : Nat) : Prop where
  leads : ∀ k, goLead ≤ k → (run (k + 1)).wave leader.1 leader.2 = (run k).wave leader.1 leader.2 →
    (∀ b, goLead < b → b ≤ k → ¬Rests leader.1 leader.2 stopLead (run b)) →
    OwnSame (fun space byte => WordAt .global c.answer space byte ∨ WordAt .lds targetLead space byte) leader.1 (run k) (run (k + 1))
  follows : ∀ k, goFollow ≤ k → (run (k + 1)).wave follower.1 follower.2 = (run k).wave follower.1 follower.2 →
    (∀ b, goFollow < b → b ≤ k → ¬Rests follower.1 follower.2 stopFollow (run b)) →
    OwnSame (fun space byte => WordAt .global c.ask space byte ∨ WordAt .lds targetFollow space byte) follower.1 (run k) (run (k + 1))
  asks : Totals run c.ask asked
  answers : Totals run c.answer answered
  /-- Only atomic operations change the word of the columns. -/
  columns : Clean run 0 .global c.columns
  ask : asked goFollow = before
  answer : 512 * round ≤ answered goLead ∧ answered goLead < 512 * (round + 1)
  /-- While a warp waits, the word that it waits for is close to what it waits for, as the next operation takes both warps. -/
  nearAsk : ∀ k, goLead ≤ k → (∀ b, goLead < b → b ≤ k → ¬Rests leader.1 leader.2 stopLead (run b)) → NearCount (asked k) (512 * (round + 1))
  nearAnswer : ∀ k, goFollow ≤ k → (∀ b, goFollow < b → b ≤ k → ¬Rests follower.1 follower.2 stopFollow (run b)) →
    NearCount (answered k) (512 * (round + 1))
  held : ∀ k b, goLead < b → b ≤ k → Rests leader.1 leader.2 stopLead (run b) → 512 * (round + 1) ≤ answered k →
    asked k ≤ 512 * (round + 1) → counter (run (k + 1)) c.answer = counter (run k) c.answer

/-- The operations with `.cta_group::2`. Either both warps are still waiting or at work, or there was one step at which the operation took effect in both
CTAs, after both warps had come. Each warp is past the operation only after that step, and after `alloc` with the first column in its target. In a fair
run both get past it. An `alloc` needs for this that the word of the columns in the end stays and has room. -/
def PairedExpected (Group : Type) [DecidableEq Group] (waves : Nat) : Prop :=
  ∀ (program : Program) (run : Nat → Machine Group waves) (c : PairRegs) (op : AllocOp) (asked answered : Nat → Nat)
    (leader follower : Group × Fin waves)
    (n held round goLead goFollow pcLead pcFollow stopLead stopFollow targetLead targetFollow : Nat) (laneLead laneFollow : Fin 64),
    c.Apart → Positive program → ValidColumns n → c.Leads program op pcLead stopLead → c.Follows program op pcFollow stopFollow →
    (∀ k, (run k).Step program (run (k + 1))) →
    Rests leader.1 leader.2 pcLead (run goLead) → c.Ready ((run goLead).wave leader.1 leader.2).regs laneLead n round targetLead →
    Rests follower.1 follower.2 pcFollow (run goFollow) →
    c.Ready ((run goFollow).wave follower.1 follower.2).regs laneFollow n round targetFollow →
    held < 512 → (op = .dealloc → (((run goLead).wave leader.1 leader.2).regs.sgpr c.best).toNat = held) →
    PairRules c run asked answered leader follower round goLead goFollow stopLead stopFollow targetLead targetFollow (512 * round) →
    let past (wave : Group × Fin waves) (stop target first k : Nat) : Prop := Rests wave.1 wave.2 stop (run k) ∧
      (op = .alloc → (((run k).lds wave.1).read target).toNat = first)
    (((∀ k, goLead ≤ k → ((run k).wave leader.1 leader.2).status = .running) ∧
        ∀ k, goFollow ≤ k → ((run k).wave follower.1 follower.2).status = .running) ∨
      ∃ t first, goLead ≤ t ∧ goFollow ≤ t ∧ PairStep c op run asked n held round t first ∧
        (∀ k, goLead ≤ k → (∃ b ≤ k, t < b ∧ past leader stopLead targetLead first b) ∨ ((run k).wave leader.1 leader.2).status = .running) ∧
        ∀ k, goFollow ≤ k → (∃ b ≤ k, t < b ∧ past follower stopFollow targetFollow first b) ∨ ((run k).wave follower.1 follower.2).status = .running) ∧
    (Machine.Fair program run → (op = .alloc → ∃ reached, ∀ k, reached ≤ k → columnWord (run k) c.columns = columnWord (run reached) c.columns ∧
        Roomy none n (columnWord (run k) c.columns) ∧ ∃ live, Columns live (columnWord (run k) c.columns)) →
      ∃ t first, goLead ≤ t ∧ goFollow ≤ t ∧ PairStep c op run asked n held round t first ∧
        (∃ b, goLead ≤ b ∧ t < b ∧ past leader stopLead targetLead first b) ∧ ∃ b, goFollow ≤ b ∧ t < b ∧ past follower stopFollow targetFollow first b)

/-- `pairEarly`: the arrival of the follower alone. The warp is past it after a few steps of its own, whether the leader has come or not. -/
def EarlyExpected (Group : Type) [DecidableEq Group] (waves : Nat) : Prop :=
  ∀ (program : Program) (run : Nat → Machine Group waves) (c : PairRegs) (asked : Nat → Nat) (follower : Group × Fin waves) (n round go pc stop target : Nat)
    (lane : Fin 64), c.Apart → Positive program → PlacedAt program pc c.arrival stop → (∀ k, (run k).Step program (run (k + 1))) →
    Rests follower.1 follower.2 pc (run go) → c.Ready ((run go).wave follower.1 follower.2).regs lane n round target →
    Totals run c.ask asked → asked go = 512 * round →
    (∀ k, go ≤ k → (run (k + 1)).wave follower.1 follower.2 = (run k).wave follower.1 follower.2 →
      (∀ b, go < b → b ≤ k → ¬Rests follower.1 follower.2 stop (run b)) → OwnSame (WordAt .global c.ask) follower.1 (run k) (run (k + 1))) →
    let past (b : Nat) : Prop := go ≤ b ∧ Rests follower.1 follower.2 stop (run b) ∧ asked b = 512 * (round + 1) ∧
      c.Ready ((run b).wave follower.1 follower.2).regs lane n round target
    (∀ k, go ≤ k → (∃ b ≤ k, past b) ∨ ((run k).wave follower.1 follower.2).status = .running) ∧ (Machine.Fair program run → ∃ b, past b)

/-- The rest of the operation, for a follower that arrived earlier and takes the column now. The operation may have taken effect before. The registers that
the wait needs have to be as they were, and nobody has arrived since. -/
def CollectExpected (Group : Type) [DecidableEq Group] (waves : Nat) : Prop :=
  ∀ (program : Program) (run : Nat → Machine Group waves) (c : PairRegs) (op : AllocOp) (asked answered : Nat → Nat)
    (leader follower : Group × Fin waves)
    (n held round goLead goFollow pcLead pcFollow stopLead stopFollow targetLead targetFollow : Nat) (laneLead laneFollow : Fin 64),
    c.Apart → Positive program → ValidColumns n → c.Leads program op pcLead stopLead → c.Collects program op pcFollow stopFollow →
    (∀ k, (run k).Step program (run (k + 1))) →
    Rests leader.1 leader.2 pcLead (run goLead) → c.Ready ((run goLead).wave leader.1 leader.2).regs laneLead n round targetLead →
    Rests follower.1 follower.2 pcFollow (run goFollow) →
    c.Ready ((run goFollow).wave follower.1 follower.2).regs laneFollow n round targetFollow →
    held < 512 → (op = .dealloc → (((run goLead).wave leader.1 leader.2).regs.sgpr c.best).toNat = held) →
    PairRules c run asked answered leader follower round goLead goFollow stopLead stopFollow targetLead targetFollow (512 * (round + 1)) →
    let past (wave : Group × Fin waves) (stop target first k : Nat) : Prop := Rests wave.1 wave.2 stop (run k) ∧
      (op = .alloc → (((run k).lds wave.1).read target).toNat = first)
    (((∀ k, goLead ≤ k → ((run k).wave leader.1 leader.2).status = .running) ∧
        ∀ k, goFollow ≤ k → ((run k).wave follower.1 follower.2).status = .running) ∨
      ∃ t first, goLead ≤ t ∧ PairStep c op run asked n held round t first ∧
        (∀ k, goLead ≤ k → (∃ b ≤ k, t < b ∧ past leader stopLead targetLead first b) ∨ ((run k).wave leader.1 leader.2).status = .running) ∧
        ∀ k, goFollow ≤ k → (∃ b ≤ k, t < b ∧ past follower stopFollow targetFollow first b) ∨ ((run k).wave follower.1 follower.2).status = .running) ∧
    (Machine.Fair program run → (op = .alloc → ∃ reached, ∀ k, reached ≤ k → columnWord (run k) c.columns = columnWord (run reached) c.columns ∧
        Roomy none n (columnWord (run k) c.columns) ∧ ∃ live, Columns live (columnWord (run k) c.columns)) →
      ∃ t first, goLead ≤ t ∧ PairStep c op run asked n held round t first ∧
        (∃ b, goLead ≤ b ∧ t < b ∧ past leader stopLead targetLead first b) ∧ ∃ b, goFollow ≤ b ∧ t < b ∧ past follower stopFollow targetFollow first b)

end AMDGPU.Lowering.Rows
