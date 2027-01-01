import AMDGPU.Lowering.Instr.WarpBarrierSpec
import AMDGPU.Reconstruct.WordCodeSpec

/-! Expected statements for the code of `barrier.sync id` and `barrier.arrive id` without a thread count, and of `barrier.cluster.arrive` and `barrier.cluster.wait`.

The warps are those of a workgroup, with words in LDS, or those of a cluster, with words in global memory. In both a round needs every warp that has not
ended. Each warp has a word: twice the number of rounds in which the warp has arrived, plus 1 once the warp has ended. The words may wrap. A
warp is behind another if it has not ended and its number is smaller, which the code sees from the sign of the difference of the two words. A warp
that arrives looks at the words of all warps, one after the other. If none is behind it, its last round is over and it adds 2 to its word. Else it has
arrived in this round before, and its word stays. Then it waits until no warp is behind it. All looks are atomic operations, so they do not race with
the changes.

One lane acts for the warp, which is alone in its wave. -/

namespace AMDGPU.Lowering.Rows

variable {Group : Type} [DecidableEq Group] {waves : Nat}

/-! ### Numbers of rounds -/

/-- No warp that is still there has a smaller number. -/
def AllAt (warps : Nat) (over : Nat → Prop) (level : Nat → Nat) (ticket : Nat) : Prop := ∀ other < warps, over other ∨ ticket ≤ level other

/-- The number of a warp after it arrives. If the round of its last arrival is still open, it has arrived in this round before, and
arriving twice changes nothing. -/
noncomputable def arriveLevel (warps : Nat) (over : Nat → Prop) (level : Nat → Nat) (warp : Nat) : Nat :=
  open Classical in if AllAt warps over level (level warp) then level warp + 1 else level warp

/-- The numbers stand for the barrier. -/
structure LevelsStand (warps : Nat) (round : WarpRound) (over : Nat → Prop) (level : Nat → Nat) : Prop where
  live : ∀ warp < warps, warp ∉ round.ended → ¬over warp ∧ level warp = if warp ∈ round.arrived then round.number + 1 else round.number
  ended : ∀ warp < warps, warp ∈ round.ended → over warp
  opened : ¬round.Done warps

/-- For any number of rounds. All numbers begin with 0. An arrival and the end of a warp each change what belongs to the warp. A warp that has arrived
and then has the number `ticket` finds no warp behind it exactly when the round of its arrival has ended. Until then the numbers of all warps
that are still there differ from `ticket` by at most 1. -/
def BarrierLevelsExpected : Prop :=
  ∀ (warps : Nat), 0 < warps →
    LevelsStand warps {} (fun _ => False) (fun _ => 0) ∧
    ∀ (round : WarpRound) (over : Nat → Prop) (level : Nat → Nat), LevelsStand warps round over level → ∀ warp < warps, warp ∉ round.ended →
      LevelsStand warps (round.arrive warps warp) over (Function.update level warp (arriveLevel warps over level warp)) ∧
      LevelsStand warps (round.exit warps warp) (fun other => over other ∨ other = warp) level ∧
      arriveLevel warps over level warp = round.number + 1 ∧
      ∀ ticket ≤ round.number + 1, (ticket = round.number + 1 → round.arrived ≠ []) →
        (AllAt warps over level ticket ↔ ticket ≤ round.number) ∧
          (round.number ≤ ticket → ∀ other < warps, ¬over other → level other ≤ ticket + 1 ∧ ticket ≤ level other + 1)

/-! ### The code -/

/-- `blank`, `addr`, `value` and `t` as in `WordRegs`. The SGPR `want` gets the word of the warp, and `low` and `flag` are temporaries. The
words start at the constant `base` of `space`. -/
structure WarpRegs extends WordRegs where
  low : Nat
  flag : Nat
  base : Nat
  space : Space := .lds

namespace WarpRegs

variable (c : WarpRegs)

def scalar : List Nat := [c.want, c.t, c.low, c.flag]

structure Apart : Prop where
  words : c.toWordRegs.Apart
  scalars : c.scalar.Nodup
  below : ∀ s ∈ c.scalar, s < execReg

/-- The word of a warp. -/
def place (warp : Nat) : Nat := c.base + 4 * warp

/-- The size of the space. -/
def room : Nat := match c.space with | .lds => 2 ^ 32 | .global => 2 ^ 64

/-- `t` has the word of a warp, and then is negative exactly if that warp is behind `want`. An ended warp has an odd word. -/
def gap : List Instr :=
  [.sop2 .andB32 c.flag (.reg c.t) (.lit 1), .sop2 .subU32 c.flag (.reg c.flag) (.lit 1), .sop2 .subU32 c.t (.reg c.t) (.reg c.want),
    .sop2 .andB32 c.t (.reg c.t) (.reg c.flag)]

/-- `t` gets negative exactly if the warp is behind. -/
def see (other : Nat) : List Instr := c.load c.space (c.place other) ++ ([.readfirstlane c.t c.value] ++ c.gap)

/-- `low` gets negative if the warp is behind. -/
def look (other : Nat) : List Instr := c.see other ++ [.sop2 .orB32 c.low (.reg c.low) (.reg c.t)]

def scan (warps : Nat) : List Instr := (List.range warps).flatMap c.look

/-- Add 2 to the word of the warp if nobody is behind. -/
def count (warp : Nat) : List Instr :=
  [.scmp .ltI32 (.reg c.low) (.lit 0), .scselect32 c.t (.lit 0) (.lit 2), .sop2 .addU32 c.want (.reg c.want) (.reg c.t),
    .vop1 .mov c.value (.scalar (.reg c.t))] ++ (c.aim c.space (c.place warp) ++ [.atomic .add none (wordAddress c.space c.addr) c.value 0, waitAll])

def arrive (warps warp : Nat) : List Instr :=
  c.load c.space (c.place warp) ++ ([.readfirstlane c.want c.value, .smov c.low (.lit 0)] ++ (c.scan warps ++ c.count warp))

/-- Before the warp ends. -/
def leave (warp : Nat) : List Instr :=
  [.vop1 .mov c.value (.scalar (.lit 1))] ++ (c.aim c.space (c.place warp) ++ [.atomic .or none (wordAddress c.space c.addr) c.value 0, waitAll])

/-- One turn of the wait for a warp. -/
def watch (other : Nat) : List Instr := c.see other ++ [.scmp .ltI32 (.reg c.t) (.lit 0)]

/-- The wait for the warps of the list is placed from `pc` to `stop`. -/
def Waits (program : Program) : List Nat → Nat → Nat → Prop
  | [], pc, stop => pc = stop
  | other :: rest, pc, stop => ∃ middle, LoopAt program pc (c.watch other) middle ∧ Waits program rest middle stop

/-- The word of a warp. -/
def word (m : Machine Group waves) (g : Group) (warp : Nat) : Nat := ((m.memory g c.space).read (c.place warp)).toNat

end WarpRegs

/-- What the words count. Each step adds at most 1 to a number, and adds nothing once the warp has ended. -/
structure Levels (c : WarpRegs) (run : Nat → Machine Group waves) (g : Group) (warps : Nat) (over : Nat → Nat → Prop) (level : Nat → Nat → Nat) : Prop where
  live : ∀ k, ∀ warp < warps, ¬over k warp → c.word (run k) g warp = 2 * level k warp % 2 ^ 32
  ended : ∀ k, ∀ warp < warps, over k warp → c.word (run k) g warp = (2 * level k warp + 1) % 2 ^ 32
  rises : ∀ k, ∀ warp < warps, level k warp ≤ level (k + 1) warp ∧ level (k + 1) warp ≤ level k warp + 1
  stays : ∀ k, ∀ warp < warps, over k warp → over (k + 1) warp ∧ level (k + 1) warp = level k warp
  /-- Only atomic operations change the words, so every workgroup finds their last values. -/
  clean : ∀ warp < warps, Clean run 0 c.space (c.place warp)

/-- The numbers of all warps that are still there are close to `ticket`. `BarrierLevelsExpected` has that they differ by at most 1. -/
def CloseTo (warps : Nat) (over : Nat → Prop) (level : Nat → Nat) (ticket : Nat) : Prop :=
  ∀ other < warps, ¬over other → level other < ticket + 2 ^ 29 ∧ ticket < level other + 2 ^ 29

/-- In step `t` the warp arrives: it gets the number that it should have by the numbers of all warps at that time. Nothing else changes. -/
structure WarpArrives (c : WarpRegs) (run : Nat → Machine Group waves) (g : Group) (warps warp : Nat) (over : Nat → Nat → Prop) (level : Nat → Nat → Nat)
    (t : Nat) : Prop where
  level : level (t + 1) warp = arriveLevel warps (over t) (level t) warp
  over : ¬over t warp ∧ ¬over (t + 1) warp
  other : ∀ byte, byte < c.place warp ∨ c.place warp + 4 ≤ byte → (run (t + 1)).memory g c.space byte = (run t).memory g c.space byte
  spaces : ∀ space ≠ c.space, (run (t + 1)).memory g space = (run t).memory g space
  groups : ∀ h, h ≠ g → (run (t + 1)).lds h = (run t).lds h

/-- All four registers of VGPRs and SGPRs that the code writes. -/
def WarpRegs.Kept (c : WarpRegs) (r r' : Regs) : Prop := Keeps r r' [c.addr, c.addr + 1, c.value] c.scalar

/-- The arrival, with any steps of others in between. Until the warp is past it, nobody else writes its word, and the numbers stay close. -/
def ArriveCodeExpected (Group : Type) [DecidableEq Group] (waves : Nat) : Prop :=
  ∀ (program : Program) (g : Group) (i : Fin waves) (run : Nat → Machine Group waves) (c : WarpRegs) (over : Nat → Nat → Prop) (level : Nat → Nat → Nat)
    (warps warp from' pc stop : Nat) (lane : Fin 64), c.Apart → Positive program → warp < warps → c.place warps ≤ c.room →
    PlacedAt program pc (c.arrive warps warp) stop → (∀ k, (run k).Step program (run (k + 1))) → Levels c run g warps over level →
    Rests g i pc (run from') → c.toWordRegs.Ready ((run from').wave g i).regs lane → ¬over from' warp →
    (∀ k, from' ≤ k → (∀ b, from' < b → b ≤ k → ¬Rests g i stop (run b)) → CloseTo warps (over k) (level k) (level from' warp) ∧
      ((run (k + 1)).wave g i = (run k).wave g i → OwnSame (WordAt c.space (c.place warp)) g (run k) (run (k + 1)))) →
    let past (n : Nat) : Prop := Rests g i stop (run n) ∧ c.Kept ((run from').wave g i).regs ((run n).wave g i).regs ∧
      (((run n).wave g i).regs.sgpr c.want).toNat = 2 * level n warp % 2 ^ 32 ∧
      ∃ t, from' ≤ t ∧ t < n ∧ level t warp = level from' warp ∧ WarpArrives c run g warps warp over level t ∧ level n warp = level (t + 1) warp
    (∀ n, from' ≤ n → (∃ b ≤ n, past b) ∨ ((run n).wave g i).status = .running) ∧ (Machine.Fair program run → ∃ n, past n)

/-- The end of a warp. In one step its word says that it has ended. -/
def LeaveCodeExpected (Group : Type) [DecidableEq Group] (waves : Nat) : Prop :=
  ∀ (program : Program) (g : Group) (i : Fin waves) (run : Nat → Machine Group waves) (c : WarpRegs) (over : Nat → Nat → Prop) (level : Nat → Nat → Nat)
    (warps warp from' pc stop : Nat) (lane : Fin 64), c.Apart → Positive program → warp < warps → c.place warps ≤ c.room →
    PlacedAt program pc (c.leave warp) stop → (∀ k, (run k).Step program (run (k + 1))) → Levels c run g warps over level →
    Rests g i pc (run from') → c.toWordRegs.Ready ((run from').wave g i).regs lane → ¬over from' warp →
    (∀ k, from' ≤ k → (∀ b, from' < b → b ≤ k → ¬Rests g i stop (run b)) → (run (k + 1)).wave g i = (run k).wave g i →
      OwnSame (WordAt c.space (c.place warp)) g (run k) (run (k + 1))) →
    let past (n : Nat) : Prop := Rests g i stop (run n) ∧ ∃ t, from' ≤ t ∧ t < n ∧ over (t + 1) warp ∧ level (t + 1) warp = level from' warp ∧
      (∀ byte, byte < c.place warp ∨ c.place warp + 4 ≤ byte → (run (t + 1)).memory g c.space byte = (run t).memory g c.space byte) ∧
      (∀ space ≠ c.space, (run (t + 1)).memory g space = (run t).memory g space) ∧ ∀ h, h ≠ g → (run (t + 1)).lds h = (run t).lds h
    (∀ n, from' ≤ n → (∃ b ≤ n, past b) ∨ ((run n).wave g i).status = .running) ∧ (Machine.Fair program run → ∃ n, past n)

/-- The wait. The wave never passes before no warp is behind its ticket, which by `BarrierLevelsExpected` is when the round of its
arrival has ended. In a fair run it passes once that holds. -/
def WaitCodeExpected (Group : Type) [DecidableEq Group] (waves : Nat) : Prop :=
  ∀ (program : Program) (g : Group) (i : Fin waves) (run : Nat → Machine Group waves) (c : WarpRegs) (over : Nat → Nat → Prop) (level : Nat → Nat → Nat)
    (warps ticket from' pc stop : Nat) (lane : Fin 64), c.Apart → Positive program → c.place warps ≤ c.room →
    c.Waits program (List.range warps) pc stop → (∀ k, (run k).Step program (run (k + 1))) → Levels c run g warps over level →
    Rests g i pc (run from') → c.toWordRegs.Ready ((run from').wave g i).regs lane →
    (((run from').wave g i).regs.sgpr c.want).toNat = 2 * ticket % 2 ^ 32 →
    (∀ k, from' ≤ k → (∀ b, from' < b → b ≤ k → ¬Rests g i stop (run b)) → CloseTo warps (over k) (level k) ticket) →
    let past (n : Nat) : Prop := from' ≤ n ∧ Rests g i stop (run n) ∧ AllAt warps (over n) (level n) ticket ∧
      c.Kept ((run from').wave g i).regs ((run n).wave g i).regs
    (∀ n, from' ≤ n → (∃ b ≤ n, past b) ∨ ((run n).wave g i).status = .running) ∧
    (Machine.Fair program run → (∃ reached, ∀ n, reached ≤ n → AllAt warps (over n) (level n) ticket) → ∃ n, past n)

/-- The whole of `barrier.sync id`. The wave arrives in one step and goes on only when no warp is behind the number that it has then, so when the round of
this arrival has ended. In a fair run it goes on once no warp is behind it for good. -/
def NumberedBarrierExpected (Group : Type) [DecidableEq Group] (waves : Nat) : Prop :=
  ∀ (program : Program) (g : Group) (i : Fin waves) (run : Nat → Machine Group waves) (c : WarpRegs) (over : Nat → Nat → Prop) (level : Nat → Nat → Nat)
    (warps warp from' pc top stop : Nat) (lane : Fin 64), c.Apart → Positive program → warp < warps → c.place warps ≤ c.room →
    PlacedAt program pc (c.arrive warps warp) top → c.Waits program (List.range warps) top stop →
    (∀ k, (run k).Step program (run (k + 1))) → Levels c run g warps over level →
    Rests g i pc (run from') → c.toWordRegs.Ready ((run from').wave g i).regs lane → ¬over from' warp →
    (∀ k, from' ≤ k → (∀ b, from' < b → b ≤ k → ¬Rests g i stop (run b)) → CloseTo warps (over k) (level k) (level from' warp) ∧
      ((run (k + 1)).wave g i = (run k).wave g i → OwnSame (WordAt c.space (c.place warp)) g (run k) (run (k + 1)))) →
    let past (n : Nat) : Prop := Rests g i stop (run n) ∧ c.Kept ((run from').wave g i).regs ((run n).wave g i).regs ∧
      ∃ t, from' ≤ t ∧ t < n ∧ level t warp = level from' warp ∧ WarpArrives c run g warps warp over level t ∧ AllAt warps (over n) (level n) (level (t + 1) warp)
    (∀ n, from' ≤ n → (∃ b ≤ n, past b) ∨ ((run n).wave g i).status = .running) ∧
    (Machine.Fair program run → (∃ reached, ∀ n, reached ≤ n → AllAt warps (over n) (level n) (level n warp)) → ∃ n, past n)

end AMDGPU.Lowering.Rows
