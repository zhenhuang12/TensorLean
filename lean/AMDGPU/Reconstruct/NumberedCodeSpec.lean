import AMDGPU.Lowering.Instr.ArriveRowSpec
import AMDGPU.Lowering.Instr.WarpBarrierSpec

/-! Expected statements for the code of `barrier.sync id` and `barrier.arrive id` without a thread count.

Each warp has a word of LDS, as in `WarpBarrierExpected`. A warp that arrives looks at the words of all warps, one after the other. If none is
below its own, its last round is over and it adds 1 to its word. Else it has arrived in this round before, and its word stays. Then it waits
until each word is at least its own. A warp that ends first sets all bits of its word. All looks are atomic operations, so they
do not race with the changes.

One lane acts for the warp, which is alone in its wave. -/

namespace AMDGPU.Lowering.Rows

variable {Group : Type} [DecidableEq Group] {waves : Nat}

/-- VGPRs: `blank` holds 0, `value` and `addr` are temporaries. SGPRs: `mine` gets the word of the warp, `low` and `s` are temporaries. The
words start at the constant `base`. -/
structure WarpRegs where
  blank : Nat
  value : Nat
  addr : Nat
  mine : Nat
  low : Nat
  s : Nat
  base : Nat

namespace WarpRegs

structure Apart (c : WarpRegs) : Prop where
  value : c.value ≠ c.blank
  addr : c.addr ≠ c.blank
  words : c.value ≠ c.addr
  high : c.value ≠ c.addr + 1
  mine : c.mine < execReg
  low : c.low < execReg
  s : c.s < execReg
  mineLow : c.mine ≠ c.low
  mineS : c.mine ≠ c.s
  lowS : c.low ≠ c.s

variable (c : WarpRegs)

/-- The word of a warp. -/
def place (warp : Nat) : Nat := c.base + 4 * warp

def aim (warp : Nat) : List Instr := [.vop1 .mov c.addr (.scalar (.lit (BitVec.ofNat 32 (c.place warp))))]

/-- `dst` gets the word of a warp. -/
def look (dst warp : Nat) : List Instr :=
  c.aim warp ++ ([.atomic .add (some c.value) (.lds c.addr 0) c.blank 0, waitAll] ++ [.readfirstlane dst c.value])

/-- `low` gets the lowest word. -/
def scan (warps : Nat) : List Instr := (List.range warps).flatMap fun other => c.look c.s other ++ [.sop2 .minU32 c.low (.reg c.low) (.reg c.s)]

/-- Add 1 to the word of the warp if `low` is no less than `mine`. -/
def count (warp : Nat) : List Instr :=
  [.scmp .ltU32 (.reg c.low) (.reg c.mine), .scselect32 c.s (.lit 0) (.lit 1), .sop2 .addU32 c.mine (.reg c.mine) (.reg c.s),
    .vop1 .mov c.value (.scalar (.reg c.s))] ++ c.aim warp ++ [.atomic .add none (.lds c.addr 0) c.value 0, waitAll]

def arrive (warps warp : Nat) : List Instr :=
  c.look c.mine warp ++ ([.smov c.low (.reg c.mine)] ++ (c.scan warps ++ c.count warp))

/-- Before the warp ends. -/
def leave (warp : Nat) : List Instr :=
  [.vop1 .mov c.value (.scalar (.lit (-1)))] ++ c.aim warp ++ [.atomic .or none (.lds c.addr 0) c.value 0, waitAll]

/-- One turn of the wait for a warp. -/
def turn : List Instr :=
  [.atomic .add (some c.value) (.lds c.addr 0) c.blank 0, waitAll, .readfirstlane c.s c.value, .sop2 .subU32 c.s (.reg c.s) (.lit 0),
    .scmp .ltU32 (.reg c.s) (.reg c.mine)]

/-- The wait for the warps of the list is placed from `pc` to `stop`. -/
def Waits (program : Program) : List Nat → Nat → Nat → Prop
  | [], pc, stop => pc = stop
  | other :: rest, pc, stop => ∃ top branch offset size, PlacedAt program pc (c.aim other) top ∧ PlacedAt program top c.turn branch ∧
      program branch = some (.cbranch .scc1 offset, size) ∧ ((branch + size : Nat) + offset).toNat = top ∧
      Waits program rest (branch + size) stop

/-- The word of a warp in LDS. -/
def word (m : Machine Group waves) (g : Group) (warp : Nat) : Nat := ((m.lds g).read (c.place warp)).toNat

/-- A lane that acts for the warp. -/
structure Acts (r : Regs) (lane : Fin 64) : Prop where
  one : ∀ other : Fin 64, r.exec[other] = decide (other = lane)
  blank : (r.vgpr c.blank)[lane] = 0

end WarpRegs

/-- Instructions take space, as all decoded ones do. -/
def Positive (program : Program) : Prop := ∀ pc entry, program pc = some entry → 0 < entry.2

/-- The bytes of a word belong to `own`. -/
def Owns (own : Space → Nat → Prop) (space : Space) (place : Nat) : Prop := ∀ k < 4, own space (place + k)

/-- No step makes a word smaller, as in `WarpBarrierExpected`: a warp only adds 1 to its word or sets all bits. -/
def Grows (c : WarpRegs) (program : Program) (g : Group) (warps : Nat) (start : Machine Group waves) : Prop :=
  ∀ m m', start.Reachable program m → m.Step program m' → ∀ warp < warps, c.word m g warp ≤ c.word m' g warp

/-- The arrival, with any steps of others in between. Nobody else writes the word of the warp. In one step, from `before` to `after`, its
word becomes `arriveWord` of the words at that time, and every other byte of LDS stays. This is the step in which
`WarpBarrierExpected` has the warp arrive. At the end `mine` has the word. -/
def ArriveCodeExpected (Group : Type) [DecidableEq Group] (waves : Nat) : Prop :=
  ∀ (program : Program) (g : Group) (i : Fin waves) (own : Space → Nat → Prop) (start : Machine Group waves) (c : WarpRegs)
    (warps warp : Nat) (lane : Fin 64), c.Apart → warp < warps → c.place warps ≤ 2 ^ 32 → Owns own .lds (c.place warp) →
    c.Acts (start.wave g i).regs lane → Grows c program g warps start → c.word start g warp + 1 < 2 ^ 32 →
    Performs program g i own (c.arrive warps warp) start fun m => ∃ before after, Takes program start m before after ∧
      c.word before g warp = c.word start g warp ∧ c.word after g warp = arriveWord warps (c.word before g) warp ∧
      (∀ byte, byte < c.place warp ∨ c.place warp + 4 ≤ byte → after.lds g byte = before.lds g byte) ∧
      (∀ h, h ≠ g → after.lds h = before.lds h) ∧ after.global = before.global ∧ c.word m g warp = c.word after g warp ∧
      ((m.wave g i).regs.sgpr c.mine).toNat = c.word after g warp ∧
      Keeps (start.wave g i).regs (m.wave g i).regs [c.value, c.addr] [c.mine, c.low, c.s]

/-- The end of a warp. -/
def LeaveCodeExpected (Group : Type) [DecidableEq Group] (waves : Nat) : Prop :=
  ∀ (program : Program) (g : Group) (i : Fin waves) (own : Space → Nat → Prop) (start : Machine Group waves) (c : WarpRegs)
    (warps warp : Nat) (lane : Fin 64), c.Apart → warp < warps → c.place warps ≤ 2 ^ 32 →
    c.Acts (start.wave g i).regs lane →
    Performs program g i own (c.leave warp) start fun m => ∃ before after, Takes program start m before after ∧
      c.word after g warp = endedWord ∧
      (∀ byte, byte < c.place warp ∨ c.place warp + 4 ≤ byte → after.lds g byte = before.lds g byte) ∧
      (∀ h, h ≠ g → after.lds h = before.lds h) ∧ after.global = before.global

/-- The wave is behind the wait at step `n`, and every word is at least the ticket. -/
structure Past (c : WarpRegs) (run : Nat → Machine Group waves) (g : Group) (i : Fin waves) (warps ticket from' stop n : Nat) : Prop where
  after : from' ≤ n
  rests : Rests g i stop (run n)
  words : ∀ other < warps, ticket ≤ c.word (run n) g other
  keeps : Keeps ((run from').wave g i).regs ((run n).wave g i).regs [c.value, c.addr] [c.s]

/-- The wait. The words only grow. The wave never passes before every word is at least its ticket, which by `WarpBarrierExpected`
is when the round of its arrival has ended. In a fair run it passes once that holds. -/
def WaitCodeExpected (Group : Type) [DecidableEq Group] (waves : Nat) : Prop :=
  ∀ (program : Program) (g : Group) (i : Fin waves) (run : Nat → Machine Group waves) (c : WarpRegs) (warps ticket from' pc stop : Nat)
    (lane : Fin 64), c.Apart → c.place warps ≤ 2 ^ 32 → c.Waits program (List.range warps) pc stop →
    (∀ k, (run k).Step program (run (k + 1))) →
    (∀ k, from' ≤ k → ∀ other < warps, c.word (run k) g other ≤ c.word (run (k + 1)) g other) →
    Rests g i pc (run from') → c.Acts ((run from').wave g i).regs lane →
    (((run from').wave g i).regs.sgpr c.mine).toNat = ticket →
    (∀ n, from' ≤ n → (∃ before ≤ n, Past c run g i warps ticket from' stop before) ∨ ((run n).wave g i).status = .running) ∧
    (Machine.Fair program run → (∃ reached, ∀ n, reached ≤ n → ∀ other < warps, ticket ≤ c.word (run n) g other) →
      ∃ n, Past c run g i warps ticket from' stop n)

/-- The whole of `barrier.sync id`. The wave arrives in one step, from `before` to `after`, and goes on only when every word is at least the
one that it has then, so when the round of this arrival has ended. In a fair run it goes on once its word is the lowest for good. -/
def NumberedBarrierExpected (Group : Type) [DecidableEq Group] (waves : Nat) : Prop :=
  ∀ (program : Program) (g : Group) (i : Fin waves) (own : Space → Nat → Prop) (run : Nat → Machine Group waves) (c : WarpRegs)
    (warps warp from' pc top stop : Nat) (lane : Fin 64), c.Apart → warp < warps → c.place warps ≤ 2 ^ 32 → Owns own .lds (c.place warp) →
    PlacedAt program pc (c.arrive warps warp) top → c.Waits program (List.range warps) top stop →
    (∀ k, (run k).Step program (run (k + 1))) →
    (∀ k, from' ≤ k → (run (k + 1)).wave g i = (run k).wave g i → OwnSame own g (run k) (run (k + 1))) →
    Grows c program g warps (run from') → Rests g i pc (run from') → c.Acts ((run from').wave g i).regs lane →
    c.word (run from') g warp + 1 < 2 ^ 32 →
    let behind (n : Nat) : Prop := from' ≤ n ∧ Rests g i stop (run n) ∧
      Keeps ((run from').wave g i).regs ((run n).wave g i).regs [c.value, c.addr] [c.mine, c.low, c.s] ∧
      ∃ before after, Takes program (run from') (run n) before after ∧ c.word before g warp = c.word (run from') g warp ∧
        c.word after g warp = arriveWord warps (c.word before g) warp ∧
        (∀ byte, byte < c.place warp ∨ c.place warp + 4 ≤ byte → after.lds g byte = before.lds g byte) ∧
        ∀ other < warps, c.word after g warp ≤ c.word (run n) g other
    (∀ n, from' ≤ n → (∃ before ≤ n, behind before) ∨ ((run n).wave g i).status = .running) ∧
    (Machine.Fair program run → (∃ reached, ∀ n, reached ≤ n → ∀ other < warps, c.word (run n) g warp ≤ c.word (run n) g other) → ∃ n, behind n)

end AMDGPU.Lowering.Rows
