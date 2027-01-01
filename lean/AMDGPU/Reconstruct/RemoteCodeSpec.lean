import AMDGPU.Lowering.Instr.PhaseSpec
import AMDGPU.Lowering.Instr.PollSpec
import AMDGPU.Lowering.Instr.WarpBarrierSpec
import AMDGPU.Reconstruct.WordCodeSpec

/-! Expected statements for the operations of PTX that reach other workgroups and end with an arrival at an mbarrier: the copy between the shared memories
of two CTAs of a cluster (`AsyncOp.smemCopy`, with `mapa` for the address), and `clusterlaunchcontrol.try_cancel` (`AsyncOp.clcCancel`).

No wave can reach the LDS of another workgroup, and neither target has a copy engine. So two waves do a copy: the sender, in the workgroup of the source,
copies the words to a buffer in global memory and adds 1 to the word `sent`. The receiver, in the workgroup of the destination, waits
for that, copies the words to its LDS, and arrives at the mbarrier. The issuer of PTX needs no help from the other CTA. Here the program of that
workgroup has to have the code of the receiver.

One lane acts for each of them, which is alone in its wave. The size is any number of words, where PTX takes multiples of 16 bytes. -/

namespace AMDGPU.Lowering.Rows

variable {Group : Type} [DecidableEq Group] {waves : Nat}

/-- `one` holds 1 and `limit` the limit of the phase of the mbarrier. -/
structure RemoteRegs extends WordRegs where
  one : Nat
  limit : Nat

/-- Where the data are: the source and the destination in the LDS of the two workgroups, the buffer and `sent` in global memory, and the mbarrier
in the LDS of the destination. -/
structure RemotePlaces where
  src : Nat
  buffer : Nat
  sent : Nat
  dst : Nat
  bar : Nat
  words : Nat

/-- The bytes of `words` words from a place on. -/
def Words (space : Space) (place words : Nat) (space' : Space) (byte : Nat) : Prop := space' = space ∧ place ≤ byte ∧ byte < place + 4 * words

namespace RemoteRegs

variable (c : RemoteRegs) (p : RemotePlaces)

structure Apart : Prop where
  words : c.toWordRegs.Apart
  kept : ∀ register ∈ [c.one, c.limit], register ∉ [c.addr, c.addr + 1, c.value]

/-- Everything has room, and the bytes that are written are apart from those that are still needed. -/
structure Legal : Prop where
  src : p.src + 4 * p.words ≤ 2 ^ 32
  buffer : p.buffer + 4 * p.words ≤ 2 ^ 64
  sent : p.sent + 4 ≤ 2 ^ 64
  dst : p.dst + 4 * p.words ≤ 2 ^ 32
  bar : p.bar + 4 ≤ 2 ^ 32
  apart : p.sent + 4 ≤ p.buffer ∨ p.buffer + 4 * p.words ≤ p.sent
  apart' : p.bar + 4 ≤ p.dst ∨ p.dst + 4 * p.words ≤ p.bar

/-- Arrive at the mbarrier, as `arriveCode` after the wait for what came before. -/
def arrive (bar : Nat) : List Instr := c.aim .lds bar ++ [.atomic .inc none (.lds c.addr 0) c.limit 0, waitAll]

def send : List Instr := c.copy (.lds, p.src) (.global, p.buffer) p.words ++ (c.aim .global p.sent ++ [.atomic .add none (.global c.addr 0) c.one 0, waitAll])

def Receives (program : Program) (pc stop : Nat) : Prop := ∃ middle, c.Waits program p.sent pc middle ∧
  PlacedAt program middle (c.copy (.global, p.buffer) (.lds, p.dst) p.words ++ c.arrive p.bar) stop

/-- One lane acts for the warp. -/
structure Ready (r : Regs) (lane : Fin 64) : Prop where
  words : c.toWordRegs.Ready r lane
  one : (r.vgpr c.one)[lane] = 1

end RemoteRegs

/-- What both may assume of each other and of all others. Until the sender is past its code, nobody else writes the source, the buffer and `sent`. From then
until the receiver is past its code, nobody writes the buffer. The total of `sent` was `round` when the sender began, for any `round`. While the receiver waits
it is less than `2 ^ 31` away from `round + 1`, as the next copies over this buffer come after this one. Until the receiver is past its code, nobody else
writes the destination. Others may arrive at the mbarrier. -/
structure RemoteRules (p : RemotePlaces) (run : Nat → Machine Group waves) (sender receiver : Group × Fin waves) (total : Nat → Nat)
    (round goSend goTake stopSend stopTake : Nat) : Prop where
  sends : ∀ k, goSend ≤ k → (run (k + 1)).wave sender.1 sender.2 = (run k).wave sender.1 sender.2 →
    (∀ b, goSend < b → b ≤ k → ¬Rests sender.1 sender.2 stopSend (run b)) →
    OwnSame (fun space byte => Words .lds p.src p.words space byte ∨ Words .global p.buffer p.words space byte ∨ WordAt .global p.sent space byte)
      sender.1 (run k) (run (k + 1))
  held : ∀ k b, goSend < b → b ≤ k → Rests sender.1 sender.2 stopSend (run b) →
    (∀ b', goTake < b' → b' ≤ k → ¬Rests receiver.1 receiver.2 stopTake (run b')) →
    ∀ w < p.words, (run (k + 1)).global.read (p.buffer + 4 * w) = (run k).global.read (p.buffer + 4 * w)
  totals : Totals run p.sent total
  /-- Only atomic operations change the buffer, so every workgroup finds its last words. -/
  buffer : ∀ w < p.words, Clean run 0 .global (p.buffer + 4 * w)
  sent : total goSend = round
  near : ∀ k, goTake ≤ k → (∀ b, goTake < b → b ≤ k → ¬Rests receiver.1 receiver.2 stopTake (run b)) → NearCount (total k) (round + 1)
  takes : ∀ k, goTake ≤ k → (run (k + 1)).wave receiver.1 receiver.2 = (run k).wave receiver.1 receiver.2 →
    (∀ b, goTake < b → b ≤ k → ¬Rests receiver.1 receiver.2 stopTake (run b)) →
    OwnSame (Words .lds p.dst p.words) receiver.1 (run k) (run (k + 1))

/-- At step `t` the mbarrier gets one arrival, and nothing else changes in memory. -/
structure ArrivesAt (g : Group) (bar expected : Nat) (before after : Machine Group waves) : Prop where
  word : ∀ phase : Phase, phase.Valid → phase.tx = 0 → phase.expected = expected → ((before.lds g).read bar).toNat = phase.word →
    ((after.lds g).read bar).toNat = (phase.arrive 1).word
  other : ∀ byte, byte < bar ∨ bar + 4 ≤ byte → after.lds g byte = before.lds g byte
  groups : ∀ h, h ≠ g → after.lds h = before.lds h
  global : after.global = before.global

/-- `cp.async.bulk` between two CTAs. The sender goes on whatever the receiver does. The receiver is past its code only after one step in which it arrives at the
mbarrier, and in that step the destination has the words that the source had when the sender began. In a fair run both get past their code. -/
def RemoteCopyExpected (Group : Type) [DecidableEq Group] (waves : Nat) : Prop :=
  ∀ (program : Program) (run : Nat → Machine Group waves) (c c' : RemoteRegs) (p : RemotePlaces) (total : Nat → Nat) (sender receiver : Group × Fin waves)
    (round expected goSend goTake pcSend pcTake stopSend stopTake : Nat) (laneSend laneTake : Fin 64),
    c.Apart → c'.Apart → RemoteRegs.Legal p → Positive program →
    PlacedAt program pcSend (c.send p) stopSend → c'.Receives p program pcTake stopTake → (∀ k, (run k).Step program (run (k + 1))) →
    Rests sender.1 sender.2 pcSend (run goSend) → c.Ready ((run goSend).wave sender.1 sender.2).regs laneSend →
    Rests receiver.1 receiver.2 pcTake (run goTake) → c'.Ready ((run goTake).wave receiver.1 receiver.2).regs laneTake →
    (((run goTake).wave receiver.1 receiver.2).regs.vgpr c'.limit)[laneTake] = phaseLimit expected →
    (((run goTake).wave receiver.1 receiver.2).regs.sgpr c'.want).toNat = (round + 1) % 2 ^ 32 →
    RemoteRules p run sender receiver total round goSend goTake stopSend stopTake →
    let taken (b : Nat) : Prop := Rests receiver.1 receiver.2 stopTake (run b) ∧ ∃ t, goSend < t ∧ goTake ≤ t ∧ t < b ∧
      ArrivesAt receiver.1 p.bar expected (run t) (run (t + 1)) ∧
      ∀ w < p.words, ((run t).lds receiver.1).read (p.dst + 4 * w) = ((run goSend).lds sender.1).read (p.src + 4 * w)
    (∀ k, goSend ≤ k → (∃ b, goSend ≤ b ∧ b ≤ k ∧ Rests sender.1 sender.2 stopSend (run b)) ∨ ((run k).wave sender.1 sender.2).status = .running) ∧
    (∀ k, goTake ≤ k → (∃ b ≤ k, taken b) ∨ ((run k).wave receiver.1 receiver.2).status = .running) ∧
    (Machine.Fair program run → (∃ b, goSend ≤ b ∧ Rests sender.1 sender.2 stopSend (run b)) ∧ ∃ b, taken b)

/-- `mapa`: an address of the cluster has the rank of the CTA above bit 24. Here the rank picks the channel of a pair of workgroups and the lower bits the
place in LDS. The two numbers give the address back, and different addresses differ in one of them. -/
def MapaExpected : Prop :=
  ∀ a rank : Nat, let mapped := rank * 2 ^ 24 + a % 2 ^ 24
    mapped / 2 ^ 24 = rank ∧ mapped % 2 ^ 24 = a % 2 ^ 24 ∧
    ∀ a' rank', rank' * 2 ^ 24 + a' % 2 ^ 24 = mapped ↔ rank' = rank ∧ a' % 2 ^ 24 = a % 2 ^ 24

/-! ### `try_cancel` -/

/-- The answer to a request: the number of the cluster, 1 if there is such a cluster, and two words 0. PTX leaves the 16 bytes open
(`Launch.clcResponse`), and only needs that they can be told apart. -/
def answerWord (clusters number : Nat) (word : Nat) : Word :=
  match word with
  | 0 => BitVec.ofNat 32 number
  | 1 => if number < clusters then 1 else 0
  | _ => 0

/-- `query_cancel`: the cluster of an answer. -/
def decodeAnswer (word : Nat → Word) : Option Nat := if word 1 = 1 then some (word 0).toNat else none

/-- Different outcomes have different answers, and `query_cancel` gives the outcome. -/
def AnswerExpected : Prop :=
  ∀ clusters number, number < 2 ^ 32 → decodeAnswer (answerWord clusters number) = if number < clusters then some number else none

/-- Take a number from the counter of the launch, which only atomic operations change, write the answer to the LDS of the workgroup, and arrive at the mbarrier. -/
def RemoteRegs.request (c : RemoteRegs) (counter clusters dst bar : Nat) : List Instr :=
  (c.aim .global counter ++ [.atomic .add (some c.value) (.global c.addr 0) c.one 0, waitAll]) ++
    (([.readfirstlane c.t c.value, .scmp .ltU32 (.reg c.t) (.lit (BitVec.ofNat 32 clusters)), .scselect32 c.want (.lit 1) (.lit 0)] ++
      c.store .lds dst c.value) ++
      (([.vop1 .mov c.value (.scalar (.reg c.want))] ++ c.store .lds (dst + 4) c.value) ++
        (c.store .lds (dst + 8) c.blank ++ (c.store .lds (dst + 12) c.blank ++ c.arrive bar))))

/-- `clusterlaunchcontrol.try_cancel` of one CTA. In one step the wave takes the number that the counter has, and in a later one it arrives at the mbarrier, when the
answer is in LDS. By `ClaimsExpected` each number comes once. `MulticastExpected` sends the answer on to the other CTAs of the
cluster. `ClaimSpec` has what this cannot do: a cluster whose number was taken still starts. -/
def TryCancelExpected (Group : Type) [DecidableEq Group] (waves : Nat) : Prop :=
  ∀ (program : Program) (g : Group) (i : Fin waves) (run : Nat → Machine Group waves) (c : RemoteRegs) (place clusters dst bar expected from' pc stop : Nat)
    (lane : Fin 64), c.Apart → c.want < execReg → Positive program → place + 4 ≤ 2 ^ 64 → dst + 16 ≤ 2 ^ 32 → bar + 4 ≤ 2 ^ 32 →
    (bar + 4 ≤ dst ∨ dst + 16 ≤ bar) → clusters < 2 ^ 32 → PlacedAt program pc (c.request place clusters dst bar) stop →
    (∀ k, (run k).Step program (run (k + 1))) → Rests g i pc (run from') → c.Ready ((run from').wave g i).regs lane →
    (((run from').wave g i).regs.vgpr c.limit)[lane] = phaseLimit expected → Clean run from' .global place →
    (∀ k, from' ≤ k → (run (k + 1)).wave g i = (run k).wave g i → (∀ b, from' < b → b ≤ k → ¬Rests g i stop (run b)) →
      OwnSame (Words .lds dst 4) g (run k) (run (k + 1))) →
    let answered (b : Nat) : Prop := Rests g i stop (run b) ∧ ∃ claim t, from' ≤ claim ∧ claim < t ∧ t < b ∧
      (run (claim + 1)).lds = (run claim).lds ∧ counter (run (claim + 1)) place = (counter (run claim) place + 1) % 2 ^ 32 ∧
      (∀ byte, byte < place ∨ place + 4 ≤ byte → (run (claim + 1)).global byte = (run claim).global byte) ∧
      ArrivesAt g bar expected (run t) (run (t + 1)) ∧
      ∀ word < 4, ((run t).lds g).read (dst + 4 * word) = answerWord clusters (counter (run claim) place) word
    (∀ k, from' ≤ k → (∃ b ≤ k, answered b) ∨ ((run k).wave g i).status = .running) ∧ (Machine.Fair program run → ∃ b, answered b)

end AMDGPU.Lowering.Rows
