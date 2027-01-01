import AMDGPU.Reconstruct.RemoteCodeSpec

/-! Expected statement for `clusterlaunchcontrol.try_cancel.multicast`: one workgroup of a cluster takes the number, and the answer reaches all of them, each with one
arrival at its own mbarrier.

The workgroup that asks runs `request` for its own LDS, and then `send` with the 16 bytes of the answer as the source. One buffer and one word `sent` serve all others.
Each other workgroup runs the code of a receiver. As in PTX the answer and the mbarrier have the same place in the LDS of each workgroup. A cluster of one workgroup
has no receiver, and `TryCancelExpected` is enough. -/

namespace AMDGPU.Lowering.Rows

variable {Group : Type} [DecidableEq Group] {waves : Nat}

/-- Step `claim` takes the number that the counter has, and changes nothing else in memory. -/
structure TakesNumber (run : Nat → Machine Group waves) (place claim : Nat) : Prop where
  lds : (run (claim + 1)).lds = (run claim).lds
  counter : counter (run (claim + 1)) place = (counter (run claim) place + 1) % 2 ^ 32
  other : ∀ byte, byte < place ∨ place + 4 ≤ byte → (run (claim + 1)).global byte = (run claim).global byte

/-- Between steps `claim` and `b` the mbarrier of the workgroup gets one arrival, when its LDS has the answer with the number of `claim`. -/
def GetsAnswer (run : Nat → Machine Group waves) (g : Group) (p : RemotePlaces) (place clusters expected claim b : Nat) : Prop :=
  ∃ t, claim < t ∧ t < b ∧ ArrivesAt g p.bar expected (run t) (run (t + 1)) ∧
    ∀ word < 4, ((run t).lds g).read (p.dst + 4 * word) = answerWord clusters (counter (run claim) place) word

/-- `try_cancel.multicast`. There is one claim for the whole cluster. The workgroup that asks is past its code only with that answer in its LDS and its arrival, and so is
each other workgroup, for any number of them and any order of their steps. In a fair run all get past their code. -/
def MulticastExpected (Group : Type) [DecidableEq Group] (waves : Nat) : Prop :=
  ∀ (program : Program) (run : Nat → Machine Group waves) (c : RemoteRegs) (p : RemotePlaces) (g : Group) (i : Fin waves) (lane : Fin 64)
    (place clusters expected round from' pc stop : Nat) (total : Nat → Nat)
    (Receiver : Type) [Nonempty Receiver] (who : Receiver → Group × Fin waves) (regs : Receiver → RemoteRegs) (lanes : Receiver → Fin 64)
    (phases goTake pcTake stopTake : Receiver → Nat),
    Positive program → (∀ k, (run k).Step program (run (k + 1))) →
    RemoteRegs.Legal p → p.src = p.dst → p.words = 4 → place + 4 ≤ 2 ^ 64 → clusters < 2 ^ 32 →
    (place + 4 ≤ p.buffer ∨ p.buffer + 16 ≤ place) → (place + 4 ≤ p.sent ∨ p.sent + 4 ≤ place) →
    c.Apart → c.want < execReg → PlacedAt program pc (c.request place clusters p.dst p.bar ++ c.send p) stop →
    Rests g i pc (run from') → c.Ready ((run from').wave g i).regs lane →
    (((run from').wave g i).regs.vgpr c.limit)[lane] = phaseLimit expected → Clean run from' .global place →
    (∀ r, (regs r).Apart ∧ (regs r).Receives p program (pcTake r) (stopTake r) ∧ Rests (who r).1 (who r).2 (pcTake r) (run (goTake r)) ∧
      (regs r).Ready ((run (goTake r)).wave (who r).1 (who r).2).regs (lanes r) ∧
      (((run (goTake r)).wave (who r).1 (who r).2).regs.vgpr (regs r).limit)[lanes r] = phaseLimit (phases r) ∧
      (((run (goTake r)).wave (who r).1 (who r).2).regs.sgpr (regs r).want).toNat = (round + 1) % 2 ^ 32 ∧
      RemoteRules p run (g, i) (who r) total round from' (goTake r) stop (stopTake r)) →
    ∃ claim,
      let asked (b : Nat) : Prop := Rests g i stop (run b) ∧ from' ≤ claim ∧ TakesNumber run place claim ∧ GetsAnswer run g p place clusters expected claim b
      let taken (r : Receiver) (b : Nat) : Prop := Rests (who r).1 (who r).2 (stopTake r) (run b) ∧ from' ≤ claim ∧ TakesNumber run place claim ∧
        GetsAnswer run (who r).1 p place clusters (phases r) claim b
      (∀ k, from' ≤ k → (∃ b ≤ k, asked b) ∨ ((run k).wave g i).status = .running) ∧
      (∀ r k, goTake r ≤ k → (∃ b ≤ k, taken r b) ∨ ((run k).wave (who r).1 (who r).2).status = .running) ∧
      (Machine.Fair program run → (∃ b, asked b) ∧ ∀ r, ∃ b, taken r b)

end AMDGPU.Lowering.Rows
