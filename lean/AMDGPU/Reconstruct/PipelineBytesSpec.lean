import AMDGPU.Reconstruct.PipelineSpec

/-! Expected statements for counters that count bytes.

A PTX copy adds its number of bytes to an `mbarrier`, and a phase ends after as many bytes as it expects. That number may change from phase to phase
(`periodicNeeds`, `roundNeeds`). Here a wave arrives once when a copy is complete, and a counter has one size for all its phases. These
statements say that both end each phase at the same action, so that the waves see the same. -/

namespace AMDGPU.Pipeline

/-- The same action, where an arrival counts once. -/
def Act.one : Act → Act
  | .arrive o _ => .arrive o 1
  | a => a

namespace Model

variable {ι : Type} [Fintype ι] [DecidableEq ι] (M : Model ι) (P : Plan ι)

/-- How many actions arrive at `o` in this phase. -/
def copies (o phase : Nat) : Nat := ∑ e ∈ M.events with P.num e = phase, if M.amount o e = 0 then 0 else 1

/-- Counts actions in place of bytes. The phases that do not end take one more than they get. -/
def counted : Model ι where
  prog i := (M.prog i).map Act.one
  need o phase := if phase < P.phases o then M.copies P o phase else M.copies P o phase + 1

/-- Each action is done `times` in a row, and a counter takes `size` arrivals in every phase. -/
def spread (times : Event ι → Nat) (size : Nat → Nat) : Model ι where
  prog i := (M.prog i).zipIdx.flatMap fun a => List.replicate (times (i, a.2)) a.1.one
  need o _ := size o

/-- Where the repetitions of an action begin. -/
def first {ι : Type} (times : Event ι → Nat) (e : Event ι) : Nat := ∑ k ∈ Finset.range e.2, times (e.1, k)

end Model

/-- Counting bytes and counting copies is the same: the plan is right for both, both reach the same states, in each of them the same phases
have ended, and each wave can go on in one if it can in the other, with the same result. -/
def BytesExpected : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (M : Model ι) (P : Model.Plan ι), M.Scheduled P → let N := M.counted P
    N.Scheduled P ∧ (∀ s, M.Reachable s ↔ N.Reachable s) ∧ (∀ s, M.Finished s ↔ N.Finished s) ∧
      ∀ s, M.Reachable s → (∀ o, M.ended s o = N.ended s o) ∧ ∀ i, (M.Enabled i s ↔ N.Enabled i s) ∧ M.advance i s = N.advance i s

/-- Every plan, with any number of bytes in each phase, is also one for counters of a fixed size, with arrivals of one. Some waves arrive
several times in a row in place of once. The phases and the phase of each action stay as they are. -/
def SpreadExpected : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (M : Model ι) (P : Model.Plan ι), M.Scheduled P → ∃ (times : Event ι → Nat) (size : Nat → Nat) (Q : Model.Plan ι),
    (M.spread times size).Scheduled Q ∧ Q.phases = P.phases ∧ (∀ o, size o = ∑ e ∈ M.events, (if M.amount o e = 0 then 0 else 1) + 1) ∧
      (∀ e, 0 < times e) ∧ (∀ o e, M.Waits o e → times e = 1) ∧
      ∀ e ∈ M.events, ∀ c < times e, (M.spread times size).act (e.1, Model.first times e + c) = (M.act e).map Act.one ∧ Q.num (e.1, Model.first times e + c) = P.num e

/-- The bytes matter for the plan: with phases of 512 and 256 bytes and copies of 256, the phase of one copy less ends too early. -/
def BytesCasesExpected : Prop :=
  let M : Model (Fin 2) := ⟨![[.arrive 0 256, .arrive 0 256, .round 0, .arrive 0 256], [.parity 0 0, .parity 0 1]], fun _ phase => if phase % 2 = 0 then 512 else 256⟩
  let P : Model.Plan (Fin 2) := ⟨fun e => if e.1 = 0 then [0, 0, 0, 1].getD e.2 0 else e.2, fun o => if o = 0 then 2 else 0⟩
  (∀ o phase, 0 < M.need o phase) ∧ M.copies P 0 0 = 2 ∧ M.copies P 0 1 = 1 ∧
    M.ended ⟨![1, 0], fun _ => 0⟩ 0 = 0 ∧ M.ended ⟨![2, 0], fun _ => 0⟩ 0 = 1 ∧ M.ended ⟨![4, 0], fun _ => 0⟩ 0 = 2 ∧
    (M.counted P).ended ⟨![1, 0], fun _ => 0⟩ 0 = 0 ∧ (M.counted P).ended ⟨![2, 0], fun _ => 0⟩ 0 = 1 ∧ (M.counted P).ended ⟨![4, 0], fun _ => 0⟩ 0 = 2

end AMDGPU.Pipeline
