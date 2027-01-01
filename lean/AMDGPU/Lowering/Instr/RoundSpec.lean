import AMDGPU.Lowering.Instr.PollSpec

/-!
`barrier.sync a, b` and `barrier.arrive a, b` with a barrier number and a thread count. `s_barrier` has
neither. Each barrier number gets a counter in memory that only grows. A warp adds one arrival and gets the
old value, which says in which round it arrived. It then waits, as in `PollExpected`, until the counter
reaches the end of that round.
-/

namespace AMDGPU.Lowering.Rows

/-- A barrier of `PtxSem`: the rounds that are over, and the warps that have arrived in this one. -/
structure Round where
  number : Nat
  arrived : Nat
  deriving DecidableEq, Repr

/-- `need` warps complete a round. The next arrival waits until a complete round is reset. -/
def Round.arrive (need : Nat) (round : Round) : Round :=
  if need ≤ round.arrived then ⟨round.number + 1, 1⟩ else ⟨round.number, round.arrived + 1⟩

/-- Round `number` is complete, whether it is reset or not. -/
def Round.done (need : Nat) (round : Round) (number : Nat) : Prop :=
  number < round.number ∨ number = round.number ∧ need ≤ round.arrived

/-- The value that the counter has when the round of an arrival ends. A wave that brings `warps` warps waits
for the last of them. -/
def roundEnd (need old warps : Nat) : Nat := ((old + warps - 1) / need + 1) * need

/-- After `arrivals` arrivals, the one that got the old value `old` is in round `old / need`, and this
round is complete exactly when the counter has reached `roundEnd`. -/
def RoundExpected : Prop :=
  ∀ need arrivals : Nat, 0 < need →
    let now := (Round.arrive need)^[arrivals] ⟨0, 0⟩
    now.number * need + now.arrived = arrivals ∧ now.arrived ≤ need ∧
    (∀ old < arrivals, ((Round.arrive need)^[old + 1] ⟨0, 0⟩).number = old / need) ∧
    ∀ old warps, 0 < warps → old + warps ≤ arrivals →
      ((∀ warp < warps, now.done need ((old + warp) / need)) ↔ roundEnd need old warps ≤ arrivals)

/-- The arrival of `amount` warps by the one active lane, which gets the old value. The workgroup has to find
the counter of the machine, which it does if no other workgroup has a store to it that is not written back. -/
def ArriveCountExpected (Group : Type) [DecidableEq Group] (waves : Nat) : Prop :=
  ∀ (r : Regs) (amount addr dst place next : Nat) (lane : Fin 64),
    (∀ other : Fin 64, r.exec[other] = decide (other = lane)) →
    ((r.vgpr (addr + 1))[lane] ++ (r.vgpr addr)[lane]).toNat = place →
    ∃ op, (Instr.atomic .add (some dst) (.global addr 0) amount 0).effect r next = .memory .vm op ∧
      ∀ (m : Machine Group waves) (g : Group) (i : Fin waves) (rest : Wave) (result : Completion),
        m.Allows g op result → (∀ byte, place ≤ byte → byte < place + 4 → m.Current g byte) →
        let m' := m.complete g i op rest result
        counter m' place = (counter m place + (r.vgpr amount)[lane].toNat) % 2 ^ 32 ∧
          ((m'.wave g i).regs.vgpr dst)[lane].toNat = counter m place ∧
          (∀ byte, byte < place ∨ place + 4 ≤ byte → m'.global byte = m.global byte) ∧
          m'.lds = m.lds ∧ Keeps rest.regs (m'.wave g i).regs [dst] []

end AMDGPU.Lowering.Rows
