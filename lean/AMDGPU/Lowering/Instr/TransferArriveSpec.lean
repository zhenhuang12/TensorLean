import AMDGPU.Lowering.Instr.ArriveRowSpec
import AMDGPU.Lowering.Instr.TensorRowSpec

/-!
`cp.async.bulk` and `cp.async.bulk.tensor` into shared memory together with their end at the mbarrier, as one row. PTX adds
the bytes to the transaction count when the copy is announced (`mbarrier.arrive.expect_tx`, `mbarrier.expect_tx`) and takes
them off when the copy is done. Here the wave does the copy and then arrives once.
-/

namespace AMDGPU.Lowering.Rows

variable {Group : Type} [DecidableEq Group] {waves : Nat}

/-- What a load of `TensorRowExpected` leaves in shared memory at `m`. -/
def Transfer.Loaded (c : Transfer) (program : Program) (g : Group) (own : Space → Nat → Prop) (start m : Machine Group waves)
    (r : Regs) (fill : Bool) : Prop :=
  ∀ byte, own .lds byte → Landed c.items
    (fun item byte => r.exec[item.1] = true ∧ (fill = true ∨ item.2.inside r item.1 = true) ∧ byte = c.inner r item.1 item.2)
    (fun item _ value => if item.2.inside r item.1 then Seen program g start m .global (c.outer r item.1 item.2) value else value = 0)
    byte (start.lds g byte) (m.lds g byte)

/-- One lane asks for the copy of `bytes` bytes. In `copied` the whole copy is in shared memory and nothing of the wave is
outstanding. From there the arrival takes effect in one step, from `before` to `after`. If the word of the barrier stands for
the barrier `p` of PTX, to which this copy was announced, then it stands for the barrier after the end of the copy, and a test
of its parity gives what PTX gives. -/
def TransferArriveExpected (Group : Type) [DecidableEq Group] (waves : Nat) : Prop :=
  ∀ (program : Program) (g : Group) (i : Fin waves) (own : Space → Nat → Prop) (start : Machine Group waves)
    (c : Transfer) (fill : Bool) (limit addr place expected bytes : Nat), c.Apart →
    let r := (start.wave g i).regs
    limit ∉ c.vregs → addr ∉ c.vregs → activeCount r = 1 →
    (∀ lane : Fin 64, r.exec[lane] = true → (r.vgpr limit)[lane] = phaseLimit expected ∧ (r.vgpr addr)[lane].toNat = place) →
    (∀ item ∈ c.items, r.exec[item.1] = true ∧ (fill = true ∨ item.2.inside r item.1 = true) → own .lds (c.inner r item.1 item.2)) →
    Performs program g i own (c.code true fill ++ arriveCode none limit addr) start fun m =>
      ∃ copied before after, start.Reachable program copied ∧ (copied.wave g i).outstanding = [] ∧
        c.Loaded program g own start copied r fill ∧ Takes program copied m before after ∧
        (∀ (p q : Phase) (asked : List Nat), Deferred p q asked → bytes ∈ asked → q.expected = expected →
          ((before.lds g).read place).toNat = q.word →
            ((after.lds g).read place).toNat = (q.arrive 1).word ∧
              Deferred (p.completeTx bytes) (q.arrive 1) (asked.erase bytes) ∧
              ∀ parity, (q.arrive 1).complete parity = (p.completeTx bytes).complete parity) ∧
        (∀ byte, byte < place ∨ place + 4 ≤ byte → after.lds g byte = before.lds g byte) ∧
        (∀ h, h ≠ g → after.lds h = before.lds h) ∧ after.global = before.global

end AMDGPU.Lowering.Rows
