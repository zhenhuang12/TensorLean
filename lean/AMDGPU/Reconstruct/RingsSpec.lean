import AMDGPU.Reconstruct.PipelineSpec
import Mathlib.Data.Nat.Pairing

/-! Expected statements for pipelines that pass items through ring buffers.

Each ring has slots that are used again and again. A producer waits until its slot is empty, fills it and says so. A
consumer waits until the slot is full, uses it and frees it. A slot has two counters, one for full and one for empty,
as in the PTX kernels with two or three buffered stages (`FwdPipe2D`, `MqaPipeModel`, `Mqa2LoopModel`). The number of rings,
slots, items and waves is free, and so is the order in which a wave serves several rings. Pipelines of several levels and
loops inside loops are orders of that kind. -/

namespace AMDGPU.Pipeline

/-- A step of a wave for item `n` of ring `r`. -/
inductive Job where
  /-- Wait until the slot is empty again. The first items need no wait. -/
  | reserve (r n : Nat)
  /-- The slot is full. -/
  | fill (r n : Nat)
  /-- Wait until the slot is full. -/
  | take (r n : Nat)
  /-- The slot is empty again. -/
  | free (r n : Nat)
  deriving DecidableEq, Repr

structure Rings (ι : Type) where
  slots : Nat → Nat
  /-- The number of items that go through a ring. -/
  items : Nat → Nat
  producer : ι → Nat → Prop
  consumer : ι → Nat → Prop
  jobs : ι → List Job

namespace Rings

/-- The counters of a slot. -/
def full (r slot : Nat) : Nat := 2 * Nat.pair r slot
def empty (r slot : Nat) : Nat := 2 * Nat.pair r slot + 1

variable {ι : Type} (R : Rings ι)

/-- The action at the counters. The parity is that of the phase that the wave waits for. -/
def act : Job → Act
  | .reserve r n => .parity (empty r (n % R.slots r)) ((n / R.slots r - 1) % 2)
  | .fill r n => .arrive (full r (n % R.slots r)) 1
  | .take r n => .parity (full r (n % R.slots r)) (n / R.slots r % 2)
  | .free r n => .arrive (empty r (n % R.slots r)) 1

/-- The phase of its counter. -/
def phase : Job → Nat
  | .reserve r n => n / R.slots r - 1
  | .fill r n | .take r n | .free r n => n / R.slots r

variable [Fintype ι]

/-- As many arrivals end a phase as there are waves on that side of the ring. -/
noncomputable def model : Model ι where
  prog i := (R.jobs i).map R.act
  need o _ := open Classical in
    let r := (Nat.unpair (o / 2)).1
    max 1 (Finset.univ.filter fun i => if o % 2 = 0 then R.producer i r else R.consumer i r).card

/-- How many items use a slot. -/
def uses (r slot : Nat) : Nat := (R.items r + R.slots r - 1 - slot) / R.slots r

def plan : Model.Plan ι where
  num e := ((R.jobs e.1)[e.2]?.map R.phase).getD 0
  phases o := let ring := Nat.unpair (o / 2)
    if ring.2 < R.slots ring.1 then R.uses ring.1 ring.2 else 0

/-- What the lists have to satisfy. `rank` is an order of the jobs in time that every wave follows. Between waves it
puts the filling of an item before its use, and its use before the slot is filled again. -/
structure Ordered (rank : ι → Job → Nat) : Prop where
  slots : ∀ r, 0 < R.slots r
  increasing : ∀ i, (R.jobs i).Pairwise fun a b => rank i a < rank i b
  /-- The jobs of a wave. -/
  reserve : ∀ i r n, .reserve r n ∈ R.jobs i ↔ R.producer i r ∧ R.slots r ≤ n ∧ n < R.items r
  fill : ∀ i r n, .fill r n ∈ R.jobs i ↔ R.producer i r ∧ n < R.items r
  take : ∀ i r n, .take r n ∈ R.jobs i ↔ R.consumer i r ∧ n < R.items r
  free : ∀ i r n, .free r n ∈ R.jobs i ↔ R.consumer i r ∧ n < R.items r
  /-- A ring with items has both sides. -/
  served : ∀ r, 0 < R.items r → (∃ i, R.producer i r) ∧ ∃ i, R.consumer i r
  filling : ∀ i r n, R.producer i r → R.slots r ≤ n → n < R.items r → rank i (.reserve r n) < rank i (.fill r n)
  usage : ∀ i r n, R.consumer i r → n < R.items r → rank i (.take r n) < rank i (.free r n)
  passed : ∀ i j r n, R.producer i r → R.consumer j r → n < R.items r → rank i (.fill r n) < rank j (.take r n)
  again : ∀ i j r n, R.consumer i r → R.producer j r → n + R.slots r < R.items r →
    rank i (.free r n) < rank j (.reserve r (n + R.slots r))

end Rings

/-- Such a pipeline meets all conditions of `Model.Scheduled`. So it cannot get stuck, every fair execution of it finishes
(`FinishesExpected`), and the machine that polls the counters ends (`EndsExpected`), for every number of items. -/
def RingsExpected : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (R : Rings ι) (rank : ι → Job → Nat), R.Ordered rank →
    R.model.Scheduled R.plan

/-- A producer has a slot from `reserve` to `fill`, and a consumer from `take` to `free`. Two such spans for one slot are never
open together: the item with the lower number is done first. This is what `SeparateExpected` asks for the slots. -/
def SlotsExpected : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (R : Rings ι) (rank : ι → Job → Nat), R.Ordered rank →
    ∀ (p c : ι) (r n m a b : Nat), n % R.slots r = m % R.slots r →
      (n ≤ m → (R.jobs p)[a]? = some (.fill r n) → (R.jobs c)[b]? = some (.take r m) → R.model.Before R.plan (p, a) (c, b)) ∧
      (m < n → (R.jobs c)[b]? = some (.free r m) → (R.jobs p)[a]? = some (.reserve r n) →
        R.model.Before R.plan (c, b) (p, a))

end AMDGPU.Pipeline
