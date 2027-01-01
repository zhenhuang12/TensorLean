import AMDGPU.Reconstruct.PipelineSpec
import Mathlib.Data.Nat.Pairing

/-! Expected statements for pipelines that pass items through ring buffers.

Each ring has slots that are used again and again. A producer waits until its slot is empty, fills it and says so. A
consumer waits until the slot is full, uses it and frees it. A slot has two counters, one for full and one for empty,
as in the PTX kernels with two or three buffered stages (`FwdPipe2D`, `MqaPipeModel`, `Mqa2LoopModel`). The number of rings,
slots, items and waves is free, and so is the order in which a wave serves several rings. Pipelines of several levels and
loops inside loops are orders of that kind.

Waves may also meet at barriers that all members enter. A named barrier at which one side arrives ahead of time hands a
turn to the other side, so it is a ring with one slot. -/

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
  /-- Arrive at barrier `b` in round `n`. -/
  | meet (b n : Nat)
  /-- Wait until all members have arrived in that round. -/
  | pass (b n : Nat)
  deriving DecidableEq, Repr

structure Rings (ι : Type) where
  slots : Nat → Nat
  /-- The number of items that go through a ring. -/
  items : Nat → Nat
  producer : ι → Nat → Prop
  consumer : ι → Nat → Prop
  /-- The barriers, and how often the members of each meet. -/
  rounds : Nat → Nat
  member : ι → Nat → Prop
  jobs : ι → List Job

namespace Rings

/-- The counters of a slot, and the one of a barrier. -/
def full (r slot : Nat) : Nat := 3 * Nat.pair r slot
def empty (r slot : Nat) : Nat := 3 * Nat.pair r slot + 1
def meeting (b : Nat) : Nat := 3 * b + 2

variable {ι : Type} (R : Rings ι)

/-- The action at the counters. The parity is that of the phase that the wave waits for. -/
def act : Job → Act
  | .reserve r n => .parity (empty r (n % R.slots r)) ((n / R.slots r - 1) % 2)
  | .fill r n => .arrive (full r (n % R.slots r)) 1
  | .take r n => .parity (full r (n % R.slots r)) (n / R.slots r % 2)
  | .free r n => .arrive (empty r (n % R.slots r)) 1
  | .meet b _ => .arrive (meeting b) 1
  | .pass b _ => .round (meeting b)

/-- The phase of its counter. -/
def phase : Job → Nat
  | .reserve r n => n / R.slots r - 1
  | .fill r n | .take r n | .free r n => n / R.slots r
  | .meet _ n | .pass _ n => n

variable [Fintype ι]

/-- The waves that arrive at a counter. -/
def side (o : Nat) (i : ι) : Prop :=
  if o % 3 = 0 then R.producer i (Nat.unpair (o / 3)).1
  else if o % 3 = 1 then R.consumer i (Nat.unpair (o / 3)).1 else R.member i (o / 3)

/-- Each of them arrives once in a phase. -/
noncomputable def model : Model ι where
  prog i := (R.jobs i).map R.act
  need o _ := open Classical in max 1 (Finset.univ.filter (R.side o)).card

/-- How many items use a slot. -/
def uses (r slot : Nat) : Nat := (R.items r + R.slots r - 1 - slot) / R.slots r

def plan : Model.Plan ι where
  num e := ((R.jobs e.1)[e.2]?.map R.phase).getD 0
  phases o := let ring := Nat.unpair (o / 3)
    if o % 3 = 2 then R.rounds (o / 3) else if ring.2 < R.slots ring.1 then R.uses ring.1 ring.2 else 0

/-- What the lists have to satisfy. `rank` is an order of the jobs in time that every wave follows. Between waves it
puts the filling of an item before its use, its use before the slot is filled again, and the arrivals of a round
before its end. -/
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
  meet : ∀ i b n, .meet b n ∈ R.jobs i ↔ R.member i b ∧ n < R.rounds b
  pass : ∀ i b n, .pass b n ∈ R.jobs i ↔ R.member i b ∧ n < R.rounds b
  staffed : ∀ b, 0 < R.rounds b → ∃ i, R.member i b
  /-- A wave waits as soon as it has arrived. -/
  pair : ∀ i k b n, (R.jobs i)[k]? = some (.pass b n) → ∃ before, k = before + 1 ∧ (R.jobs i)[before]? = some (.meet b n)
  together : ∀ i j b n, R.member i b → R.member j b → n < R.rounds b → rank i (.meet b n) < rank j (.pass b n)
  following : ∀ i b n, R.member i b → n + 1 < R.rounds b → rank i (.pass b n) < rank i (.meet b (n + 1))

end Rings

/-- Such a pipeline meets all conditions of `Model.Scheduled`. So it cannot get stuck, every fair execution of it finishes
(`FinishesExpected`), and the machine that polls the counters ends (`EndsExpected`), for every number of items. -/
def RingsExpected : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (R : Rings ι) (rank : ι → Job → Nat), R.Ordered rank →
    R.model.Scheduled R.plan

/-- A wave that fills or reads a slot has done so for every item before. -/
def RingsNumberedExpected : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (R : Rings ι) (rank : ι → Job → Nat), R.Ordered rank → R.model.WellNumbered R.plan

/-- A producer has a slot from `reserve` to `fill`, and a consumer from `take` to `free`. Two such spans for one slot are never
open together: the item with the lower number is done first. This is what `SeparateExpected` asks for the slots. -/
def SlotsExpected : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (R : Rings ι) (rank : ι → Job → Nat), R.Ordered rank →
    ∀ (p c : ι) (r n m a b : Nat), n % R.slots r = m % R.slots r →
      (n ≤ m → (R.jobs p)[a]? = some (.fill r n) → (R.jobs c)[b]? = some (.take r m) → R.model.Before R.plan (p, a) (c, b)) ∧
      (m < n → (R.jobs c)[b]? = some (.free r m) → (R.jobs p)[a]? = some (.reserve r n) →
        R.model.Before R.plan (c, b) (p, a))

end AMDGPU.Pipeline
