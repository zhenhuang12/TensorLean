import AMDGPU.Reconstruct.RingsSpec
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Count
import Mathlib.Data.Nat.Nth

/-! Expected statements for kernels that run a loop over several ring buffers.

`RingsSpec` asks for the list of each wave. Here the lists come from a loop, for every number of turns. Each ring says in
which turns the next item of it is used. That expresses a ring that is used under a condition (`MqaPipeModel`), in the outer
loop of a nest (`FwdPipe2D`, `Mqa2LoopModel`) or in every turn. The number of rings is free. A wave may use one ring and
fill the next, so the pipeline may have any number of stages. -/

namespace AMDGPU.Pipeline

structure Streams (ι : Type) where
  /-- The turns of the loop. The turns of a nest are numbered through. -/
  steps : Nat
  rings : Nat
  slots : Nat → Nat
  /-- `on r s`: the next item of ring `r` is used in turn `s`. -/
  on : Nat → Nat → Bool
  /-- The consumers keep an item until the turn that uses the next one. Else they free it at the end of its turn. -/
  hold : Nat → Bool
  /-- The producers fill the slot for the next item as soon as an item is in use, and the first before the loop. Else they
  fill it in the turn that uses it. -/
  ahead : Nat → Bool
  producer : ι → Nat → Bool
  consumer : ι → Nat → Bool
  barriers : Nat
  /-- The members of barrier `b` meet in turn `s`. -/
  meets : Nat → Nat → Bool
  member : ι → Nat → Bool

namespace Streams

variable {ι : Type} (S : Streams ι)

/-- The items of a ring that are used before turn `s`. In turn `s` this is the number of the item. -/
def item (r s : Nat) : Nat := Nat.count (S.on r ·) s
def total (r : Nat) : Nat := S.item r S.steps
def round (b s : Nat) : Nat := Nat.count (S.meets b ·) s

/-- Wait for the slot. It is empty at first. -/
def room (r n : Nat) : List Job := if S.slots r ≤ n then [.reserve r n] else []

/-- What wave `i` does in turn `s`, ring after ring. -/
def release (i : ι) (s r : Nat) : List Job :=
  if S.consumer i r ∧ S.hold r ∧ S.on r s ∧ 0 < S.item r s then [.free r (S.item r s - 1)] else []
def prefetch (i : ι) (s r : Nat) : List Job :=
  if S.producer i r ∧ S.ahead r ∧ S.on r s ∧ S.item r s + 1 < S.total r then
    S.room r (S.item r s + 1) ++ [.fill r (S.item r s + 1)] else []
def load (i : ι) (s r : Nat) : List Job :=
  if S.producer i r ∧ S.ahead r = false ∧ S.on r s then S.room r (S.item r s) ++ [.fill r (S.item r s)] else []
def use (i : ι) (s r : Nat) : List Job := if S.consumer i r ∧ S.on r s then [.take r (S.item r s)] else []
def meet (i : ι) (s b : Nat) : List Job :=
  if S.member i b ∧ S.meets b s then [.meet b (S.round b s), .pass b (S.round b s)] else []
def finish (i : ι) (s r : Nat) : List Job :=
  if S.consumer i r ∧ S.hold r = false ∧ S.on r s then [.free r (S.item r s)] else []

def body (i : ι) (s : Nat) : List Job :=
  (List.range S.rings).flatMap (S.release i s) ++ (List.range S.rings).flatMap (S.prefetch i s) ++
    (List.range S.rings).flatMap (fun r => S.load i s r ++ S.use i s r) ++
    (List.range S.barriers).flatMap (S.meet i s) ++ (List.range S.rings).flatMap (S.finish i s)

/-- Before the loop: the first items that are filled ahead. -/
def before (i : ι) (r : Nat) : List Job := if S.producer i r ∧ S.ahead r ∧ 0 < S.total r then [.fill r 0] else []

/-- After the loop: the last items that are kept. -/
def after (i : ι) (r : Nat) : List Job :=
  if S.consumer i r ∧ S.hold r ∧ 0 < S.total r then [.free r (S.total r - 1)] else []

def program : Rings ι where
  slots := S.slots
  items r := if r < S.rings then S.total r else 0
  producer i r := S.producer i r
  consumer i r := S.consumer i r
  rounds b := if b < S.barriers then S.round b S.steps else 0
  member i b := S.member i b
  jobs i := (List.range S.rings).flatMap (S.before i) ++ (List.range S.steps).flatMap (S.body i) ++
    (List.range S.rings).flatMap (S.after i)

/-- A ring that is filled ahead has a second slot. Every ring and barrier has waves. A wave that fills a ring out of another
has them in this order. -/
structure Valid : Prop where
  slots : ∀ r, 0 < S.slots r
  ahead : ∀ r < S.rings, S.ahead r → 2 ≤ S.slots r
  producer : ∀ r < S.rings, ∃ i, S.producer i r
  consumer : ∀ r < S.rings, ∃ i, S.consumer i r
  member : ∀ b < S.barriers, ∃ i, S.member i b

end Streams

/-- These loops meet the conditions of `Rings.Ordered`, whatever the turns are. With `RingsExpected` they never get stuck and
finish in every fair execution. With `SlotsExpected` no slot is filled while it is in use. -/
def StreamsExpected : Prop := ∀ (ι : Type) (S : Streams ι), S.Valid → ∃ rank, S.program.Ordered rank

/-! ### The kernels with several stages

The parameters are those of the PTX models. Lanes of a warp are lanes of a wave here, so the barriers of one warp have no
counterpart. The copies of a producer are its own loads and stores, which it completes before it says that the slot is full.
The barrier at the start is an `s_barrier`, after which the counters are zero. -/

/-- `FwdPipe2D`: `T` tiles of `N` blocks. Waves of the first kind load the query and the blocks and transform the values
(ring 2 into ring 4). Two groups of the second kind compute. They take turns (ring 3, the named barriers 9 and 10) and
hand the output of a tile to one wave that stores it (ring 5). Rings 1 and 2 have two slots and are filled ahead. -/
def hopper (P C : Nat) (T N : Nat) : Streams (Fin P ⊕ Fin 2 × Fin C) where
  steps := T * N
  rings := 6
  slots r := if r = 1 ∨ r = 2 ∨ r = 4 then 2 else 1
  on r b := if r = 0 then b % N = 0 else if r = 3 then (b + 1) % N ≠ 0 else if r = 5 then (b + 1) % N = 0 else true
  hold r := r = 0
  ahead r := r = 1 ∨ r = 2
  producer i r := match i with
    | .inl _ => r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 4
    | .inr (g, _) => r = 3 ∧ g = 0 ∨ r = 5
  consumer i r := match i with
    | .inl _ => r = 2
    | .inr (g, c) => r = 0 ∨ r = 1 ∨ r = 3 ∧ g = 1 ∨ r = 4 ∨ r = 5 ∧ g = 1 ∧ c.val = 0
  barriers := 2
  meets b s := if b = 0 then true else (s + 1) % N = 0
  member i b := match i with
    | .inl _ => b = 0
    | .inr _ => b = 1

/-- `MqaPipeModel`: `T` tasks for `G` groups. Ring 0 has the queries. A new one starts at the tasks where `change` holds, and
the first loader has filled it ahead. Ring `g + 1` has the blocks of group `g`, from loader `g`. All have three slots. -/
def queries (G C : Nat) (T : Nat) (change : Nat → Bool) : Streams (Fin G ⊕ Fin G × Fin C) where
  steps := T
  rings := G + 1
  slots _ := 3
  on r s := if r = 0 then change s else true
  hold r := r = 0
  ahead r := r = 0
  producer i r := match i with
    | .inl g => r = 0 ∧ g.val = 0 ∨ r = g.val + 1
    | .inr _ => false
  consumer i r := match i with
    | .inl _ => false
    | .inr (g, _) => r = 0 ∨ r = g.val + 1
  barriers := 0
  meets _ _ := false
  member _ _ := false

/-- The turns of the inner loops before outer turn `i`. -/
def inner (K : Nat → Nat) (i : Nat) : Nat := ∑ j ∈ Finset.range i, K j

/-- `Mqa2LoopModel`: `N` queries, and `K i` blocks in the inner loop of query `i`. A query has a turn of its own before its
blocks. One wave loads. Both rings have three slots. -/
def nested (C : Nat) (N : Nat) (K : Nat → Nat) : Streams (Option (Fin C)) where
  steps := N + inner K N
  rings := 2
  slots _ := 3
  on r s := if r = 0 then ∃ i < N, s = i + inner K i else ¬∃ i < N, s = i + inner K i
  hold r := r = 0
  ahead r := r = 0
  producer i _ := i.isNone
  consumer i _ := i.isSome
  barriers := 0
  meets _ _ := false
  member _ _ := false

/-- All three are such loops for all parameters, and use each ring as often as the PTX model does (`fwd2DPhases`, `mqaPhases`,
`mqa2Phases`). -/
def KernelsExpected : Prop :=
  (∀ P C T N, 0 < P → 0 < C → (hopper P C T N).Valid ∧
    (0 < N → (List.range 6).map (hopper P C T N).total = [T, T * N, T * N, T * (N - 1), T * N, T])) ∧
  (∀ G C T change, 0 < G → 0 < C → (queries G C T change).Valid ∧
    (queries G C T change).total 0 = Nat.count (change ·) T ∧ ∀ g, (queries G C T change).total (g + 1) = T) ∧
  ∀ C N K, 0 < C → (nested C N K).Valid ∧ (nested C N K).total 0 = N ∧ (nested C N K).total 1 = inner K N

/-- The turns of `nested` are those of the two loops. -/
def NestExpected : Prop :=
  ∀ (C N : Nat) (K : Nat → Nat) (i : Option (Fin C)), (List.range (nested C N K).steps).flatMap ((nested C N K).body i) =
    (List.range N).flatMap fun q => (nested C N K).body i (q + inner K q) ++
      (List.range (K q)).flatMap fun k => (nested C N K).body i (q + inner K q + 1 + k)

/-- The condition on `ahead` is needed. With one slot, the producer waits for the consumer before it has filled the other ring
that the consumer needs in the same turn. -/
def narrow : Streams (Fin 2) where
  steps := 2
  rings := 2
  slots _ := 1
  on _ _ := true
  hold _ := false
  ahead r := r = 0
  producer i _ := i = 0
  consumer i _ := i = 1
  barriers := 0
  meets _ _ := false
  member _ _ := false

def NarrowExpected : Prop :=
  (∃ s, narrow.program.model.Reachable s ∧ ¬narrow.program.model.Finished s ∧ ∀ i, ¬narrow.program.model.Enabled i s) ∧
    ∀ P, ¬narrow.program.model.Scheduled P

end AMDGPU.Pipeline
