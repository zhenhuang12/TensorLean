import AMDGPU.Reconstruct.PipelineSpec

/-! Expected statements for the decision whether given lists of arrivals and waits meet the conditions of a plan.

A listing has the actions of each wave with the phase that each belongs to, and for each counter the arrivals that a phase takes and the
number of phases that end. `check` decides `Model.Scheduled` exactly. It computes which action comes before which, as sets of
bits, by the algorithm of Warshall. -/

namespace AMDGPU.Pipeline

structure Listing where
  waves : List (List (Act × Nat))
  /-- The arrivals that a phase of each counter takes. Counters without an entry are not in use. -/
  need : List Nat
  phases : List Nat

namespace Listing

variable (L : Listing)

def model : Model (Fin L.waves.length) where
  prog i := L.waves[i].map Prod.fst
  need o _ := L.need.getD o 1

def plan : Model.Plan (Fin L.waves.length) where
  num e := (L.waves[e.1][e.2]?.map Prod.snd).getD 0
  phases o := L.phases.getD o 0

/-- All actions, each with its wave, its position in the list and its phase. -/
def rows : List ((Nat × Nat) × Act × Nat) :=
  L.waves.zipIdx.flatMap fun wave => wave.1.zipIdx.map fun entry => ((wave.2, entry.2), entry.1)

/-! ### Which action comes before which -/

/-- The number of an action. -/
def code (e : Nat × Nat) : Nat := e.1 + L.waves.length * e.2

/-- One more than the largest number. -/
def size : Nat := L.waves.length * ((L.waves.map List.length).foldl max 0)

/-- There is an edge from `a` to `b`. -/
def edge (a b : (Nat × Nat) × Act × Nat) : Bool :=
  a.1.1 == b.1.1 && a.1.2 + 1 == b.1.2 ||
    match a.2.1, b.2.1 with
    | .arrive o _, .parity o' _ | .arrive o _, .round o' => o == o' && a.2.2 == b.2.2
    | _, _ => false

/-- The set of the actions with an edge to `b`. -/
def direct (b : (Nat × Nat) × Act × Nat) : Nat :=
  L.rows.foldl (fun set a => if edge a b then set ||| 1 <<< L.code a.1 else set) 0

/-- Paths may now also pass through number `k`. -/
def through (sets : List Nat) (k : Nat) : List Nat :=
  let before := sets.getD k 0
  sets.map fun set => if set.testBit k then set ||| before else set

/-- For each number the set of those before it. -/
def sets : List Nat :=
  let none := List.replicate L.size 0
  (List.range L.size).foldl through (L.rows.foldl (fun sets b => sets.set (L.code b.1) (L.direct b)) none)

def before (sets : List Nat) (a b : Nat × Nat) : Bool := (sets.getD (L.code b) 0).testBit (L.code a)

/-! ### The conditions -/

def arrivals (o phase : Nat) : Nat :=
  (L.rows.map fun r => match r.2.1 with
    | .arrive o' amount => if o' = o ∧ r.2.2 = phase then amount else 0
    | _ => 0).sum

def waitsFor : Act → Option Nat
  | .arrive _ _ => none
  | .parity o _ | .round o => some o

def arrivesAt : Act → Option Nat
  | .arrive o _ => some o
  | _ => none

/-- The conditions on one action. -/
def rowHolds (sets : List Nat) (r : (Nat × Nat) × Act × Nat) : Bool :=
  let phases o := L.phases.getD o 0
  let need o := L.need.getD o 1
  !L.before sets r.1 r.1 &&
  match r.2.1 with
  | .arrive o amount => 0 < amount && r.2.2 ≤ phases o && L.arrivals o (phases o) < need o &&
      L.rows.all fun b => arrivesAt b.2.1 != some o || b.2.2 != r.2.2 + 1 || L.before sets r.1 b.1
  | .parity o _ | .round o => r.2.2 < phases o &&
      (phases o ≤ r.2.2 + 1 || L.rows.any fun a => arrivesAt a.2.1 == some o && a.2.2 == r.2.2 + 1 && L.before sets r.1 a.1) &&
      match r.2.1 with
      | .parity _ p => p % 2 == r.2.2 % 2 && (r.2.2 == 0 || L.rows.any fun w => waitsFor w.2.1 == some o && r.2.2 ≤ w.2.2 + 1 &&
          (List.range r.1.2).any fun earlier => w.1 == (r.1.1, earlier) || L.before sets w.1 (r.1.1, earlier))
      | _ => L.rows.any fun a => arrivesAt a.2.1 == some o && a.1.1 == r.1.1 && a.1.2 + 1 == r.1.2 && a.2.2 == r.2.2

def check : Bool :=
  let sets := L.sets
  L.need.all (0 < ·) && (List.range L.phases.length).all (fun o => (List.range (L.phases.getD o 0)).all fun phase =>
    L.arrivals o phase == L.need.getD o 1) && L.rows.all (L.rowHolds sets)

end Listing

/-- The sets have exactly the order of the plan. -/
def BeforeExpected : Prop :=
  ∀ (L : Listing) (a b : Event (Fin L.waves.length)), b.2 < (L.model.prog b.1).length → a.2 < (L.model.prog a.1).length →
    (L.before L.sets (a.1, a.2) (b.1, b.2) = true ↔ L.model.Before L.plan a b)

/-- `check` accepts a listing if and only if it meets all conditions. -/
def ListingExpected : Prop := ∀ L : Listing, L.check = true ↔ L.model.Scheduled L.plan

/-- So waves that follow an accepted listing do not get stuck, and every fair execution finishes. -/
def ListingFinishesExpected : Prop :=
  ∀ L : Listing, L.check = true → (∀ s, L.model.Reachable s → ¬L.model.Finished s → ∃ i, L.model.Enabled i s) ∧
    ∀ run, L.model.Run run → L.model.Fair run → ∃ n, ∀ k, n ≤ k → L.model.Finished (run k)

/-- The checks accept a ring with one slot and three items, and refuse each change of it that breaks one condition. -/
def ListingCasesExpected : Prop :=
  let fill n := (Act.arrive 0 1, n)
  let free n := (Act.arrive 1 1, n)
  let take n := (Act.parity 0 (n % 2), n)
  let reserve n := (Act.parity 1 (n % 2), n)
  let producer := [fill 0, reserve 0, fill 1, reserve 1, fill 2]
  let consumer := [take 0, free 0, take 1, free 1, take 2, free 2]
  let accepted (waves) (need phases) : Bool := (Listing.mk waves need phases).check
  accepted [producer, consumer] [1, 1] [3, 3] = true ∧
  -- a phase takes more arrivals than it gets, or none
  accepted [producer, consumer] [2, 1] [3, 3] = false ∧ accepted [producer, consumer] [0, 1] [3, 3] = false ∧
  -- more phases, or fewer, than the arrivals end
  accepted [producer, consumer] [1, 1] [4, 3] = false ∧ accepted [producer, consumer] [1, 1] [2, 3] = false ∧
  -- a wait for a phase that never ends
  accepted [[fill 0], [take 0, take 1]] [1] [1] = false ∧
  -- the producer fills again without a wait
  accepted [[fill 0, fill 1, reserve 1, fill 2], consumer] [1, 1] [3, 3] = false ∧
  -- two arrivals of different waves for successive phases, without an order
  accepted [[fill 0], [fill 1]] [1] [2] = false ∧
  -- both waves wait first
  accepted [[reserve 0, fill 0], [take 0, free 0]] [1, 1] [1, 1] = false ∧
  -- the wrong parity
  accepted [[fill 0], [(.parity 0 1, 0)]] [1] [1] = false ∧
  -- a wait for the second phase without one for the first
  accepted [[fill 0, fill 1], [take 1]] [1] [2] = false ∧
  -- a wait for the phase of the last arrival, without an arrival
  accepted [[fill 0], [(.round 0, 0)]] [1] [1] = false ∧ accepted [[fill 0, (.round 0, 0)]] [1] [1] = true

/-- Wave 1 never waits itself for phase 0 of counter 0. It learns of its end from wave 0, through counter 1. -/
def toldListing : Listing where
  waves := [[(.arrive 0 1, 0), (.parity 0 0, 0), (.arrive 1 1, 0), (.arrive 0 1, 1)], [(.parity 1 0, 0), (.parity 0 1, 1)]]
  need := [1, 1]
  phases := [2, 1]

/-- The condition of the PTX model is a case of the one in `Scheduled`, so `check` also accepts every listing that meets the other conditions and is
`WellNumbered`. It accepts more, as `WellNumberedHB` does, and what follows about progress and the end is the same. -/
def NumberedExpected : Prop :=
  (∀ (ι : Type) [Fintype ι] (M : Model ι) (P : Model.Plan ι), M.WellNumbered P → ∀ i k o p, M.act (i, k) = some (.parity o p) →
    p % 2 = P.num (i, k) % 2 ∧ (P.num (i, k) = 0 ∨ ∃ w, M.Waits o w ∧ P.num (i, k) ≤ P.num w + 1 ∧
      ∃ earlier < k, w = (i, earlier) ∨ M.Before P w (i, earlier))) ∧
  toldListing.check = true ∧ ¬toldListing.model.WellNumbered toldListing.plan

end AMDGPU.Pipeline
