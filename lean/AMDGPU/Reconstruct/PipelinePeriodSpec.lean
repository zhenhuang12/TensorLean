import AMDGPU.Reconstruct.PipelineCheckSpec

/-! Expected statements for the decision whether a loop over arrivals and waits has a plan for every number of turns.

This is the counterpart of `AffSpec.checkAll`, which decides once for all `q`. Each wave has a list before the loop, one for a turn, and one after the
loop. In each turn every counter goes on by a fixed number of phases. The check looks at the whole lists for a few turns, and at
three windows: the start, some turns in the middle, and the end. In each window it looks for the paths that the plan asks for. Longer runs
have the same paths, moved by some turns. -/

namespace AMDGPU.Pipeline

/-- Actions with their phases. -/
abbrev Rows := List (Act × Nat)

/-- The lists of a wave. The phases in `body` are those of the first turn, and those in `post` are for no turns at all. -/
structure Stage where
  pre : Rows
  body : Rows
  post : Rows

structure Period where
  waves : List Stage
  /-- How many phases of a counter end in each turn. -/
  step : List Nat
  need : List Nat
  /-- How many phases end without any turn. -/
  phases : List Nat

namespace Period

variable (P : Period)

def pace (o : Nat) : Nat := P.step.getD o 0

/-- The same actions `t` turns later. -/
def shift (t : Nat) (rows : Rows) : Rows := rows.map fun r => (r.1, r.2 + P.pace r.1.counter * t)

/-- Piece `s` of a wave in a run of `turns` turns: the list before the loop, the turns, and the list after the loop. -/
def chunk (v : Stage) (turns s : Nat) : Rows :=
  if s = 0 then v.pre else if s ≤ turns then P.shift (s - 1) v.body else P.shift turns v.post

/-- The pieces from `first` on, `size` in number. -/
def part (turns first size : Nat) : Listing where
  waves := P.waves.map fun v => (List.range' first size).flatMap (P.chunk v turns)
  need := P.need
  phases := (List.range (max P.phases.length P.step.length)).map fun o => P.phases.getD o 0 + P.pace o * turns

/-- The lists of a run. -/
def listing (turns : Nat) : Listing := P.part turns 0 (turns + 2)

/-! ### The decision -/

/-- An action with its piece, its wave and its place in the part. -/
structure Spot where
  piece : Nat
  at_ : Nat × Nat
  act : Act
  num : Nat

/-- All actions of a part. -/
def spots (turns first size : Nat) : List Spot :=
  P.waves.zipIdx.flatMap fun wave => (List.range size).flatMap fun j =>
    let start := ((List.range' first j).flatMap (P.chunk wave.1 turns)).length
    (P.chunk wave.1 turns (first + j)).zipIdx.map fun entry => ⟨first + j, (wave.2, start + entry.2), entry.1.1, entry.1.2⟩

/-- The conditions on one action of a part. In the middle the next phase is always needed, and there is always one before. Arrivals come in the
same piece as the waits for them, or in an earlier one. -/
def spotHolds (spots : List Spot) (before : Nat × Nat → Nat × Nat → Bool) (turns first : Nat) (last : Bool) (r : Spot) : Bool :=
  !before r.at_ r.at_ &&
  match r.act with
  | .arrive o _ => spots.all fun b => (Listing.arrivesAt b.act != some o || b.num != r.num + 1 || before r.at_ b.at_) &&
      (Listing.waitsFor b.act != some o || b.num != r.num || r.piece ≤ b.piece)
  | .parity o _ | .round o => (!(!last && 0 < P.pace o || r.num + 1 < P.phases.getD o 0 + P.pace o * turns) ||
        spots.any fun a => Listing.arrivesAt a.act == some o && a.num == r.num + 1 && before r.at_ a.at_) &&
      match r.act with
      | .parity _ p => p % 2 == r.num % 2 && (r.num == 0 && (first == 0 || P.pace o == 0) ||
          spots.any fun w => Listing.waitsFor w.act == some o && r.num ≤ w.num + 1 &&
            (List.range r.at_.2).any fun earlier => w.at_ == (r.at_.1, earlier) || before w.at_ (r.at_.1, earlier))
      | _ => spots.any fun a => Listing.arrivesAt a.act == some o && a.at_.1 == r.at_.1 && a.at_.2 + 1 == r.at_.2 && a.num == r.num

/-- The conditions on the actions of a part whose pieces are in `some_`. -/
def window (turns first size : Nat) (last : Bool) (some_ : Nat → Bool) : Bool :=
  let L := P.part turns first size
  let sets := L.sets
  let spots := P.spots turns first size
  spots.all fun r => !some_ r.piece || P.spotHolds spots (L.before sets) turns first last r

/-- The phases lie less than `width` turns ahead, and parities come back in each turn. A counter that does not go on gets no arrivals in
the loop, and those after the loop are not mixed with others. -/
def still (width : Nat) : Bool :=
  let rows := P.waves.flatMap fun v => v.pre ++ v.body ++ v.post
  rows.all (fun r => P.pace r.1.counter == 0 || r.2 < P.pace r.1.counter * width) &&
  rows.all (fun r => match r.1 with
    | .parity o _ => P.pace o % 2 == 0
    | _ => true) &&
  (P.waves.flatMap (·.body)).all (fun r => match r.1 with
    | .arrive o _ => P.pace o != 0
    | _ => true) &&
  (P.waves.flatMap (·.post)).all fun r => match r.1 with
    | .arrive o _ => P.pace o != 0 || (P.waves.flatMap fun v => v.pre ++ v.body).all fun b =>
        Listing.arrivesAt b.1 != some o && (Listing.waitsFor b.1 != some o || b.2 != r.2)
    | _ => true

/-- The arrivals for a phase in a list. -/
def tally (o phase : Nat) (rows : Rows) : Nat :=
  (rows.map fun r => match r.1 with
    | .arrive o' amount => if o' = o ∧ r.2 = phase then amount else 0
    | _ => 0).sum

def tallies (list : Stage → Rows) (o phase : Nat) : Nat := (P.waves.map fun v => tally o phase (list v)).sum

/-- With one more turn in front, the first phases are full, and the others get what they had. -/
def level (width : Nat) : Bool :=
  (List.range P.step.length).all fun o => P.pace o == 0 || (List.range (P.pace o * (width + 1))).all fun phase =>
    P.tallies Stage.pre o phase + P.tallies Stage.body o phase ==
      if phase < P.pace o then P.need.getD o 1 else P.tallies Stage.pre o (phase - P.pace o)

/-- `width` says how many turns an action looks back and ahead. -/
def check (width : Nat) : Bool :=
  let turns := 2 * width + 1
  0 < width && (List.range turns).all (fun n => (P.listing n).check) && P.still width && P.level width &&
    P.window turns 0 (turns + 1) false (· ≤ width) && P.window turns 1 turns false (· == width + 1) &&
    P.window turns 1 (turns + 1) true (width + 2 ≤ ·)

end Period

/-- One check is enough for all numbers of turns. -/
def PeriodExpected : Prop :=
  ∀ (P : Period) (width : Nat), P.check width = true → ∀ turns, (P.listing turns).model.Scheduled (P.listing turns).plan

/-- So for every number of turns the waves do not get stuck, and every fair execution finishes. -/
def PeriodFinishesExpected : Prop :=
  ∀ (P : Period) (width : Nat), P.check width = true → ∀ turns, let M := (P.listing turns).model
    (∀ s, M.Reachable s → ¬M.Finished s → ∃ i, M.Enabled i s) ∧
    ∀ run, M.Run run → M.Fair run → ∃ n, ∀ k, n ≤ k → M.Finished (run k)

/-! ### Examples -/

/-- A ring with `K` slots. Turn `s` of the loop passes `2 * K` items. Counter `2 * k` says that slot `k` is full, and the next one that it is empty. -/
def ringPeriod (K : Nat) : Period where
  waves :=
    let fill (wait : Bool) (n : Nat) : Rows :=
      (if wait then [(.parity (2 * (n % K) + 1) ((n / K - 1) % 2), n / K - 1)] else []) ++ [(.arrive (2 * (n % K)) 1, n / K)]
    let take (n : Nat) : Rows := [(.parity (2 * (n % K)) (n / K % 2), n / K), (.arrive (2 * (n % K) + 1) 1, n / K)]
    [⟨(List.range K).flatMap (fill false), (List.range' K (2 * K)).flatMap (fill true), []⟩,
      ⟨(List.range K).flatMap take, (List.range' K (2 * K)).flatMap take, []⟩]
  step := List.replicate (2 * K) 2
  need := List.replicate (2 * K) 1
  phases := List.replicate (2 * K) 1

/-- The check accepts rings with one slot and two slots, and a wait at the end for a counter that the loop leaves alone. It refuses each change that
breaks one condition for some number of turns. -/
def PeriodCasesExpected : Prop :=
  let R := ringPeriod 1
  let producer : Stage := ⟨[(.arrive 0 1, 0)], [(.parity 1 0, 0), (.arrive 0 1, 1), (.parity 1 1, 1), (.arrive 0 1, 2)], []⟩
  let consumer : Stage := ⟨[(.parity 0 0, 0), (.arrive 1 1, 0)], [(.parity 0 1, 1), (.arrive 1 1, 1), (.parity 0 0, 2), (.arrive 1 1, 2)], []⟩
  R.waves = [producer, consumer] ∧ R.check 2 = true ∧
  -- at the end both waves arrive at counter 2, which the loop leaves alone, and wait for each other
  Period.check { R with waves := [{ producer with post := [(.arrive 2 1, 0), (.round 2, 0)] }, { consumer with post := [(.arrive 2 1, 0), (.round 2, 0)] }],
                        step := [2, 2, 0], need := [1, 1, 2], phases := [1, 1, 1] } 2 = true ∧
  -- an item more in each turn than the counters go on
  Period.check { R with step := [1, 1] } 2 = false ∧ Period.check { R with step := [4, 4] } 2 = false ∧
  -- the producer fills two items in a row, or does not wait in the loop
  Period.check { R with waves := [{ producer with body := [(.arrive 0 1, 1), (.parity 1 0, 0), (.parity 1 1, 1), (.arrive 0 1, 2)] }, consumer] } 2 = false ∧
  Period.check { R with waves := [{ producer with body := [(.arrive 0 1, 1), (.arrive 0 1, 2)] }, consumer] } 2 = false ∧
  -- the consumer waits for the same parity twice, which is right for no turns but not for more
  Period.check { R with waves := [producer, { consumer with body := [(.parity 0 0, 2), (.arrive 1 1, 1), (.parity 0 1, 1), (.arrive 1 1, 2)] }] } 2 = false ∧
  -- an arrival in the loop at a counter that does not go on
  Period.check { R with waves := [{ producer with body := producer.body ++ [(.arrive 2 1, 0)] }, consumer], step := [2, 2, 0],
                        need := [1, 1, 100], phases := [1, 1, 0] } 2 = false ∧
  -- each turn needs the item that the next one makes
  Period.check { R with waves := [producer, { consumer with pre := [(.parity 0 0, 0), (.arrive 1 1, 0), (.parity 0 1, 1)] }] } 2 = false ∧
  -- a phase takes two arrivals, or there is a phase more
  Period.check { R with need := [2, 1] } 2 = false ∧ Period.check { R with phases := [2, 1] } 2 = false

end AMDGPU.Pipeline
