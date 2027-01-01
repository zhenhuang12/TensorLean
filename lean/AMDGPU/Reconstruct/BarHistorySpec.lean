import AMDGPU.Lowering.Instr.ArriveRowSpec
import AMDGPU.Lowering.Instr.NamedBarrierSpec

/-! Expected statements for the histories of an mbarrier and of a numbered barrier, with the operations that PTX leaves undefined.

`ThreadStep` rejects an operation on an mbarrier that is not live, counts out of range, and more arrivals than the phase has left. The word of AMD takes all of
them: an arrival too many counts for the next phase. So the failure is a property of the history, as in `FailureSpec`. -/

namespace AMDGPU.Lowering.Rows

variable {Group : Type} [DecidableEq Group] {waves : Nat}

/-! ### An mbarrier -/

/-- An operation on one mbarrier. `arrive` has the count and the bytes of `expect_tx`, or 0 bytes. `done` is the end of a copy. -/
inductive BarEvent
  | init (count : Nat)
  | arrive (count bytes : Nat)
  | expect (bytes : Nat)
  | done (bytes : Nat)
  | test
  | inval

/-- `MBar.countMax`. -/
def phaseMost : Nat := 2 ^ 20 - 1

/-- `sh.mbar` at the address after the operation. -/
def BarEvent.next : Option Phase → BarEvent → Option Phase
  | _, init count => some (.init count)
  | state, arrive count bytes => state.map fun p => (p.expectTx bytes).arrive count
  | state, expect bytes => state.map (·.expectTx bytes)
  | state, done bytes => state.map (·.completeTx bytes)
  | state, test => state
  | _, inval => none

/-- PTX goes wrong at the operation. -/
def BarEvent.Wrong : Option Phase → BarEvent → Prop
  | some _, init _ => True
  | none, init count => count = 0 ∨ phaseMost < count
  | none, _ => True
  | some p, arrive count bytes => count = 0 ∨ phaseMost < count ∨ p.pending < count ∨ phaseMost < (p.expectTx bytes).tx.natAbs
  | some p, expect bytes => phaseMost < (p.expectTx bytes).tx.natAbs
  | some p, done bytes => phaseMost < (p.completeTx bytes).tx.natAbs
  | some _, test => False
  | some _, inval => False

/-- The barrier of PTX with the word that stands for it. `asked` has the sizes of the copies that were announced and are not done. `coming` is how many
`mbarrier.expect_tx` the phase still gets, and `limit` the arrivals of a phase on AMD. -/
structure BarState where
  phase : Option Phase := none
  asked : List Nat := []
  coming : Nat := 0
  limit : Nat := 0
  word : Word := 0

/-- How many arrivals AMD makes. An arrival that announces a copy is made at the end of that copy. -/
def BarEvent.turns : BarEvent → Nat
  | arrive count bytes => if bytes = 0 then count else count - 1
  | done _ => 1
  | _ => 0

/-- The word after the operation: `mbarrier.init` stores 0, and the arrivals are turns of `DS_INC_U32` with the limit. -/
def BarEvent.write (limit : Nat) (word : Word) : BarEvent → Word
  | init _ => 0
  | event => (AtomicOp.inc.eval · (phaseLimit limit) 0)^[event.turns] word

/-- `coming` before a phase ends. -/
def BarEvent.left (coming : Nat) : BarEvent → Nat
  | expect bytes => if bytes = 0 then coming else coming - 1
  | _ => coming

/-- The operation ends a phase. -/
def BarEvent.Ends (state : Option Phase) (event : BarEvent) : Prop :=
  ∃ p p', state = some p ∧ event.next state = some p' ∧ p'.number ≠ p.number

open Classical in
/-- `extra` is the number of `mbarrier.expect_tx` in each phase. `arrive.expect_tx` is not among them. -/
noncomputable def BarState.next (extra : Nat) (state : BarState) (event : BarEvent) : BarState where
  phase := event.next state.phase
  asked := match event with
    | .init _ => []
    | .arrive _ bytes | .expect bytes => if bytes = 0 then state.asked else bytes :: state.asked
    | .done bytes => state.asked.erase bytes
    | _ => state.asked
  coming := match event with
    | .init _ => extra
    | _ => if event.Ends state.phase then extra else event.left state.coming
  limit := match event with
    | .init count => count + extra
    | _ => state.limit
  word := event.write state.limit state.word

noncomputable def BarState.after (extra : Nat) (state : BarState) (events : List BarEvent) : BarState := events.foldl (BarState.next extra) state

/-- What PTX allows and the sequence of AMD does not: `mbarrier.expect_tx` other than `extra` times in a phase, a copy that ends before it is announced,
and a phase with more than `phaseMost` arrivals and `mbarrier.expect_tx` together. -/
def BarEvent.Unplanned (extra : Nat) (state : BarState) (event : BarEvent) : Prop :=
  (event.Ends state.phase ∧ event.left state.coming ≠ 0) ∨
    match event with
    | init count => phaseMost < count + extra
    | expect bytes => bytes ≠ 0 ∧ state.coming = 0
    | done bytes => bytes ∉ state.asked
    | _ => False

/-- Some operation of the history is wrong, or unplanned, in the state that it meets. -/
def BarFails (extra : Nat) (start : BarState) (events : List BarEvent) : Prop :=
  ∃ before event rest, events = before ++ event :: rest ∧ let state := start.after extra before
    event.Wrong state.phase ∨ event.Unplanned extra state

/-- `events t` are the operations of step `t`, and the word at `place` is what they make of it. -/
def BarRecord (run : Nat → Machine Group waves) (g : Group) (place extra : Nat) (events : Nat → List BarEvent) : Prop :=
  ∀ t, let state := ({} : BarState).after extra ((List.range t).flatMap events)
    ((run (t + 1)).lds g).read place = (({ state with word := ((run t).lds g).read place }).after extra (events t)).word

/-- As long as the history does not fail, the word tells of the barrier of PTX what `try_wait.parity` needs, and how much the phase still misses. -/
def BarHistoryExpected (Group : Type) [DecidableEq Group] (waves : Nat) : Prop :=
  ∀ (run : Nat → Machine Group waves) (g : Group) (place extra : Nat) (events : Nat → List BarEvent), BarRecord run g place extra events →
    ∀ k, let past := (List.range k).flatMap events
      ¬BarFails extra {} past → let state := ({} : BarState).after extra past
      state.phase = past.foldl BarEvent.next none ∧
      ∀ p, state.phase = some p → state.limit = p.expected + extra ∧ p.tx = (state.asked.sum : Nat) ∧
        (((run k).lds g).read place).toNat = Phase.word ⟨p.number, p.pending + state.asked.length + state.coming, state.limit, 0⟩ ∧
        ∀ parity, p.complete parity = ((decide (state.limit ≤ (((run k).lds g).read place).toNat)).toNat != parity % 2)

/-- An arrival too many is visible in the phases: exactly then the arrivals reach into the next phase. -/
def ExcessExpected : Prop :=
  ∀ (p : Phase) (count : Nat), p.Valid → p.tx = 0 →
    (p.pending < count ↔ p.number + 2 ≤ (p.arrivals count).number ∨
      (p.arrivals count).number = p.number + 1 ∧ (p.arrivals count).pending < p.expected)

/-! ### A numbered barrier whose rounds have different thread counts

PTX takes the thread count from the instructions of the round, so the next round may have another. AMD has one word for each count. -/

/-- The round of one barrier, with the count of the first arrival, and how many rounds have ended for each count. -/
structure CountedRounds where
  ended : Nat → Nat := fun _ => 0
  warps : List Nat := []
  count : Nat := 0

/-- An arrival in a round that other warps have begun with another count is an error in PTX, and so is a count that is no positive multiple of 32. -/
def CountedRounds.Wrong (rounds : CountedRounds) (arrival : Nat × Nat) : Prop :=
  arrival.2 = 0 ∨ arrival.2 % 32 ≠ 0 ∨ (rounds.warps ≠ [] ∧ arrival.2 ≠ rounds.count)

def CountedRounds.next (rounds : CountedRounds) (arrival : Nat × Nat) : CountedRounds :=
  let warps := rounds.warps ++ [arrival.1]
  if arrival.2 ≤ 32 * warps.length then { ended := Function.update rounds.ended arrival.2 (rounds.ended arrival.2 + 1), warps := [], count := arrival.2 }
  else { rounds with warps := warps, count := arrival.2 }

def CountedRounds.after (rounds : CountedRounds) (arrivals : List (Nat × Nat)) : CountedRounds := arrivals.foldl CountedRounds.next rounds

def CountedFails (arrivals : List (Nat × Nat)) : Prop :=
  ∃ before arrival rest, arrivals = before ++ arrival :: rest ∧ (CountedRounds.after {} before).Wrong arrival

/-- The words of the counts after the arrivals. Each arrival is one at the word of its count. -/
def countedWords (words : Nat → Phase) (arrivals : List (Nat × Nat)) : Nat → Phase :=
  arrivals.foldl (fun words arrival => Function.update words arrival.2 ((words arrival.2).arrive 1)) words

/-- As long as the history does not fail, the word of each count has the rounds of that count that have ended, and misses the arrivals that the open round
misses. So the wait of an arrival ends exactly when its round does. -/
def CountedRoundsExpected : Prop :=
  ∀ arrivals : List (Nat × Nat), (∀ arrival ∈ arrivals, arrival.2 ≤ 32 * phaseMost) → ¬CountedFails arrivals →
    let rounds := CountedRounds.after {} arrivals
    let words := countedWords (fun count => Phase.init (count / 32)) arrivals
    ∀ count, 0 < count → count % 32 = 0 → count ≤ 32 * phaseMost →
      (words count).Valid ∧ (words count).tx = 0 ∧ (words count).expected = count / 32 ∧ (words count).number = rounds.ended count ∧
      (words count).pending = count / 32 - if count = rounds.count then rounds.warps.length else 0

end AMDGPU.Lowering.Rows
