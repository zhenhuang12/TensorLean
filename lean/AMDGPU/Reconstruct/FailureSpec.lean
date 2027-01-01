import AMDGPU.Lowering.Instr.WarpBarrierSpec
import AMDGPU.Reconstruct.RemoteCodeSpec
import AMDGPU.Reconstruct.TensorAllocSpec

/-! Expected statements for the failure states of the allocator and of `clusterlaunchcontrol`, which PTX keeps in `tmemClosed` and `clcFailed`.

Both only mark programs that PTX leaves undefined. The code of AMD has no such state in memory: it hands out columns after a `relinquish`, and
answers a request after a failed one. So the state is taken from the history of the operations, as the steps of a run give it, and a history fails where
PTX goes wrong. A certificate has to show that no history of the program fails. -/

namespace AMDGPU.Lowering.Rows

variable {Group : Type} [DecidableEq Group] {waves : Nat}

/-! ### The allocator -/

/-- An operation that took effect, in the CTAs of `ranksOf which`. -/
inductive AllocEvent
  | alloc (which : Option Bool) (n first : Nat)
  | dealloc (which : Option Bool) (first n : Nat)
  | relinquish (which : Option Bool)

/-- `tmemLive` and `tmemClosed`. -/
structure AllocState where
  live : Live := fun _ => []
  closed : Bool → Bool := fun _ => false

/-- What `allocOp` rejects: an allocation after a `relinquish` in one of the CTAs or with a bad count, and a deallocation of what is not live. -/
def AllocEvent.Wrong (state : AllocState) : AllocEvent → Prop
  | alloc which n _ => (∃ rank ∈ ranksOf which, state.closed rank = true) ∨ ¬ValidColumns n
  | dealloc which first n => ∃ rank ∈ ranksOf which, (first, n) ∉ state.live rank
  | relinquish _ => False

def AllocState.next (state : AllocState) : AllocEvent → AllocState
  | .alloc which n first => { state with live := state.live.alloc (ranksOf which) first n }
  | .dealloc which first n => { state with live := state.live.dealloc (ranksOf which) first n }
  | .relinquish which => { state with closed := fun rank => decide (rank ∈ ranksOf which) || state.closed rank }

def AllocState.after (state : AllocState) (events : List AllocEvent) : AllocState := events.foldl AllocState.next state

/-- Some operation of the history is wrong in the state that it meets. -/
def AllocFails (events : List AllocEvent) : Prop := ∃ before event rest, events = before ++ event :: rest ∧ event.Wrong (AllocState.after {} before)

/-- An allocation fails exactly if one of its CTAs has given up the permit before, or the count is bad. A `relinquish` never fails. -/
def AllocFailsExpected : Prop :=
  ∀ (before : List AllocEvent) (which : Option Bool),
    (∀ n first, (AllocEvent.alloc which n first).Wrong (AllocState.after {} before) ↔
      (∃ gone, .relinquish gone ∈ before ∧ ∃ rank ∈ ranksOf which, rank ∈ ranksOf gone) ∨ ¬ValidColumns n) ∧
    ¬(AllocEvent.relinquish which).Wrong (AllocState.after {} before)

/-- The operations that change the word. -/
def AllocEvent.moves : AllocEvent → Bool
  | relinquish _ => false
  | _ => true

/-- What `AllocExpected`, `DeallocExpected` and `PairedExpected` say of the step at which the operation takes effect. -/
def AllocEvent.Lands (before after : Word) : AllocEvent → Prop
  | alloc which n first => ∀ live, Columns live before → Lowest live (ranksOf which) n first ∧ Columns (live.alloc (ranksOf which) first n) after
  | dealloc which first n => ∀ live, Columns live before → (∀ rank ∈ ranksOf which, (first, n) ∈ live rank) →
      Columns (live.dealloc (ranksOf which) first n) after
  | relinquish _ => True

/-- `events t` are the operations that take effect at step `t`. At most one of them changes the word, and no other step does. -/
structure AllocHistory (run : Nat → Machine Group waves) (place : Nat) (events : Nat → List AllocEvent) : Prop where
  one : ∀ t, ((events t).filter AllocEvent.moves).length ≤ 1
  lands : ∀ t, ∀ event ∈ events t, event.Lands (columnWord (run t) place) (columnWord (run (t + 1)) place)
  quiet : ∀ t, (events t).filter AllocEvent.moves = [] → columnWord (run (t + 1)) place = columnWord (run t) place

/-- As long as the history does not fail, the word stands for the live allocations that PTX has, and each allocation gets the columns that PTX gives it. -/
def AllocHistoryExpected (Group : Type) [DecidableEq Group] (waves : Nat) : Prop :=
  ∀ (run : Nat → Machine Group waves) (place : Nat) (events : Nat → List AllocEvent), AllocHistory run place events →
    Columns (fun _ => []) (columnWord (run 0) place) → ∀ k, let past := (List.range k).flatMap events
    ¬AllocFails past → Columns (AllocState.after {} past).live (columnWord (run k) place) ∧
      ∀ before which n first rest, past = before ++ .alloc which n first :: rest → Lowest (AllocState.after {} before).live (ranksOf which) n first

/-! ### Requests for clusters -/

/-- What a CTA does with `clusterlaunchcontrol`: it sends a request, asks an answer whether a cluster was canceled, or asks it for the cluster. -/
inductive ClaimEvent
  | request
  | isCanceled (answer : Option Nat)
  | first (answer : Option Nat)

/-- PTX goes wrong at a request after the CTA has observed a failed one, and where the cluster of a failed request is asked for. `clcFailed` is whether
`isCanceled none` is in the history. -/
def ClaimFails (events : List ClaimEvent) : Prop :=
  (∃ before rest, events = before ++ .request :: rest ∧ .isCanceled none ∈ before) ∨ .first none ∈ events

/-- On AMD a request after a failed one is no error: it fails too, as long as the counter does not wrap. So the code of a program whose history fails still
has one meaning, and a program that stops at the first failure makes the same requests on both. -/
def LateRequestExpected (Group : Type) [DecidableEq Group] (waves : Nat) : Prop :=
  ∀ (program : Program) (place clusters : Nat) (handed : List Nat) (m : Machine Group waves), Claims program place handed m → handed.length < 2 ^ 32 →
    ∀ earlier later number number' : Nat, earlier < later → handed[earlier]? = some number → handed[later]? = some number' → clusters ≤ number →
      decodeAnswer (answerWord clusters number) = none ∧ decodeAnswer (answerWord clusters number') = none

/-- The bound of `ClaimsExpected` is real. After `2 ^ 32` claims the counter is back at 0, and the next claim gets the number of the first cluster again. -/
def ClaimsWrapExpected (Group : Type) [DecidableEq Group] (waves : Nat) : Prop :=
  ∀ (program : Program) (place : Nat) (handed : List Nat) (m m' : Machine Group waves), Claims program place handed m → handed.length = 2 ^ 32 →
    m.Step program m' → counter m' place = (counter m place + 1) % 2 ^ 32 → Claims program place (handed ++ [0]) m' ∧ handed[0]? = some 0

end AMDGPU.Lowering.Rows
