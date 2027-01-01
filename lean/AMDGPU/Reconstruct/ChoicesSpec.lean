import AMDGPU.Reconstruct.CertifiedSpec
import AMDGPU.Reconstruct.Schedule

/-! Expected statements for programs in which the lanes of one LDS store have different values for
one address.

The architecture leaves the bits of a NaN open, so lanes that reduce the same row may store
different words to the LDS address of the row, and memory decides which of them remains. The
registers of later intervals depend on that word. The same holds for a joint word, to which several waves
store one number. `Choices` therefore has one plan for each way the
stores may turn out. The result names the launch and no value is excluded, so no fault, no race,
progress, termination, the footprint and the frame hold for NaN inputs too. -/

namespace AMDGPU.Plan

/-- A family of plans for one launch. Each choice has a plan that is valid for the LDS stores as
they turn out under it. -/
structure Choices {Group Choice : Type} {waves : Nat} (plan : Choice → Plan Group waves)
    (cells : Choice → Cells Group waves) (path : Choice → Path Group waves) (program : Program)
    (access : Access) (start : Machine Group waves) : Prop where
  valid : ∀ c, (plan c).ValidWith (cells c) program access start (path c)
  /-- The words of a mixed store may land in any order. For every order some choice has the LDS that
  results at the end of the interval. It has the same LDS up to the start of the interval, and the
  same LDS in other workgroups. -/
  adapts : ∀ c g i n, n < (path c).length g i → ∀ op order,
    ((path c).point g i (n + 1)).recent = op :: ((path c).point g i n).recent →
    (∃ byte, (cells c).mixed g ((path c).point g i n).interval byte ∧ op.StoresAt .lds byte) →
    order.Perm (op.puts (plan c).globalEnd .lds) →
    ∃ c', (∀ h interval, h ≠ g ∨ interval ≤ ((path c).point g i n).interval →
        (plan c').ldsAt h interval = (plan c).ldsAt h interval) ∧
      (plan c').ldsAt g (((path c).point g i n).interval + 1) =
        ((plan c).ldsAt g (((path c).point g i n).interval + 1)).put op.size order
  /-- Every choice has the same joint cells. -/
  joint_same : ∀ c c', (cells c').joint = (cells c).joint := by exact fun _ _ => rfl
  /-- Each word of a joint cell may end the interval with any of the values that are stored to it. For every
  combination some choice has the LDS that results, with the same LDS up to the start of the interval and
  in other workgroups. -/
  joins : ∀ c g interval (value : Nat → Word), interval < (path c).barriers g →
    (∃ byte, (cells c).joint g interval byte ≠ none) →
    (∀ byte cell, (cells c).joint g interval byte = some cell →
      (cells c).joined g interval (cell.word byte) (value (cell.word byte))) →
    ∃ c', (∀ h s, h ≠ g ∨ s ≤ interval → (plan c').ldsAt h s = (plan c).ldsAt h s) ∧
      (∀ byte, (cells c).joint g interval byte = none →
        (plan c').ldsAt g (interval + 1) byte = (plan c).ldsAt g (interval + 1) byte) ∧
      ∀ byte cell, (cells c).joint g interval byte = some cell →
        (plan c').ldsAt g (interval + 1) byte =
          wordByte (value (cell.word byte)) (byte - cell.word byte) := by
          exact fun _ _ _ _ _ ⟨_, joint⟩ => (joint rfl).elim

/-- Every execution of a family of plans is free of faults, makes progress and ends. The only conflicts
in LDS are stores of one number to a joint word, and in global memory stores to one shared cell. The final global memory
is the one of some choice. `steps` bounds the instructions of a wave. -/
def ChoicesExpected : Prop :=
  ∀ (Group Choice : Type) [DecidableEq Group] [Fintype Group] [Nonempty Choice] (waves : Nat)
    (plan : Choice → Plan Group waves) (cells : Choice → Cells Group waves)
    (path : Choice → Path Group waves) (program : Program) (access : Access)
    (start : Machine Group waves) (steps : Nat), (∀ c g i, (path c).length g i ≤ steps) →
    Choices plan cells path program access start →
    ∃ bound, start.CorrectWith program access (fun byte => ∃ c, (cells c).cell byte ≠ none)
      (fun final => ∃ c, (plan c).Outcome (cells c) final) bound
      (fun g byte number => ∃ c interval cell, (cells c).joint g interval byte = some cell ∧ cell.number = number)

/-- If every choice leaves the same global memory and no cell is shared and no word joint, the launch has the one
result that a single plan gives. This is the case where the stored values that differ do not reach
global memory, such as lanes that store equal numbers. -/
def SingleResultExpected : Prop :=
  ∀ (Group Choice : Type) [DecidableEq Group] [Fintype Group] [Nonempty Choice] (waves : Nat)
    (plan : Choice → Plan Group waves) (cells : Choice → Cells Group waves)
    (path : Choice → Path Group waves) (program : Program) (access : Access)
    (start : Machine Group waves) (steps : Nat) (final : Memory),
    (∀ c g i, (path c).length g i ≤ steps) → Choices plan cells path program access start →
    (∀ c byte, (cells c).cell byte = none) → (∀ c g interval byte, (cells c).joint g interval byte = none) →
    (∀ c, (plan c).globalEnd = final) →
    ∃ bound, start.Correct program access final bound

/-- A single plan without mixed and joint bytes is a family with one choice. -/
def OneChoiceExpected : Prop :=
  ∀ (Group : Type) (waves : Nat) (plan : Plan Group waves) (cells : Cells Group waves)
    (path : Path Group waves) (program : Program) (access : Access) (start : Machine Group waves),
    (∀ g interval byte, ¬cells.mixed g interval byte) →
    (∀ g interval byte, cells.joint g interval byte = none) →
    plan.ValidWith cells program access start path →
    Choices (fun _ : Unit => plan) (fun _ => cells) (fun _ => path) program access start

/-- A program that passes the wait-state check gets the whole conclusion of a certificate. -/
def ChoicesCertifiedExpected : Prop :=
  ∀ (Group Choice : Type) [DecidableEq Group] [Fintype Group] [Nonempty Choice] (waves : Nat)
    (plan : Choice → Plan Group waves) (cells : Choice → Cells Group waves)
    (path : Choice → Path Group waves) (target : Target) (program : Program) (length : Nat)
    (access : Access) (start : Machine Group waves) (steps : Nat),
    (∀ pc, length ≤ pc → program pc = none) → Instr.unspaced target program length = [] →
    (∀ c g i, (path c).length g i ≤ steps) → Choices plan cells path program access start →
    ∃ bound, start.CertifiedWith target program access
      (fun byte => ∃ c, (cells c).cell byte ≠ none)
      (fun final => ∃ c, (plan c).Outcome (cells c) final) bound
      (fun g byte number => ∃ c interval cell, (cells c).joint g interval byte = some cell ∧ cell.number = number)

/-- What `CorrectWith` says of memory, whatever its outcome is: no operation leaves the allowed
bytes, the others keep their value in every state, and some execution finishes. Without shared and
joined bytes no race is reachable. -/
def OutcomeFrameExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat) (program : Program) (access : Access)
    (start : Machine Group waves) (shared : Nat → Prop) (outcome : Memory → Prop) (bound : Nat)
    (joined : Group → Nat → Number → Prop),
    start.Launched → start.CorrectWith program access shared outcome bound joined →
    (∀ m, Machine.Reachable program start m →
      (∀ g i, ∀ op ∈ (m.wave g i).outstanding, op.Allowed access) ∧
      (∀ byte, ¬access.writable byte → m.global byte = start.global byte) ∧
      (∀ g byte, access.ldsBytes ≤ byte → m.lds g byte = start.lds g byte) ∧
      ((∀ byte, ¬shared byte) → (∀ g byte number, ¬joined g byte number) → ¬m.Race)) ∧
    ∃ m, Machine.Reachable program start m ∧ m.Finished

/-- What a store leaves when its lanes meet only at equal addresses, for every landing order: each
address holds one of the words stored there. A family that is indexed by these words satisfies
`Choices.adapts`. -/
def PicksExpected : Prop :=
  ∀ (size : Nat) (entries order : List (Nat × Word)), order.Perm entries →
    (∀ a ∈ entries, ∀ b ∈ entries, a.1 < b.1 + size → b.1 < a.1 + size → a.1 = b.1) →
    ∃ pick : Nat → Word, (∀ entry ∈ entries, (entry.1, pick entry.1) ∈ entries) ∧
      ∀ (memory : Memory), ∀ entry ∈ entries, ∀ k < size,
        memory.put size order (entry.1 + k) = wordByte (pick entry.1) k

/-- An instance in which the choice shows. Lanes 0 and 1 of a wave store 1 and 2 to one LDS word.
After a barrier the lanes load the word and store it to global memory. There is no race, and both
values are possible, so no single final memory is correct. -/
def EitherLaneExpected : Prop :=
  ∃ (program : Program) (access : Access) (start : Machine Unit 1),
    (∃ bound, start.CorrectWith program access (fun _ => False)
      (fun final => final.read 0 = 1 ∨ final.read 0 = 2) bound) ∧
    ∀ value ∈ [(1 : Word), 2], ∃ m, Machine.Reachable program start m ∧ m.Finished ∧
      m.global.read 0 = value

end AMDGPU.Plan
