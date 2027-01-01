import AMDGPU.Reconstruct.ChoicesSpec
import AMDGPU.Reconstruct.RefuteSpec

/-!
The conclusion of a certificate for a specification that several final memories may meet.

`Correct` names one final memory. If memory decides which of several words remains, a certificate
has to hold for each of them. `Meets` states the specification for every finished execution and
includes the wait states, so a certificate can leave out neither. `Lowering.MemSpec.Verified` uses
it with `post := fun after => S.post 𝕜 L before after ∧ S.frame 𝕜 L before after`.
-/

namespace AMDGPU.Machine

/-- Every execution of the launch respects the wait states of `target`, is free of faults, makes
progress and ends within a common bound, and each final memory satisfies `post`. Waves may only
conflict by storing to one cell at bytes of `shared`, or one number to an LDS cell at bytes of `joined`.
Without `joined`, `fun _ => False` excludes every race. -/
def Meets {Group : Type} [DecidableEq Group] {waves : Nat} (target : Target) (program : Program)
    (access : Access) (start : Machine Group waves) (shared : Nat → Prop) (post : Memory → Prop)
    (joined : Group → Nat → Number → Prop := fun _ _ _ => False) : Prop :=
  ∃ bound, start.CertifiedWith target program access shared post bound joined

/-- What `Meets` says without the structure around it. An execution finishes, so the claim about
finished executions is not vacuous. It holds for the memory that is left once the caches are written back, in whatever
order that happens, and `global` is one such memory (`leaves_global`). -/
def MeetsExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat) (target : Target) (program : Program)
    (access : Access) (start : Machine Group waves) (shared : Nat → Prop) (post : Memory → Prop)
    (joined : Group → Nat → Number → Prop), start.Meets target program access shared post joined →
    start.Spaced target program ∧ (∃ m, Reachable program start m ∧ m.Finished) ∧
      (∀ m, Reachable program start m → (∀ g i, ¬(m.wave g i).Faulty program access) ∧
        ((∀ byte, ¬shared byte) → m.Harmless) ∧
        ((∀ byte, ¬shared byte) → (∀ g byte number, ¬joined g byte number) → ¬m.Race) ∧ (m.Finished → ∀ memory, m.Leaves memory → post memory))

/-- The specification also holds for what the dispatch leaves in memory, in whatever order the L2 caches of the
workgroups are written back after it. -/
def MeetsLeavesExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat) (target : Target) (program : Program)
    (access : Access) (start : Machine Group waves) (shared : Nat → Prop) (post : Memory → Prop)
    (joined : Group → Nat → Number → Prop), start.Meets target program access shared post joined →
    ∀ m, Reachable program start m → m.Finished → ∀ memory, m.Leaves memory → post memory

/-- A longer list of shared or joined bytes and a weaker claim are easier to meet. -/
def MeetsMonoExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat) (target : Target) (program : Program)
    (access : Access) (start : Machine Group waves) (shared shared' : Nat → Prop)
    (post post' : Memory → Prop) (joined joined' : Group → Nat → Number → Prop),
    (∀ byte, shared byte → shared' byte) → (∀ g byte number, joined g byte number → joined' g byte number) →
    (∀ memory, post memory → post' memory) → start.Meets target program access shared post joined →
    start.Meets target program access shared' post' joined'

/-- With one final memory and no shared bytes, `Meets` is the claim that certificates have made so
far, together with the wait states. -/
def MeetsOneExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat) (target : Target) (program : Program)
    (access : Access) (start : Machine Group waves) (post : Memory → Prop),
    (∃ final bound, start.Certified target program access final bound ∧ post final) →
    start.Meets target program access (fun _ => False) post

/-- The same from `Correct` and one check of the program. -/
def MeetsCorrectExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat) (target : Target) (program : Program)
    (length : Nat) (access : Access) (start : Machine Group waves) (post : Memory → Prop),
    (∀ pc, length ≤ pc → program pc = none) → Instr.unspaced target program length = [] →
    (∃ final bound, start.Correct program access final bound ∧ post final) →
    start.Meets target program access (fun _ => False) post

/-- A family of plans meets a specification that holds for the final memory of every choice. -/
def MeetsChoicesExpected : Prop :=
  ∀ (Group Choice : Type) [DecidableEq Group] [Fintype Group] [Nonempty Choice] (waves : Nat)
    (plan : Choice → Plan Group waves) (cells : Choice → Cells Group waves)
    (path : Choice → Plan.Path Group waves) (target : Target) (program : Program) (length : Nat)
    (access : Access) (start : Machine Group waves) (steps : Nat) (post : Memory → Prop),
    (∀ pc, length ≤ pc → program pc = none) → Instr.unspaced target program length = [] →
    (∀ c g i, (path c).length g i ≤ steps) → Plan.Choices plan cells path program access start →
    (∀ c final, (plan c).Outcome (cells c) final → post final) →
    start.Meets target program access (fun byte => ∃ c, (cells c).cell byte ≠ none) post
      (fun g byte number => ∃ c interval cell, (cells c).joint g interval byte = some cell ∧ cell.number = number)

/-- Without shared cells the final memory of a choice is the one its plan names. `joined` lists at least
the bytes of the joint words. -/
def MeetsPlansExpected : Prop :=
  ∀ (Group Choice : Type) [DecidableEq Group] [Fintype Group] [Nonempty Choice] (waves : Nat)
    (plan : Choice → Plan Group waves) (cells : Choice → Cells Group waves)
    (path : Choice → Plan.Path Group waves) (target : Target) (program : Program) (length : Nat)
    (access : Access) (start : Machine Group waves) (steps : Nat) (post : Memory → Prop)
    (joined : Group → Nat → Number → Prop),
    (∀ pc, length ≤ pc → program pc = none) → Instr.unspaced target program length = [] →
    (∀ c g i, (path c).length g i ≤ steps) → Plan.Choices plan cells path program access start →
    (∀ c byte, (cells c).cell byte = none) →
    (∀ c g interval byte cell, (cells c).joint g interval byte = some cell → joined g byte cell.number) →
    (∀ c, post (plan c).globalEnd) →
    start.Meets target program access (fun _ => False) post joined

/-- The frame needs no proof of its own. Bytes that the launch does not allow writing keep their
value in every outcome. -/
def MeetsFrameExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat) (target : Target) (program : Program)
    (access : Access) (start : Machine Group waves) (shared : Nat → Prop) (post : Memory → Prop)
    (joined : Group → Nat → Number → Prop),
    start.Launched → start.Meets target program access shared post joined →
    start.Meets target program access shared (fun after =>
      post after ∧ ∀ byte, ¬access.writable byte → after byte = start.global byte) joined

/-- A computed schedule refutes `Meets` when it ends in a violation or breaks a wait state. A race
only refutes it if no byte is shared or joined. -/
def MeetsRefutationExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat) (target : Target) (program : Program)
    (access : Access) (shared : Nat → Prop) (post : Memory → Prop) (joined : Group → Nat → Number → Prop)
    (start m : Machine Group waves)
    (schedule : List (Agent Group waves)), start.run? program schedule = some m →
    (m.GoesWrong program access ∨ (m.Race ∧ (∀ byte, ¬shared byte) ∧ ∀ g byte number, ¬joined g byte number) ∨
      (m.Finished ∧ ∃ memory, m.Leaves memory ∧ ¬post memory) ∨
      ∃ g i, Instr.wellSpaced target (start.issuedBy program g i schedule) = false) →
    ¬start.Meets target program access shared post joined

end AMDGPU.Machine

namespace AMDGPU.Plan

variable {Group : Type} {waves : Nat} (P : Plan Group waves)

/-- A store that `NextWith.share` accepts: to bytes its wave owns with the planned value, to shared
global cells, to mixed LDS bytes, or to joint LDS cells. -/
structure ShareValid (C : Cells Group waves) (access : Access) (g : Group) (i : Fin waves)
    (interval : Nat) (op : Pending) : Prop where
  allowed : op.Allowed access
  store : op.reads = []
  stores : ∀ space, ∀ entry ∈ op.stores space, (∀ k < op.size,
    P.Owned g i interval space (entry.1 + k) ∧
    P.target g interval space (entry.1 + k) = wordByte entry.2 k) ∨
    (space = .global ∧ C.Takes (g, i) op.size entry) ∨
    (space = .lds ∧ P.Mixes C g i interval op.size entry) ∨
    space = .lds ∧ C.Joins g interval op entry
  plain : op.isLate = false := by rfl

/-- An LDS store of whole words by the waves that own them, where lanes may meet with different
values. This is what a certificate shows of each lane. -/
def MixedStoreExpected : Prop :=
  ∀ (Group : Type) (waves : Nat) (P : Plan Group waves) (C : Cells Group waves) (access : Access)
    (g : Group) (i : Fin waves) (interval : Nat) (writes : List (Nat × Word)) (words : Nat),
    (∀ entry ∈ writes, entry.1 % 4 = 0 ∧ entry.1 + 4 ≤ access.ldsBytes ∧
      ∀ k < 4, P.Owned g i interval .lds (entry.1 + k) ∧ C.mixed g interval (entry.1 + k)) →
    P.ShareValid C access g i interval (.store .lds writes words)

/-- The point after issuing an operation, as `Next.vm` and `Next.lgkm` write it. -/
def issue (g : Group) (x : Point) (queue : Queue) (op : Pending) (next : Nat) : Point :=
  let y := { x with
    regs := x.regs.setAll (op.writes (P.view g x.interval)), pc := next
    issued := op :: x.issued, recent := op :: x.recent }
  match queue with
  | .vm => { y with vm := x.vm ++ [op] }
  | .lgkm => { y with lgkm := x.lgkm ++ [op] }
  | .flat => { y with lgkm := x.lgkm ++ [op], flat := op :: x.flat }

/-- An operation that is valid by itself, or valid as a store to shared or mixed bytes, gives the
next point of a path with cells. -/
def IssueExpected : Prop :=
  ∀ (Group : Type) (waves : Nat) (P : Plan Group waves) (C : Cells Group waves)
    (program : Program) (access : Access) (g : Group) (i : Fin waves) (x : Point) (instr : Instr)
    (size : Nat) (queue : Queue) (op : Pending), x.finished = false →
    program x.pc = some (instr, size) → (∀ old ∈ x.vm ++ x.lgkm, old.hazard instr = false) →
    instr.effect x.regs (x.pc + size) = .memory queue op →
    P.OpValid access g i x.interval op ∨ P.ShareValid C access g i x.interval op →
    (queue = .flat → C.flats) →
    P.NextWith C program access g i x (P.issue g x queue op (x.pc + size))

end AMDGPU.Plan
