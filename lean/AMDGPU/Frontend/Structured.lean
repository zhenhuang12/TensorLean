import AMDGPU.Frontend.Kernel
import AMDGPU.Semantics.WaitStates

/-!
Structured control flow of a decoded program. `translate` finds the blocks reachable from an entry
point and nests them into conditionals, loops with one head, and blocks that code can leave early
(Ramsey, "Beyond Relooper", ICFP 2022). No instruction is copied, and every statement names its
instructions by their word offset. `Stmt.start` checks a statement against the program instruction by
instruction, and `translate` returns only statements that pass, so the search itself is not trusted.
A program without such a structure is an error that names the branch.
-/

namespace AMDGPU.Frontend

/-- A decoded program: one entry for each word, as `Decode.code` returns it. -/
abbrev Table := List (Option (Instr × Nat))

/-- Execution always continues with the next instruction. -/
def isPlain : Instr → Bool
  | .endpgm | .branch _ | .cbranch .. => false
  | _ => true

inductive Stmt where
  | skip
  /-- the instructions from word `start` up to word `stop`, none of which branches -/
  | code (start stop : Nat)
  /-- the `s_branch` at `pc`, to whatever follows this statement -/
  | jump (pc : Nat)
  | seq (first second : Stmt)
  /-- the conditional branch at `pc` -/
  | ite (pc : Nat) (taken otherwise : Stmt)
  /-- `leave 0` in `body` continues after the block -/
  | block (body : Stmt)
  /-- The end of `body` and `leave 0` in it continue at the loop's head, the word `head`. -/
  | loop (head : Nat) (body : Stmt)
  /-- Leave the enclosing block, or continue the enclosing loop, `depth` levels out. -/
  | leave (depth : Nat)
  /-- the `s_endpgm` at `pc` -/
  | exit (pc : Nat)
  deriving DecidableEq, Repr

namespace Stmt

/-- The program from word `start` on reaches word `stop` through plain instructions. `inside` words
belong to the previous instruction. -/
def straight (stop : Nat) : (inside start : Nat) → Table → Bool
  | 0, start, [] => start == stop
  | 0, start, entry :: rest =>
    start == stop || match entry with
      | some (instr, size + 1) => isPlain instr && straight stop size (start + 1) rest
      | _ => false
  | inside + 1, start, _ :: rest => straight stop inside (start + 1) rest
  | _ + 1, _, [] => false

/-- The word at which a statement starts, if it matches the program: `next` is where execution goes
after it, and `labels` where `leave` goes. -/
def start (table : Table) (next : Nat) : (labels : List Nat) → Stmt → Option Nat
  | _, .skip => some next
  | _, .code first stop =>
    if stop = next ∧ straight stop 0 first (table.drop first) then some first else none
  | _, .jump pc => match table[pc]?.join with
    | some (.branch offset, size) =>
      if ((pc + size : Nat) + offset).toNat = next then some pc else none
    | _ => none
  | labels, .seq first second =>
    (start table next labels second).bind fun middle => start table middle labels first
  | labels, .ite pc taken otherwise => match table[pc]?.join with
    | some (.cbranch _ offset, size) =>
      if start table next labels taken = some ((pc + size : Nat) + offset).toNat ∧
        start table next labels otherwise = some (pc + size) then some pc else none
    | _ => none
  | labels, .block body => start table next (next :: labels) body
  | labels, .loop head body =>
    if start table head (head :: labels) body = some head then some head else none
  | labels, .leave depth => labels[depth]?
  | _, .exit pc => match table[pc]?.join with
    | some (.endpgm, _) => some pc
    | _ => none

/-- Every pass through the statement executes an instruction. -/
def progress : Stmt → Bool
  | .skip | .leave _ => false
  | .code first stop => first != stop
  | .jump _ | .ite .. | .exit _ => true
  | .seq first _ => first.progress
  | .block body | .loop _ body => body.progress

/-- Every loop executes an instruction in each iteration. -/
def loopsProgress : Stmt → Bool
  | .seq first second | .ite _ first second => first.loopsProgress && second.loopsProgress
  | .block body => body.loopsProgress
  | .loop _ body => body.progress && body.loopsProgress
  | _ => true

/-- The heads of the loops, outer ones first. -/
def heads : Stmt → List Nat
  | .seq first second | .ite _ first second => first.heads ++ second.heads
  | .block body => body.heads
  | .loop head body => head :: body.heads
  | _ => []

/-- The matching structured statement for execution from `entry`. -/
def Matches (table : Table) (entry : Nat) (s : Stmt) : Prop :=
  s.start table table.length [] = some entry ∧ s.loopsProgress = true

instance (table : Table) (entry : Nat) (s : Stmt) : Decidable (s.Matches table entry) :=
  inferInstanceAs (Decidable (_ ∧ _))

end Stmt

/-! ### Finding the structure -/

/-- How a block ends. The words are the branch itself and where it goes. -/
inductive Ending where
  | fall (next : Nat)
  | jump (pc next : Nat)
  | cond (pc taken otherwise : Nat)
  | exit (pc : Nat)

def Ending.targets : Ending → List Nat
  | .fall next | .jump _ next => [next]
  | .cond _ taken otherwise => [taken, otherwise]
  | .exit _ => []

structure Block where
  start : Nat
  stop : Nat
  ending : Ending

/-- The instructions that end a block. -/
def endings : (pc : Nat) → Table → List Ending
  | _, [] => []
  | pc, entry :: rest =>
    let later := endings (pc + 1) rest
    match entry with
    | some (.endpgm, _) => .exit pc :: later
    | some (.branch offset, size) => .jump pc ((pc + size : Nat) + offset).toNat :: later
    | some (.cbranch _ offset, size) =>
      .cond pc ((pc + size : Nat) + offset).toNat (pc + size) :: later
    | _ => later

def Ending.pc : Ending → Nat
  | .fall next => next
  | .jump pc _ | .cond pc .. | .exit pc => pc

/-- The block from `start` to the first branch or the next word that something branches to. -/
def blockAt (ends : List Ending) (leaders : List Nat) (start : Nat) : Result Block :=
  let ending := ends.find? fun e => start ≤ e.pc
  let leader := (leaders.filter (start < ·)).min?
  match ending, leader with
  | some ending, some leader =>
    if leader ≤ ending.pc then .ok ⟨start, leader, .fall leader⟩ else .ok ⟨start, ending.pc, ending⟩
  | some ending, none => .ok ⟨start, ending.pc, ending⟩
  | none, _ => .error s!"word {start}: execution runs past the end of the code"

/-- Blocks reachable from `start` that are not in `seen`, in postorder, before `seen`. The result is
in reverse postorder: a block comes before all blocks it reaches without a backward edge. -/
def reach (block : Nat → Result Block) : (fuel start : Nat) → (open_ : List Nat) →
    (seen : List Block) → Result (List Block)
  | 0, start, _, _ => .error s!"word {start}: control flow too deep"
  | fuel + 1, start, open_, seen =>
    if open_.contains start || seen.any (·.start == start) then .ok seen else do
      let here ← block start
      let seen ← here.ending.targets.reverse.foldlM
        (fun seen target => reach block fuel target (start :: open_) seen) seen
      return here :: seen

/-- The control flow graph from an entry point, its blocks in reverse postorder. -/
structure Graph where
  blocks : List Block

namespace Graph

def position (g : Graph) (start : Nat) : Nat := g.blocks.findIdx (·.start == start)

def targetsOf (g : Graph) (start : Nat) : List Nat :=
  ((g.blocks.find? (·.start == start)).map (·.ending.targets)).getD []

/-- Blocks reachable from the ones in `work` without passing through `avoided`. -/
def reachable (g : Graph) (avoided : Nat) : (fuel : Nat) → (work seen : List Nat) → List Nat
  | 0, _, seen => seen
  | _, [], seen => seen
  | fuel + 1, start :: work, seen =>
    if start = avoided ∨ start ∈ seen then g.reachable avoided fuel work seen
    else g.reachable avoided fuel (g.targetsOf start ++ work) (start :: seen)

/-- For each block, the blocks that every path from the entry to it passes through, without itself. -/
def dominators (g : Graph) (entry : Nat) : List (Nat × List Nat) :=
  let starts := g.blocks.map (·.start)
  let without := starts.map fun avoided =>
    (avoided, g.reachable avoided (3 * starts.length + 1) [entry] [])
  starts.map fun start => (start, (without.filter fun (avoided, reached) =>
    avoided != start && !reached.contains start).map (·.1))

end Graph

/-- What the nesting needs to know of the graph. -/
structure Nesting where
  graph : Graph
  dominators : List (Nat × List Nat)

namespace Nesting

/-- An edge back to the head of a loop. -/
def isBackward (n : Nesting) (source target : Nat) : Bool :=
  n.graph.position target ≤ n.graph.position source

def isHead (n : Nesting) (start : Nat) : Bool :=
  n.graph.blocks.any fun b => b.ending.targets.contains start && n.isBackward b.start start

/-- Reached by several forward edges, so its code follows a block that the edges leave. -/
def isMerge (n : Nesting) (start : Nat) : Bool :=
  1 < (n.graph.blocks.flatMap fun b =>
    b.ending.targets.filter fun t => t == start && !n.isBackward b.start t).length

/-- The closest dominator: the last of them in reverse postorder. -/
def parent? (n : Nesting) (start : Nat) : Option Nat :=
  let above := (n.dominators.lookup start).getD []
  ((n.graph.blocks.map (·.start)).filter above.contains).getLast?

/-- The merge blocks right below `start` in the dominator tree, the last in reverse postorder first. -/
def merges (n : Nesting) (start : Nat) : List Nat :=
  ((n.graph.blocks.map (·.start)).filter fun s => n.parent? s == some start && n.isMerge s).reverse

mutual
  /-- The code of the blocks that `start` dominates. `labels` are the enclosing blocks and loops, by
  the word that `leave` continues at. -/
  def tree (n : Nesting) : (fuel start : Nat) → (labels : List Nat) → Result Stmt
    | 0, start, _ => .error s!"word {start}: control flow too deep"
    | fuel + 1, start, labels =>
      if n.isHead start then
        return .loop start (← n.within fuel start (n.merges start) (start :: labels))
      else n.within fuel start (n.merges start) labels

  /-- Block `start`, inside a block for each merge block that follows. -/
  def within (n : Nesting) : (fuel start : Nat) → (merges labels : List Nat) → Result Stmt
    | 0, start, _, _ => .error s!"word {start}: control flow too deep"
    | fuel + 1, start, merge :: merges, labels => do
      let body ← n.within fuel start merges (merge :: labels)
      return .seq (.block body) (← n.tree fuel merge labels)
    | fuel + 1, start, [], labels => do
      let some b := n.graph.blocks.find? (·.start == start) | .error s!"word {start}: not a block"
      let body : Stmt := if b.start = b.stop then .skip else .code b.start b.stop
      let sequence (last : Stmt) : Stmt := if b.start = b.stop then last else .seq body last
      match b.ending with
      | .fall next => return sequence (← n.edge fuel start next labels)
      | .jump pc next => return sequence (.seq (.jump pc) (← n.edge fuel start next labels))
      | .cond pc taken otherwise =>
        return sequence (.ite pc (← n.edge fuel start taken labels)
          (← n.edge fuel start otherwise labels))
      | .exit pc => return sequence (.exit pc)

  /-- The branch from block `source` to block `target`. -/
  def edge (n : Nesting) : (fuel source target : Nat) → (labels : List Nat) → Result Stmt
    | 0, source, _, _ => .error s!"word {source}: control flow too deep"
    | fuel + 1, source, target, labels =>
      if n.isBackward source target || n.isMerge target then
        match labels.findIdx? (· == target) with
        | some depth => .ok (.leave depth)
        | none => .error s!"word {source}: branch into a loop at word {target}"
      else n.tree fuel target labels
end

end Nesting

/-- The structured program from word `entry` on. -/
def translate (table : Table) (entry : Nat) : Result Stmt := do
  let ends := endings 0 table
  let leaders := ends.flatMap Ending.targets
  let bound := leaders.length + 2
  let graph : Graph := ⟨← reach (blockAt ends leaders) bound entry [] []⟩
  let nesting : Nesting := { graph, dominators := graph.dominators entry }
  let s ← nesting.tree (4 * bound) entry []
  if s.Matches table entry then return s
  else .error s!"word {entry}: the code does not match its structure"

end AMDGPU.Frontend
