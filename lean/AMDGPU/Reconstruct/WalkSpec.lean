import AMDGPU.Reconstruct.CrossingSpec

/-! Expected statements for LDS accesses of programs with any control flow between their runs: loops in loops, loops whose
passes alternate between two buffers, and loops with several ends.

The runs are the nodes of a graph, and `next` lists the runs that may follow each. A node stands for a place in the code
together with what is known of the registers there, so one loop body may be several nodes, such as one for the even and one
for the odd passes. An execution is a path of any length. An access outlives its run by fewer than `reach` barriers,
so only runs that are close to each other on a path can meet. -/

namespace AMDGPU.Timeline

open Symbolic

variable {waves nodes : Nat}

/-- Each run on the path may follow the one before. -/
def Path (next : Fin nodes → List (Fin nodes)) (path : List (Fin nodes)) : Prop :=
  path.IsChain fun a b => b ∈ next a

/-- The accesses of the runs of a path, one after the other. -/
def walked (piece : Fin nodes → Piece waves) (path : List (Fin nodes)) : List (Use waves) :=
  laid 0 (path.map piece) (path.map fun _ => 1)

def length (piece : Fin nodes → Piece waves) (path : List (Fin nodes)) : Nat := (path.map fun node => (piece node).period).sum

/-- A run that starts some barriers after the start of an earlier one. -/
abbrev Arrival (nodes : Nat) := Nat × Fin nodes

/-- No access of `first` meets one of the later run. -/
def apart (piece : Fin nodes → Piece waves) (reach : Nat) (first : Fin nodes) (later : Arrival nodes) : Bool :=
  check ((piece first).period + reach) ((piece first).uses ++ (piece later.2).uses.map (·.shift later.1))

/-- The runs after a run, unless they start too late to meet an access of `first`. -/
def onwards (piece : Fin nodes → Piece waves) (next : Fin nodes → List (Fin nodes)) (reach : Nat) (first : Fin nodes)
    (later : Arrival nodes) : List (Arrival nodes) :=
  bif Nat.blt (later.1 + (piece later.2).period) ((piece first).period + reach) then
    (next later.2).map fun node => (later.1 + (piece later.2).period, node) else []

/-- Breadth-first search. `seen` has the arrivals that were looked at, so a loop without barriers ends the search. -/
def explore (piece : Fin nodes → Piece waves) (next : Fin nodes → List (Fin nodes)) (reach : Nat) (first : Fin nodes) :
    (steps : Nat) → (front seen : List (Arrival nodes)) → Bool
  | 0, front, _ => front.isEmpty
  | steps + 1, front, seen => front.all (apart piece reach first) &&
      explore piece next reach first steps
        ((front.flatMap (onwards piece next reach first)).dedup.filter fun later => !(front ++ seen).contains later)
        (front ++ seen)

def walk (piece : Fin nodes → Piece waves) (next : Fin nodes → List (Fin nodes)) (reach steps : Nat) : Bool :=
  (List.finRange nodes).all fun first =>
    check ((piece first).period + reach) (piece first).uses &&
      explore piece next reach first steps ((next first).map fun node => ((piece first).period, node)) []

/-- What the check decides, in both directions: no path has a conflict, and if a run follows another with fewer than `reach`
barriers in the runs between them, it also does so with as many barriers and fewer than `steps` runs between them. -/
def WalkExpected : Prop := ∀ (waves nodes reach steps : Nat) (piece : Fin nodes → Piece waves)
    (next : Fin nodes → List (Fin nodes)), 0 < reach →
  (∀ node, ∀ use ∈ (piece node).uses, use.last < (piece node).period + reach) →
  (walk piece next reach steps = true ↔
    (∀ path, Path next path → check (length piece path + reach) (walked piece path) = true) ∧
    ∀ first middle last, Path next (first :: (middle ++ [last])) → length piece middle < reach →
      ∃ shorter, Path next (first :: (shorter ++ [last])) ∧ length piece shorter = length piece middle ∧
        shorter.length < steps)

/-- A run of a program with its accesses. -/
abbrev Node (waves : Nat) := Stretch waves × (Fin waves → List (Use waves))

def Node.piece (node : Node waves) : Piece waves :=
  ⟨false, node.1.last.interval, (List.finRange waves).flatMap node.2⟩

/-- No LDS operation is outstanding at the end of a run. -/
def idle (last : SymPoint) : Bool := !last.olderLgkm && last.lgkm.all fun dest => dest.lds == .none

/-- The accesses are those of the runs, with the operations that cross barriers, and each run establishes what the runs
after it assume. -/
structure Flow (limit registers : Nat) (twin : Fin waves → Fin waves) (node : Fin nodes → Node waves)
    (next : Fin nodes → List (Fin nodes)) : Prop where
  wf : ∀ n, (node n).1.last.regs.graph.Wf
  within : ∀ n index id, (node n).1.last.regs.sgpr.get index = some id ∨ (node n).1.last.regs.vgpr.get index = some id →
    id < (node n).1.last.regs.graph.size
  bounded : ∀ n, Bounded (node n).1.last.regs.graph (node n).1.events
  view : ∀ n wave, (node n).1.crossed.view limit twin
    (fun wave => ((node n).1.facts wave).values (node n).1.last.regs.graph) wave = some ((node n).2 wave)
  /-- The next run starts with nothing outstanding, so the operations that it lists at its barriers are all there are. -/
  idle : ∀ n, next n ≠ [] → idle (node n).1.last = true
  onward : ∀ n, ∀ after ∈ next n, ∀ wave, (node n).1.reaches (node after).1 registers twin
    (fun wave => ((node n).1.facts wave).values (node n).1.last.regs.graph) wave = true

/-- The environment after the runs of a path. -/
def through (node : Fin nodes → Node waves) : List (Fin nodes) → Env → Env
  | [], env => env
  | first :: rest, env => through node rest ((node first).1.last.after env)

/-- The operations of a wave on a path, each in the interval of its issue. -/
def issuedOn (node : Fin nodes → Node waves) : List (Fin nodes) → Env → List (Nat × Pending)
  | [], _ => []
  | first :: rest, env => operations env (node first).1.last.regs.graph (node first).1.events ++
      issuedOn node rest ((node first).1.last.after env)

/-- The same with the intervals that an operation enters outstanding. -/
def liveOn (node : Fin nodes → Node waves) : List (Fin nodes) → Env → List (Nat × Pending)
  | [], _ => []
  | first :: rest, env => operations env (node first).1.last.regs.graph (crossed (node first).1.events) ++
      liveOn node rest ((node first).1.last.after env)

/-- If the check succeeds, then on every path two waves touch a common byte of LDS in an interval only with the same store,
the operations of one wave in one interval do not meet, and all accesses are aligned and inside `limit` bytes. -/
def FlowExpected : Prop := ∀ (waves nodes limit registers reach steps : Nat) (twin : Fin waves → Fin waves)
    (node : Fin nodes → Node waves) (next : Fin nodes → List (Fin nodes)) (env : Fin waves → Env)
    (path : List (Fin nodes)),
  (∀ wave, twin (twin wave) = twin wave) → Flow limit registers twin node next → 0 < reach →
  (∀ n, ∀ use ∈ (node n).piece.uses, use.last < (node n).piece.period + reach) →
  walk (fun n => (node n).piece) next reach steps = true → Path next path →
  (∀ wave, (env wave).start = 0) →
  (∀ first ∈ path.head?, ∀ wave, ((node first).1.facts wave).Holds (env wave) ∧
    (node first).1.common.Holds (env wave) (env (twin wave))) →
  (∀ wave, ∀ entry ∈ issuedOn node path (env wave), entry ∈ liveOn node path (env wave)) ∧
  (∀ i j, i ≠ j → ∀ a ∈ liveOn node path (env i), ∀ b ∈ liveOn node path (env j), a.1 = b.1 → Meet a.2 b.2 →
    a.2 = b.2 ∧ twin i = twin j ∧ a.2.reads = []) ∧
  (∀ i, (liveOn node path (env i)).Pairwise fun a b => a.1 = b.1 → ¬Meet a.2 b.2) ∧
  ∀ i, ∀ entry ∈ liveOn node path (env i),
    (∀ read ∈ entry.2.reads, read.1 = .lds → read.2 % entry.2.size = 0 ∧ read.2 + entry.2.size ≤ limit) ∧
    ∀ store ∈ entry.2.stores .lds, store.1 % entry.2.size = 0 ∧ store.1 + entry.2.size ≤ limit

/-- The accesses of a run as the check finds them. -/
def Stretch.found (stretch : Stretch waves) (limit : Nat) (twin : Fin waves → Fin waves) (wave : Fin waves) :
    Option (List (Use waves)) :=
  stretch.crossed.view limit twin (fun wave => (stretch.facts wave).values stretch.last.regs.graph) wave

/-- The whole check of a graph of runs. -/
def flows (limit registers reach steps : Nat) (twin : Fin waves → Fin waves) (stretch : Fin nodes → Stretch waves)
    (next : Fin nodes → List (Fin nodes)) : Bool :=
  let node (n : Fin nodes) : Node waves := (stretch n, fun wave => ((stretch n).found limit twin wave).getD [])
  (List.finRange nodes).all (fun n => ((next n).isEmpty || idle (stretch n).last) &&
    (List.finRange waves).all (fun wave => ((stretch n).found limit twin wave).isSome &&
      (next n).all fun after => (stretch n).reaches (stretch after) registers twin
        (fun wave => ((stretch n).facts wave).values (stretch n).last.regs.graph) wave) &&
    (node n).piece.uses.all fun use => Nat.blt use.last ((node n).piece.period + reach)) &&
  walk (fun n => (node n).piece) next reach steps

/-- With well-formed runs, a successful check gives the conditions of `FlowExpected`. -/
def FlowsExpected : Prop := ∀ (waves nodes limit registers reach steps : Nat) (twin : Fin waves → Fin waves)
    (stretch : Fin nodes → Stretch waves) (next : Fin nodes → List (Fin nodes)),
  (∀ n, (stretch n).last.regs.graph.Wf ∧ (∀ index id, (stretch n).last.regs.sgpr.get index = some id ∨
    (stretch n).last.regs.vgpr.get index = some id → id < (stretch n).last.regs.graph.size) ∧
    Bounded (stretch n).last.regs.graph (stretch n).events) →
  flows limit registers reach steps twin stretch next = true →
  let node (n : Fin nodes) : Node waves := (stretch n, fun wave => ((stretch n).found limit twin wave).getD [])
  Flow limit registers twin node next ∧ (∀ n, ∀ use ∈ (node n).piece.uses, use.last < (node n).piece.period + reach) ∧
    walk (fun n => (node n).piece) next reach steps = true

/-! ### Shapes -/

/-- A pass of a loop over three buffers of 8 bytes. Each of two waves fills its half of buffer `turn` and reads buffer
`turn + 1`, which was filled two passes before. The fill is waited for `late` barriers after it. -/
def turns (late : Nat) (turn : Fin 3) : Piece 2 where
  repeats := false
  period := 1
  uses := [⟨0, 0, late, true, 0x0f <<< (8 * turn.val), fun _ => 0⟩, ⟨1, 0, late, true, 0xf0 <<< (8 * turn.val), fun _ => 0⟩,
    ⟨0, 0, 0, false, 0xff <<< (8 * (turn + 1).val), fun _ => 0⟩, ⟨1, 0, 0, false, 0xff <<< (8 * (turn + 1).val), fun _ => 0⟩]

/-- The passes take the buffers in turn. -/
def rotate (turn : Fin 3) : List (Fin 3) := [turn + 1]

/-- A pass may also take the buffer of the pass before. -/
def careless (turn : Fin 3) : List (Fin 3) := [turn, turn + 1]

/-- A loop in a loop. Run 0 is the head of the outer loop and fills the first buffer. Run 1 is the inner body and reads it.
Run 2 ends the outer pass with `barriers` barriers. The inner body has `within`. -/
def nest (within barriers : Nat) (node : Fin 3) : Piece 2 :=
  [⟨false, 1, [⟨0, 0, 0, true, 0x0f, fun _ => 0⟩, ⟨1, 0, 0, true, 0xf0, fun _ => 0⟩]⟩,
    ⟨false, within, [⟨0, 0, 0, false, 0xff, fun _ => 0⟩, ⟨1, 0, 0, false, 0xff, fun _ => 0⟩]⟩,
    ⟨false, barriers, [⟨0, 0, 0, false, 0xff, fun _ => 0⟩]⟩][node]

/-- The inner loop runs any number of times, also zero. -/
def inner (node : Fin 3) : List (Fin 3) := [[1, 2], [1, 2], [0]][node]

/-- The loop over three buffers passes when each fill is outstanding across one barrier. It fails when a fill is
outstanding across two and meets the reads, when a pass may take the buffer of the pass before, and when too few steps are
allowed. The loop in a loop passes, also with an inner loop without barriers. Without a barrier between the last reads and
the next fill it fails. -/
def ShapesExpected : Prop :=
  walk (turns 1) rotate 2 2 = true ∧ walk (turns 2) rotate 3 3 = false ∧ walk (turns 1) careless 2 2 = false ∧
  walk (turns 1) rotate 2 1 = false ∧ walk (nest 1 1) inner 1 2 = true ∧ walk (nest 0 1) inner 1 2 = true ∧
  walk (nest 0 0) inner 1 4 = false

end AMDGPU.Timeline
