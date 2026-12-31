import AMDGPU.Reconstruct.SeparationSpec
import AMDGPU.Symbolic.Simplify.Lanes
import AMDGPU.Symbolic.SymRegs

/-!
Linear forms of the registers at the head of a loop. One atom counts the passes, so a register that a pass
advances by `64 * stride` has the term `64 * (pass * stride)`. `Heads.forms` computes the nodes of a pass from
them, and `Heads.carried` compares the registers after the pass with the forms for the next one. This gives the
addresses of every pass. `MetaTheory.Heads` proves it.
-/

namespace AMDGPU.Symbolic

/-- The forms of registers. Other registers are unknown. `lanes` has forms of single lanes of vector registers,
where the compiler keeps scalars. -/
structure Heads where
  sgprs : List (Nat × Wide)
  vgprs : List (Nat × Wide)
  lanes : List ((Nat × Fin 64) × Wide) := []
  deriving DecidableEq, Repr

namespace Wide

/-- What a term with the atom `pass` counts in one more pass. An atom from `2 ^ 16` on is the product of two
atoms below 256, as `launchProduct` numbers them. -/
def gain (pass : Nat) (term : Nat × Nat) : Option Wide :=
  bif term.1.blt (2 ^ 16) then
    bif term.1.beq pass then some ⟨term.2, []⟩ else some ⟨0, []⟩
  else
    let first := term.1 / 256 % 256
    let second := term.1 % 256
    bif first.beq pass then bif second.beq pass then none else some ⟨0, [(second, term.2)]⟩
    else bif second.beq pass then some ⟨0, [(first, term.2)]⟩ else some ⟨0, []⟩

/-- The form in terms of the pass before. -/
def advance (pass : Nat) (x : Wide) : Option Wide :=
  x.terms.foldr (fun term rest => rest.bind fun rest => (gain pass term).map fun part => part.add rest) (some x)

/-- Whether a term counts passes. -/
def counts (pass : Nat) (term : Nat × Nat) : Bool :=
  bif term.1.blt (2 ^ 16) then term.1.beq pass
  else (term.1 / 256 % 256).beq pass || (term.1 % 256).beq pass

/-- The form before the first pass. -/
def initial (pass : Nat) (x : Wide) : Wide := ⟨x.constant, x.terms.filter fun term => !counts pass term⟩

/-- Whether the numbers of a form are words of the 64 lanes. -/
def packed (x : Wide) : Bool :=
  let whole (number : Nat) : Bool := (Lanes.ofWords (Footprint.words number)).beq number
  whole x.constant && x.terms.all fun term => whole term.2

end Wide

namespace Heads

/-- What is known of the nodes of a run besides its registers. -/
structure Names where
  /-- Nodes with a value that is an atom, such as a row count that the program calculates by more than a linear
  form. -/
  nodes : List (Id × Nat) := []
  /-- Atoms below `2 ^ 16`, such as the high words of pointers. The program masks these with `0xffff`. -/
  short : List Nat := []

/-- The kernel arguments that a run reads through `s[0:1]`, as `launchUniform` names them, and the named nodes. -/
def uniform (names : Names) (G : Graph) : Uniform where
  item := 0
  product := Separation.launchProduct
  node id := match names.nodes.lookup id with
    | some atom => some ⟨0, [(atom, 1)]⟩
    | none => match G.get id with
      | some ⟨.readGlobal false delta, [low, high, offset]⟩ =>
        if G.isSgpr 0 low && G.isSgpr 1 high && G.const? offset == some 0 && delta % 4 == 0 && Nat.blt delta 448
        then some ⟨0, [(128 + delta / 4, 1)]⟩ else none
      | _ => none

/-- `x &&& 0xffff`, if `x` is a short atom. -/
def lowHalf (names : Names) (x : Wide) : Option Wide :=
  bif names.short.any fun atom => x == Wide.same ⟨0, [(atom, 1)]⟩ then some x else none

/-- The form of a node of a run that starts with these registers. -/
def node (heads : Heads) (names : Names) (G : Graph) (id : Id) (node : Node) (args : List (Option Wide)) :
    Option Wide :=
  match node.op, args with
  | .sgpr index, [] => heads.sgprs.lookup index
  | .vgpr index, [] => heads.vgprs.lookup index
  | .vgpr _, _ => none
  | .atLane lane, _ => match node.args with
    | [source] => match G.get source with
      | some ⟨.vgpr index, []⟩ => heads.lanes.lookup (index, lane)
      | _ => Wide.node (uniform names G) id node args
    | _ => none
  | .lanes (.bin .and), [some x, some y] => match y == Wide.same ⟨0xffff, []⟩, lowHalf names x with
    | true, some x => some x
    | _, _ => Wide.node (uniform names G) id node args
  | _, _ => Wide.node (uniform names G) id node args

def forms (heads : Heads) (names : Names) (G : Graph) : Log (Option Wide) := G.tabulate (heads.node names G)

/-- The form of one lane of a node, for all lanes. -/
def laneForm (heads : Heads) (G : Graph) (forms : Log (Option Wide)) (lane : Fin 64) (id : Id) : Option Wide :=
  let source := Simplify.laneSource G lane Simplify.laneWrites id
  match (forms.get source).join with
  | some form => some (form.broadcast lane)
  | none => match G.get source with
    | some ⟨.vgpr index, []⟩ => heads.lanes.lookup (index, lane)
    | _ => none

/-- Each register of `next` has its form at the end of a run, after `change`. -/
def reached (next : Heads) (forms : Log (Option Wide)) (regs : SymRegs) (before : Heads)
    (change : Wide → Option Wide) : Bool :=
  (next.sgprs.all fun entry => entry.2.packed && (change entry.2).any fun form =>
    (match regs.sgpr.get entry.1 with
      | some id => (forms.get id).join
      | none => before.sgprs.lookup entry.1) == some form && form.broadcast 0 == form) &&
  ((next.vgprs.all fun entry => entry.2.packed && (change entry.2).any fun form =>
    (match regs.vgpr.get entry.1 with
      | some id => (forms.get id).join
      | none => before.vgprs.lookup entry.1) == some form) &&
  next.lanes.all fun entry => entry.2.packed && (change entry.2).any fun form =>
    (match regs.vgpr.get entry.1.1 with
      | some id => before.laneForm regs.graph forms entry.1.2 id
      | none => before.lanes.lookup entry.1) == some form)

/-- The registers of a wave at the entry point. `EXEC` is full and the work-item ids start with `item`. -/
def launch (item : Nat) : Heads where
  sgprs := (List.range 128).map fun index =>
    (index, if 126 ≤ index then Wide.same ⟨0xffffffff, []⟩ else Wide.same ⟨0, [(index, 1)]⟩)
  vgprs := [(0, Wide.items item)]

/-! ### Search

These functions find the forms that `reached` checks. Nothing depends on them being right. -/

/-- The forms at the end of a run, of the registers and lanes that `kept` lists. -/
def ends (heads : Heads) (names : Names) (regs : SymRegs) (kept : List Nat × List Nat × List (Nat × Fin 64)) : Heads :=
  let forms := heads.forms names regs.graph
  { sgprs := kept.1.filterMap fun index => (match regs.sgpr.get index with
      | some id => (forms.get id).join
      | none => heads.sgprs.lookup index).map (index, ·)
    vgprs := kept.2.1.filterMap fun index => (match regs.vgpr.get index with
      | some id => (forms.get id).join
      | none => heads.vgprs.lookup index).map (index, ·)
    lanes := kept.2.2.filterMap fun entry => (match regs.vgpr.get entry.1 with
      | some id => heads.laneForm regs.graph forms entry.2 id
      | none => heads.lanes.lookup entry).map (entry, ·) }

/-- The forms in every pass, from the ones before the first pass and what one pass adds. -/
def along (pass : Nat) (first second : Heads) : Heads :=
  let extend {Key : Type} [BEq Key] (first second : List (Key × Wide)) : List (Key × Wide) :=
    first.filterMap fun entry => (second.lookup entry.1).bind fun later =>
      ((later.sub entry.2).timesAtom Separation.launchProduct pass).map fun gain => (entry.1, entry.2.add gain)
  ⟨extend first.sgprs second.sgprs, extend first.vgprs second.vgprs, extend first.lanes second.lanes⟩

/-- The forms that a pass reproduces. -/
def stable (names : Names) (pass : Nat) (last : SymRegs) : (fuel : Nat) → Heads → Heads
  | 0, heads => heads
  | fuel + 1, heads =>
    let kept := (heads.sgprs.map (·.1), heads.vgprs.map (·.1), heads.lanes.map (·.1))
    let later := heads.ends names last kept
    let same {Key : Type} [BEq Key] (entry : Key × Wide) (list : List (Key × Wide)) : Bool :=
      (entry.2.advance pass).any fun form => list.lookup entry.1 == some form
    stable names pass last fuel
      { sgprs := heads.sgprs.filter fun entry => same entry later.sgprs && entry.2.broadcast 0 == entry.2
        vgprs := heads.vgprs.filter fun entry => same entry later.vgprs
        lanes := heads.lanes.filter fun entry => same entry later.lanes }

/-- The forms that both have. -/
def common (first second : Heads) : Heads where
  sgprs := first.sgprs.filter fun entry => second.sgprs.lookup entry.1 == some entry.2
  vgprs := first.vgprs.filter fun entry => second.vgprs.lookup entry.1 == some entry.2
  lanes := first.lanes.filter fun entry => second.lanes.lookup entry.1 == some entry.2

end Heads

end AMDGPU.Symbolic
