import AMDGPU.Reconstruct.SeparationSpec
import AMDGPU.Symbolic.SymRegs

/-!
Linear forms of the registers at the head of a loop. One atom counts the passes, so a register that a pass
advances by `64 * stride` has the term `64 * (pass * stride)`. `Heads.forms` computes the nodes of a pass from
them, and `Heads.carried` compares the registers after the pass with the forms for the next one. This gives the
addresses of every pass. `MetaTheory.Heads` proves it.
-/

namespace AMDGPU.Symbolic

/-- The forms of registers. Other registers are unknown. -/
structure Heads where
  sgprs : List (Nat × Wide)
  vgprs : List (Nat × Wide)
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

/-- The form of a node of a run that starts with these registers. -/
def node (heads : Heads) (uniform : Uniform) (id : Id) (node : Node) (args : List (Option Wide)) : Option Wide :=
  match node.op, args with
  | .sgpr index, [] => heads.sgprs.lookup index
  | .vgpr index, [] => heads.vgprs.lookup index
  | .vgpr _, _ => none
  | _, _ => Wide.node uniform id node args

def forms (heads : Heads) (uniform : Uniform) (G : Graph) : Log (Option Wide) := G.tabulate (heads.node uniform)

/-- The kernel arguments that a run reads through `s[0:1]`, as `launchUniform` names them. The registers come
from `Heads`. -/
def argumentUniform (G : Graph) : Uniform where
  item := 0
  product := Separation.launchProduct
  node id := match G.get id with
    | some ⟨.readGlobal false delta, [low, high, offset]⟩ =>
      if G.isSgpr 0 low && G.isSgpr 1 high && G.const? offset == some 0 && delta % 4 == 0 && Nat.blt delta 448
      then some ⟨0, [(128 + delta / 4, 1)]⟩ else none
    | _ => none

/-- Each register of `next` has its form at the end of a run, after `change`. -/
def reached (next : Heads) (forms : Log (Option Wide)) (regs : SymRegs) (before : Heads)
    (change : Wide → Option Wide) : Bool :=
  (next.sgprs.all fun entry => entry.2.packed && (change entry.2).any fun form =>
    (match regs.sgpr.get entry.1 with
      | some id => (forms.get id).join
      | none => before.sgprs.lookup entry.1) == some form && form.broadcast 0 == form) &&
  next.vgprs.all fun entry => entry.2.packed && (change entry.2).any fun form =>
    (match regs.vgpr.get entry.1 with
      | some id => (forms.get id).join
      | none => before.vgprs.lookup entry.1) == some form

end Heads

end AMDGPU.Symbolic
