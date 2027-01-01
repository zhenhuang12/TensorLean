import AMDGPU.Reconstruct.Numerics.ExponentialSpec
import AMDGPU.Symbolic.Meaning.HalfWords
import AMDGPU.Symbolic.Meaning.Products

/-!
The nodes that calculate `exp(s * dot - M)` and its product with `dot' - Delta`, where `dot` and `dot'` are
accumulated matrix products. The compiler puts selections by masks around each step, and `Graph.settled` removes those
whose condition is known. `MetaTheory.GradientNodes` proves what the checks say.
-/

namespace AMDGPU.Symbolic

/-- What decides the selections of a run: the numbers of its nodes, and a pair of registers whose mask is empty. -/
structure Choices where
  table : NodeTable
  never : Option (SReg × SReg) := none

/-- Whether a condition holds in all lanes or in none. A sum of the tensor `sums` is not `-∞`. -/
def Graph.chosen (G : Graph) (choices : Choices) (sums condition : Nat) : Option Bool :=
  bif choices.table.holds condition then some true
  else match G.get condition with
    | some ⟨.lanes .nonzero, [compared]⟩ => match G.get compared with
      | some ⟨.lanes (.vcmp .neqF32), [infinity, sum]⟩ =>
        bif (choices.table.number infinity).any (·.beq (0xff800000 * Lanes.ones)) &&
          (entryOf choices.table.loads sum).any (·.tensor.beq sums) then some true else none
      | _ => none
    | some ⟨.laneBit, [low, high]⟩ => choices.never.bind fun never =>
      bif G.isSgpr never.1 low && G.isSgpr never.2 high then some false else none
    | _ => none

/-- The node without selections that are decided. -/
def Graph.settled (G : Graph) (choices : Choices) (sums : Nat) : Nat → Id → Id
  | 0, id => id
  | fuel + 1, id => match G.get id with
    | some ⟨.lanes .select, [condition, a, b]⟩ => match G.chosen choices sums condition with
      | some true => G.settled choices sums fuel a
      | some false => G.settled choices sums fuel b
      | none => id
    | _ => id

/-- The nodes of `dot` and `M`, if the node is `exp(s * dot - M)` with `s` in register `scale`. -/
def Graph.scoreOf (G : Graph) (choices : Choices) (sums scale : Nat) (id : Id) : Option (Id × Id) :=
  let get (id : Id) : Option Node := G.get (G.settled choices sums 6 id)
  match get id with
  | some ⟨.lanes (.approx .gfx950 .exp), [power]⟩ => match get power with
    | some ⟨.lanes (.fmul .gfx950), [natural, base]⟩ =>
      bif (choices.table.number base).any (·.beq (0x3fb8aa3b * Lanes.ones)) then match get natural with
        | some ⟨.lanes (.ffma .gfx950), [factor, dot, minus]⟩ => bif G.isSgpr scale factor then match get minus with
            | some ⟨.lanes (.neg .gfx950), [sum]⟩ => some (G.settled choices sums 6 dot, G.settled choices sums 6 sum)
            | _ => none
          else none
        | _ => none
      else none
    | _ => none
  | _ => none

/-- The nodes of `p`, `dot` and `Delta`, if the node is `p * (dot - Delta)`. -/
def Graph.gradientOf (G : Graph) (choices : Choices) (sums : Nat) (id : Id) : Option (Id × Id × Id) :=
  let get (id : Id) : Option Node := G.get (G.settled choices sums 6 id)
  match get id with
  | some ⟨.lanes (.fmul .gfx950), [weight, factor]⟩ => match get factor with
    | some ⟨.lanes (.fadd .gfx950), [dot, minus]⟩ => match get minus with
      | some ⟨.lanes (.neg .gfx950), [delta]⟩ =>
        some (G.settled choices sums 6 weight, G.settled choices sums 6 dot, G.settled choices sums 6 delta)
      | _ => none
    | _ => none
  | _ => none

/-- A node has the number of a query of `tensor` in each lane. It is loaded with these rows, or it is a register that
holds the rows `rightRow`. -/
def Graph.seriesFits (G : Graph) (table : NodeTable) (held : List (VReg × Nat)) (wave tensor : Nat) (id : Id)
    (row : Nat → Nat) : Bool :=
  match entryOf table.loads id with
  | some load => load.tensor.beq tensor && (List.range 64).all fun lane =>
      ((Lanes.lane load.column lane + load.delta) / 4).beq (row lane)
  | none => match G.get id with
    | some ⟨.vgpr register, []⟩ => (entryOf held register).any (·.beq tensor) &&
        (List.range 64).all fun lane => (rightRow wave lane).beq (row lane)
    | _ => false

/-- A comparison of rows with the number of rows. Lane by lane the row is `64 * block + digit`. -/
structure RowTest where
  digit : Nat
  block : Nat
  rows : Nat

def RowTest.shown (test : RowTest) (G : Graph) (forms : Log (Option Wide)) (id : Id) : Bool :=
  match G.get id with
  | some ⟨.lanes .slt, [row, limit]⟩ =>
    (forms.get row).join == some ⟨test.digit, [(test.block, 64 * Lanes.ones)]⟩ &&
      (forms.get limit).join == some (Wide.same ⟨0, [(test.rows, 1)]⟩) && (⟨test.digit, []⟩ : Wide).packed
  | _ => false

/-- The node of `p`, if the node is `p` where a mask in two registers and a comparison hold, and 0 elsewhere. The
second part is the node of the comparison. -/
def Graph.maskedOf (G : Graph) (mask : SReg × SReg) (id : Id) : Option (Id × Id) :=
  match G.get id with
  | some ⟨.lanes .select, [condition, weight, zero]⟩ => match G.get condition with
    | some ⟨.lanes (.bin .and), [first, second]⟩ => match G.get first, G.get second with
      | some ⟨.laneBit, [low, high]⟩, some ⟨.lanes .nonzero, [compared]⟩ =>
        bif G.isSgpr mask.1 low && (G.isSgpr mask.2 high && (G.const? zero).any (·.beq 0)) then some (weight, compared)
        else none
      | _, _ => none
    | _ => none
  | _ => none

end AMDGPU.Symbolic
