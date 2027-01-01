import AMDGPU.Symbolic.Meaning.GradientLoops

/-!
Registers between the runs, and the gradients that the kernel stores at the end. Register `position` of 32 registers
has a sum for one row of the workgroup and one column in each lane.
-/

namespace AMDGPU.Symbolic

/-- The row and the column of a sum. -/
def sumRow (wave lane : Nat) : Nat := 32 * (wave / 2) + lane % 32
def sumColumn (wave position lane : Nat) : Nat := 64 * (position / 16) + 32 * (wave % 2) + leftRow (position % 16) lane

/-! ### Registers at the end of a run -/

def SymRegs.keeps (regs : SymRegs) (registers : List VReg) : Bool := registers.all fun register =>
  match regs.vgpr.get register with
  | some id => decide (regs.graph.get id = some ⟨.vgpr register, []⟩)
  | none => true

def SymRegs.keepsScalar (regs : SymRegs) (register : SReg) : Bool := match regs.sgpr.get register with
  | some id => regs.graph.isSgpr register id
  | none => true

/-- The registers hold rows of the tensors in `held`. -/
def SymRegs.gives (regs : SymRegs) (table : NodeTable) (supply : Supply) (wave : Nat) (held : List (VReg × Nat × Nat)) :
    Bool :=
  held.all fun entry => match regs.vgpr.get entry.1 with
    | some id => (List.range 2).all fun half =>
      let leaf := regs.graph.leaf table supply id half
      (List.range 64).all fun lane => force (leaf.place wave lane) fun place => place.blt noPlace &&
        place.beq ((Leaf.register entry.2.1 entry.2.2 half).place wave lane)
    | none => false

/-- The registers hold 0. -/
def SymRegs.clears (regs : SymRegs) (table : NodeTable) (registers : List VReg) : Bool := registers.all fun register =>
  match regs.vgpr.get register with
  | some id => (regs.graph.const? (regs.graph.enabled table 2 id)).any (·.beq 0)
  | none => false

/-- The product starts from 0. -/
def Product.cleared (product : Product) (G : Graph) : Bool := (List.range 16).all fun r =>
  (G.const? (product.bases.getD r 0)).any (·.beq 0)

/-- The registers from `first` on are bases of a product, which the run replaces by the product. -/
def SymRegs.adds (regs : SymRegs) (product : Product) (first : VReg) : Bool := (List.range 16).all fun r =>
  decide (regs.graph.get (product.bases.getD r 0) = some ⟨.vgpr (first + r), []⟩) &&
    decide (regs.vgpr.get (first + r) = some (product.first + r))

/-- The registers hold the numbers of the queries `rightRow`. -/
def SymRegs.givesQueries (regs : SymRegs) (table : NodeTable) (held : List (VReg × Nat × Nat)) : Bool :=
  held.all fun entry => match regs.vgpr.get entry.1 with
    | some id => match entryOf table.loads (regs.graph.enabled table 2 id) with
      | some load => load.tensor.beq entry.2.1 && (List.range 64).all fun lane =>
          ((Lanes.lane load.column lane + load.delta) / 4).beq (rightRow entry.2.2 lane)
      | none => false
    | none => false

/-- The pair of registers holds the mask of a condition. -/
def SymRegs.maskIn (regs : SymRegs) (table : NodeTable) (pair : SReg × SReg) : Option Node :=
  match regs.sgpr.get pair.1, regs.sgpr.get pair.2 with
  | some low, some high => match regs.graph.get low, regs.graph.get high with
    | some ⟨.mask false, [condition]⟩, some ⟨.mask true, [condition']⟩ =>
      bif condition.beq condition' then regs.graph.get (regs.graph.enabled table 2 condition) else none
    | _, _ => none
  | _, _ => none

/-- The mask has the lanes whose sum is `-∞`. -/
def SymRegs.masksInfinite (regs : SymRegs) (table : NodeTable) (sums : Nat) (pair : SReg × SReg) : Bool :=
  match regs.maskIn table pair with
  | some ⟨.lanes (.vcmp .eqF32), [infinity, sum]⟩ =>
    (regs.graph.const? infinity).any (·.beq 0xff800000) &&
      (entryOf table.loads (regs.graph.enabled table 2 sum)).any (·.tensor.beq sums)
  | _ => false

/-- The mask has the lanes whose query `rightRow` of the block is below the number of rows. -/
def SymRegs.masksQueries (regs : SymRegs) (table : NodeTable) (forms : Log (Option Wide)) (block rows wave : Nat)
    (pair : SReg × SReg) : Bool :=
  match regs.maskIn table pair with
  | some ⟨.lanes .slt, [row, limit]⟩ => (forms.get limit).join == some (Wide.same ⟨0, [(rows, 1)]⟩) &&
      match (forms.get row).join with
      | some ⟨digit, [(atom, factor)]⟩ => atom.beq block && (factor.beq (64 * Lanes.ones) &&
          ((⟨digit, []⟩ : Wide).packed && (List.range 64).all fun lane => (Lanes.lane digit lane).beq (rightRow wave lane)))
      | _ => false
  | _ => false

/-! ### Stores -/

/-- The lane and the node of the number that `lane` has as bf16 in half `half` of node `id`. -/
def Graph.converted (G : Graph) (table : NodeTable) : Nat → Nat → Id → Nat → Option (Nat × Id)
  | 0, _, _, _ => none
  | fuel + 1, lane, id, half => match G.get id with
    | some ⟨.lanes .select, [condition, a, b]⟩ => match table.number condition with
      | some number => bif (Lanes.lane number lane).beq 0 then G.converted table fuel lane b half
        else G.converted table fuel lane a half
      | none => none
    | some ⟨.swapHalves, [a]⟩ => G.converted table fuel ((lane + 32) % 64) a half
    | some ⟨.lanes (.vop2 (.cvtPkBf16 .gfx950)), [a, b]⟩ => some (lane, G.enabled table 2 (bif half.beq 0 then a else b))
    | _ => none

/-- The node is what `source` accepts, or its product with the scale in scalar register `scale`. -/
def Graph.scaledBy (G : Graph) (table : NodeTable) (scale : Option SReg) (source : Id → Bool) (id : Id) : Bool :=
  match scale with
  | none => source id
  | some register => match G.get id with
    | some ⟨.lanes (.fmul .gfx950), [factor, value]⟩ => G.isSgpr register factor && source (G.enabled table 2 value)
    | _ => false

/-- A lane stores the sum of register `position` and lane `lane` in the row and column of the sum. -/
def Graph.storesSum (G : Graph) (table : NodeTable) (sites : List ElementSite) (wave : Nat) (scale : Option SReg)
    (source : Nat → Id → Bool) (position lane : Nat) : Bool :=
  force (sumRow wave lane) fun row => force (sumColumn wave position lane) fun column =>
    sites.any fun site => [lane, (lane + 32) % 64].any fun storing => (Lanes.lane site.place.digit storing).beq row &&
      site.words.any fun word => ((Lanes.lane site.place.column storing + word.1) / 2 + column % 2).beq column &&
        (G.converted table 6 storing word.2 (column % 2)).any fun found => found.1.beq lane &&
          G.scaledBy table scale (source position) found.2

/-- The stores of a tensor. -/
def storesOf (tensor : RowTensor) (sites : List ElementSite) : List ElementSite :=
  sites.filter fun site => site.stores && decide (site.place.buffer = tensor)

/-- Every sum of a wave is stored where its row and its column say. `source` checks the node of a register. -/
def Graph.stores (G : Graph) (table : NodeTable) (sites : List ElementSite) (tensor : RowTensor) (wave : Nat)
    (scale : Option SReg) (source : Nat → Id → Bool) : Bool :=
  (List.range 32).all fun position => (List.range 64).all fun lane =>
    G.storesSum table (storesOf tensor sites) wave scale source position lane

/-- The node is register `first + position % 16`, where `first` belongs to the lower or upper half of the columns. -/
def Graph.isSum (G : Graph) (first : List VReg) (position : Nat) (id : Id) : Bool :=
  decide (G.get id = some ⟨.vgpr (first.getD (position / 16) 0 + position % 16), []⟩)

def Graph.isZero (G : Graph) (_ : Nat) (id : Id) : Bool := (G.const? id).any (·.beq 0)

end AMDGPU.Symbolic
