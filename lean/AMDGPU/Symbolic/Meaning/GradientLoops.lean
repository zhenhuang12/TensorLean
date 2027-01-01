import AMDGPU.Symbolic.Meaning.GradientNodes

/-!
One pass through a loop that adds gradients. The pass multiplies 64 rows of one tensor with 64 rows of another one,
calculates the weights and the gradients of the scores, and adds their products with the rows of the pass to 64
registers. The checks tie every factor to an element, a weight or a gradient.
-/

namespace AMDGPU.Symbolic

/-- Sixteen registers that hold a product of 32 x 32 x 16 matrices each. Node `first + r` is register `r`, which is added
to node `r` of `bases`. -/
structure Product where
  first : Id
  steps : List FactorIds
  bases : List Id
  deriving DecidableEq, Repr

def Product.step (product : Product) (s : Nat) : FactorIds := product.steps.getD s ([], [])

def Product.chained (product : Product) (G : Graph) (count : Nat) : Bool :=
  (List.range 16).all fun r => G.chainOk .gfx950 r product.step (product.bases.getD r 0) count (product.first + r)

/-- Every factor has its place, by the step, the row or column and the number of the product. -/
def Product.fits (product : Product) (G : Graph) (table : NodeTable) (supply : Supply) (wave count : Nat)
    (left right : Nat → Nat → Nat → Nat) : Bool :=
  (List.range count).all fun s => factorFits G table supply wave (product.step s).1 (left s) &&
    factorFits G table supply wave (product.step s).2 (right s)

/-! ### Places of the factors -/

/-- Rows `32 * group + line` of the pass times the rows of the workgroup that the wave works on. -/
def dotLeft (tag group s line k : Nat) : Nat := placeOf tag (128 * (32 * group + line) + (16 * s + k))
def dotRight (tag wave s line k : Nat) : Nat := placeOf tag (128 * rightRow wave line + (16 * s + k))

/-- The row of product `k` of step `s` of a sum over the 64 rows of a pass. -/
def passRow (s k : Nat) : Nat := 16 * s + 8 * (k % 8 / 4) + 4 * (k / 8) + k % 4

/-- Columns of the rows of the pass times columns of weights. -/
def sumLeft (tag wave upper s line k : Nat) : Nat := placeOf tag (128 * passRow s k + (64 * upper + 32 * (wave % 2) + line))
def sumRight (tag wave s line k : Nat) : Nat := placeOf tag (128 * passRow s k + (32 * (wave / 2) + line))

/-! ### Weights -/

/-- How a loop finds the numbers of a query, and where it hides keys behind the end of the sequence. -/
structure Scores where
  choices : Choices
  sums : Nat
  deltas : Nat
  scale : Nat
  /-- Registers that hold the numbers of the queries `rightRow`, by parity of the position. -/
  held : List (VReg × Nat × Nat)

/-- The node has the number of `tensor` for the query `row`. -/
def Graph.queryFits (G : Graph) (scores : Scores) (tensor : Nat) (id : Id) (row : Nat → Nat) : Bool :=
  match entryOf scores.choices.table.loads id with
  | some load => load.tensor.beq tensor && (List.range 64).all fun lane =>
      ((Lanes.lane load.column lane + load.delta) / 4).beq (row lane)
  | none => match G.get id with
    | some ⟨.vgpr register, []⟩ => match entryOf scores.held register with
      | some (held, wave) => held.beq tensor && (List.range 64).all fun lane => (rightRow wave lane).beq (row lane)
      | none => false
    | _ => false

/-- The node is the weight of the score in node `dot`. -/
def Graph.weightFits (G : Graph) (scores : Scores) (row : Nat → Nat) (dot id : Id) : Bool :=
  match G.scoreOf scores.choices scores.sums scores.scale id with
  | some (dot', sum) => dot'.beq dot && G.queryFits scores scores.sums sum row
  | none => false

/-- The node is the gradient of a score, whose weight satisfies `weight`. -/
def Graph.gradientFits (G : Graph) (scores : Scores) (row : Nat → Nat) (dot : Id) (weight : Id → Bool) (id : Id) : Bool :=
  match G.gradientOf scores.choices scores.sums id with
  | some (w, dot', delta) => weight w && (dot'.beq dot && G.queryFits scores scores.deltas delta row)
  | none => false

/-- The node is a weight that is 0 for the keys behind the end. The comparison finds the group of 16 rows of a key, as the
number of keys is a multiple of 16. -/
def Graph.hiddenFits (G : Graph) (scores : Scores) (mask : SReg × SReg) (forms : Log (Option Wide)) (block rows : Nat)
    (key query : Nat → Nat) (dot id : Id) : Bool :=
  match G.maskedOf mask id with
  | some (weight, compared) => G.weightFits scores query dot weight &&
    match G.get (G.enabled scores.choices.table 2 compared) with
    | some ⟨.lanes .slt, [row, limit]⟩ => (forms.get limit).join == some (Wide.same ⟨0, [(rows, 1)]⟩) &&
      match (forms.get row).join with
      | some ⟨digit, [(atom, factor)]⟩ => atom.beq block && (factor.beq (64 * Lanes.ones) &&
          ((⟨digit, []⟩ : Wide).packed && (List.range 64).all fun lane => (Lanes.lane digit lane / 16).beq (key lane / 16)))
      | _ => false
    | _ => false
  | none => false

/-! ### A pass -/

/-- The waves store `tile` in `interval`, and `writers` names a stored half for each half word. -/
structure LdsTile where
  interval : Nat
  tile : Tile
  writers : Nat
  deriving DecidableEq, Repr

def LdsTile.ok (stored : LdsTile) (G : Graph) (events : List Event) (table : NodeTable) (supply : Supply) (wave : Nat) :
    Bool :=
  let halves := storedHalves stored.interval events
  stored.tile.fits G table supply wave stored.interval events halves && stored.tile.covered table stored.writers wave halves

/-- The numbers of a table are in range. -/
def NodeTable.tidy (table : NodeTable) : Bool :=
  table.loads.all fun entry => (List.range 64).all fun lane =>
    (Lanes.lane entry.2.digit lane).blt 64 && force (Lanes.lane entry.2.column lane + entry.2.delta) fun column =>
      (column % 4).beq 0 && (column + 4).ble 256

/-- What a run keeps in LDS and in the registers that it starts with, and the weights that it calculates. -/
structure RunPlan where
  tiles : List LdsTile
  held : List (VReg × Nat × Nat)
  weights : List (Id × Nat × Nat)
  deriving DecidableEq, Repr

/-- What the stored halves come from. -/
def RunPlan.sources (plan : RunPlan) : Supply := ⟨[], plan.held, plan.weights⟩

/-- What the factors come from. The run reads a tile in the interval after the one that stores it. -/
def RunPlan.factors (plan : RunPlan) : Supply :=
  ⟨plan.tiles.map fun stored => (stored.interval + 1, stored.tile), plan.held, []⟩

def RunPlan.ok (plan : RunPlan) (G : Graph) (events : List Event) (table : NodeTable) (wave : Nat) : Bool :=
  plan.tiles.all fun stored => stored.ok G events table plan.sources wave

def RunPlan.tidy (plan : RunPlan) : Bool :=
  (plan.held.all fun entry => entry.2.2.blt 32) && plan.weights.all fun entry => entry.2.2.blt 32

end AMDGPU.Symbolic
