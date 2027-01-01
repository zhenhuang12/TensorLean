import AMDGPU.Symbolic.Softmax.Levels
import AMDGPU.Symbolic.TileTables

/-!
What one block of 64 or 128 keys of a block-wise softmax looks like in the graph of a run. Generated files name
the nodes, and `Block.ok` compares them with the graph. A block may hide keys, as the last block of a sequence
whose length is not a multiple of 64 does. Then it computes the score and gives it to `select`, or it has the
constant `-∞` for keys that no lane sees. A full block hides nothing.

Lane `l` works on row `l % 32` of its wave. Its 32 score registers belong to the keys `keyOf a (l / 32)`.
-/

namespace AMDGPU.Symbolic.Softmax

open Tiles

/-! ### Terms -/

/-- The operand of the lower half of the lanes, in every lane, and that of the upper half. -/
def lowerTerm (value : Id) : Term := .app3 (.lanes .select) (.app2 (.lanes .slt) (.app0 .lane) (.app0 (.const 32)))
  (.ref value) (.app1 .swapHalves (.ref value))
def upperTerm (value : Id) : Term := .app3 (.lanes .select) (.app2 (.lanes .slt) (.app0 .lane) (.app0 (.const 32)))
  (.app1 .swapHalves (.ref value)) (.ref value)

def negInfTerm : Term := .app0 (.const 0xff800000)

/-- `1 / √128`. -/
def scaleTerm : Term := .app0 (.const 0x3db504f3)

/-- The score that a register holds after the matrix products. -/
inductive Score where
  | seen (raw : Id)
  /-- Some lanes or rows do not see the key. `condition` is 0 there. -/
  | gated (raw condition : Id)
  /-- The matrix products start at `-∞` in the lanes that do not see the key. -/
  | started (raw : Id)
  | hidden

/-- The matrix product that the score comes from. -/
def Score.raw? : Score → Option Id
  | .seen raw | .gated raw _ | .started raw => some raw
  | .hidden => none

def scaledTerms (target : AMDGPU.Target) (raw : Id) : List Term :=
  [.app2 (.lanes (.fmul target)) (.ref raw) scaleTerm, .app2 (.lanes (.fmul target)) scaleTerm (.ref raw)]

def Score.terms (target : AMDGPU.Target) : Score → List Term
  | .seen raw | .started raw => scaledTerms target raw
  | .gated raw condition => (scaledTerms target raw).map fun scaled =>
      .app3 (.lanes .select) (.ref condition) scaled negInfTerm
  | .hidden => [negInfTerm]

/-- The node is one of the terms. -/
def isOne (G : Graph) (terms : List Term) (id : Id) : Bool := terms.any fun term => G.matches term id

/-- A score minus the largest one, with two roundings or, if no lane hides the key, with one. -/
def differenceTerms (target : AMDGPU.Target) (score : Score) (entry top : Id) : List Term :=
  let less : Term := .app1 (.lanes (.neg target)) (.ref top)
  .app2 (.lanes (.fadd target)) (.ref entry) less :: match score with
    | .seen raw | .started raw => [.app3 (.lanes (.ffma target)) (.ref raw) scaleTerm less,
        .app3 (.lanes (.ffma target)) scaleTerm (.ref raw) less]
    | _ => []

/-- `e ^ difference`, or 0 for a row whose largest score is `-∞`. -/
def powerTerm (target : AMDGPU.Target) (mask : Id) (difference : Term) : Term :=
  .app1 (.lanes (.approx target .exp)) (.app3 (.lanes .select) (.ref mask) negInfTerm
    (.app2 (.lanes (.fmul target)) (.app0 (.const 0x3fb8aa3b)) difference))

def maskTerms (top : Id) : List Term :=
  [.app2 (.lanes (.vcmp .eqF32)) negInfTerm (.ref top), .app2 (.lanes (.vcmp .eqF32)) (.ref top) negInfTerm]

/-! ### Nodes -/

/-- The nodes that all blocks share. -/
structure Shared where
  /-- The interval in which the queries are stored, and the first register of each step's queries. -/
  qInterval : ℕ
  qRegs : List Id
  lds : Tiles.Nodes

structure Block where
  /-- The number of groups of 32 keys: 2, or 4 for a block of 128 keys. -/
  groups : ℕ := 2
  /-- Which of the address nodes of `Tiles.Nodes.groups` the block uses. -/
  addresses : ℕ := 0
  /-- No row sees a key of the block from this one on. -/
  keys : ℕ
  kInterval : ℕ
  /-- The first register of the keys of step `s` for the 32 keys of group `n`, at `8 * n + s`. -/
  kRegs : List Id
  vInterval : ℕ
  /-- The registers of the transposed values of step `s` for the 32 columns of group `n`, at `2 * groups * n + s`. -/
  vRegs : List (List Id)
  /-- What the matrix products of each score are added to, 0 in every lane that sees the key. -/
  zeros : List Id
  scores : List Score
  entries : List Id
  /-- The largest score of a lane, of both lanes of a row and of the blocks before. -/
  own : Id
  top : Id
  before : Id
  mask : Id
  weights : List Id
  /-- The factor of the accumulators. -/
  decay : Id
  /-- The sum of a lane's weights, and the sum of all weights before and after the block. -/
  ownMass : Id
  massBefore : Id
  mass : Id
  /-- The packed weights of each step. -/
  packed : List (List Id)
  /-- The weighted sums of the values: before the block, scaled and after the block. -/
  sumsBefore : List Id
  decayed : List Id
  sums : List Id

def four (first : Id) : List Id := [first, first + 1, first + 2, first + 3]

/-- The number of keys of a block, seen or not. -/
def Block.size (block : Block) : ℕ := 32 * block.groups

def Block.score (block : Block) (a : ℕ) : Score := block.scores.getD a .hidden

/-- The key of score register `a` in the lower or the upper half of the lanes. -/
def keyOf (a upper : ℕ) : ℕ := 32 * (a / 16) + 8 * (a % 16 / 4) + 4 * upper + a % 4

def readsLds (G : Graph) (interval delta : ℕ) (place id : Id) : Bool :=
  match G.get id with
  | some ⟨.readLds interval' delta', [offset]⟩ => interval'.beq interval && (delta'.beq delta && offset.beq place)
  | _ => false

/-- The displacement of the transposed load of 4 of the 16 keys of a step. -/
def valueDelta (n s p : ℕ) : ℕ := 4096 * s + 2048 * p + 128 * (n / 2) + 64 * ((n + p) % 2)

/-! ### Checks -/

def Shared.ok (shared : Shared) (G : Graph) : Bool :=
  (List.range 8).all fun s => (List.range 4).all fun r =>
    readsLds G shared.qInterval (4 * r) (nth shared.lds.own s) (nth shared.qRegs s + r)

namespace Block

def readsOk (block : Block) (target : AMDGPU.Target) (G : Graph) (shared : Shared) : Bool :=
  ((List.range block.groups).all fun n => block.keys.ble (32 * n) || (List.range 8).all fun s => (List.range 4).all fun r =>
    readsLds G block.kInterval (8192 * n + 4 * r) (nth (shared.lds.group block.addresses).common s) (nth block.kRegs (8 * n + s) + r)) &&
  (List.range 4).all fun n => (List.range (2 * block.groups)).all fun s => (List.range 4).all fun r =>
    decide (G.get ((block.vRegs.getD (2 * block.groups * n + s) []).getD r 0) =
      some ⟨.readTransposed target block.vInterval (valueDelta n s (r / 2)) (decide (r % 2 = 1)),
        [(shared.lds.group block.addresses).transposed]⟩)

def rawOk (block : Block) (target : AMDGPU.Target) (G : Graph) (shared : Shared) (a : ℕ) (raw : Id) : Bool :=
  G.chainOk target (a % 16)
    (fun s => (four (nth block.kRegs (8 * (a / 16) + s)), four (nth shared.qRegs s))) (nth block.zeros a) 8 raw

/-- The matrix product of every score that is not hidden passes `check`. -/
def rawsOk (block : Block) (check : ℕ → Id → Bool) : Bool :=
  (List.range (16 * block.groups)).all fun a => match (block.score a).raw? with
    | some raw => check a raw
    | none => true

/-- No matrix product of the scores `from_` to `from_ + count` starts at `-∞`. -/
def noneStarted (block : Block) (from_ count : ℕ) : Bool :=
  (List.range count).all fun j => match block.score (from_ + j) with
    | .started _ => false
    | _ => true

def scoreOk (block : Block) (target : AMDGPU.Target) (G : Graph) (a : ℕ) : Bool :=
  isOne G ((block.score a).terms target) (nth block.entries a) &&
    match block.score a with
    | .seen _ => (keyOf a 1).blt block.keys
    | .gated .. | .started _ => true
    | .hidden => block.keys.ble (keyOf a 0)

def leavesOk (block : Block) (target : AMDGPU.Target) (G : Graph) : Bool :=
  let leaves := G.maxLeaves target 6 block.own
  (leaves.all fun leaf => (List.range (16 * block.groups)).any fun a => isOne G ((block.score a).terms target) leaf) &&
    (((List.range (16 * block.groups)).all fun a => block.keys.ble (keyOf a 0) ||
      leaves.any fun leaf => isOne G ((block.score a).terms target) leaf) &&
      isOne G (maskTerms block.top) block.mask)

def weightsOk (block : Block) (target : AMDGPU.Target) (G : Graph) : Bool :=
  ((List.range (16 * block.groups)).all fun a => isOne G ((differenceTerms target (block.score a) (nth block.entries a)
      block.top).map (powerTerm target block.mask)) (nth block.weights a)) &&
    ((G.addends target 8 block.ownMass).isPerm block.weights &&
      G.matches (powerTerm target block.mask (.app2 (.lanes (.fadd target)) (.ref block.before)
        (.app1 (.lanes (.neg target)) (.ref block.top)))) block.decay)

def decayedOk (block : Block) (target : AMDGPU.Target) (G : Graph) : Bool :=
  (List.range 4).all fun n => (List.range 16).all fun g =>
    G.matches (.app2 (.lanes (.fmul target)) (.ref (nth block.sumsBefore (16 * n + g))) (.ref block.decay))
      (nth block.decayed (16 * n + g))

/-- What a block computes from its matrix products and from the lanes of a row. No instruction shape occurs. -/
def valuesOk (block : Block) (target : AMDGPU.Target) (G : Graph) : Bool :=
  (block.groups.beq 2 || block.groups.beq 4) && (block.weights.length.beq (16 * block.groups) &&
    (block.keys.ble block.size && ((List.range (16 * block.groups)).all (block.scoreOk target G) &&
      (block.leavesOk target G && (block.weightsOk target G && block.decayedOk target G)))))

/-! ### The shape `32 x 32 x 16` and lanes that are exchanged with `V_PERMLANE` -/

def topOk (block : Block) (target : AMDGPU.Target) (G : Graph) : Bool :=
  isOne G [.app3 (.lanes (.fop3 target .max3)) (.ref block.before) (lowerTerm block.own) (upperTerm block.own),
    .app3 (.lanes (.fop3 target .max3)) (lowerTerm block.own) (upperTerm block.own) (.ref block.before)] block.top

/-- The new sum of all weights. If the sum before is 1, as in the first block, the factor may be added to the
weights of the block. -/
def massOk (block : Block) (target : AMDGPU.Target) (G : Graph) : Bool :=
  let own : Term := .app2 (.lanes (.fadd target)) (lowerTerm block.ownMass) (upperTerm block.ownMass)
  G.matches (.app3 (.lanes (.ffma target)) (.ref block.massBefore) (.ref block.decay) own) block.mass ||
    (G.matches (.app0 (.const 0x3f800000)) block.massBefore &&
      G.matches (.app2 (.lanes (.fadd target)) own (.ref block.decay)) block.mass)

def sumsOk (block : Block) (target : AMDGPU.Target) (G : Graph) : Bool :=
  ((List.range (2 * block.groups)).all fun s => (List.range 4).all fun r =>
    decide (G.get ((block.packed.getD s []).getD r 0) = some ⟨.lanes (.vop2 (.cvtPkBf16 target)),
      [nth block.weights (8 * s + 2 * r), nth block.weights (8 * s + 2 * r + 1)]⟩)) &&
  (List.range 4).all fun n => (List.range 16).all fun g =>
    G.chainOk target g (fun s => (block.vRegs.getD (2 * block.groups * n + s) [], block.packed.getD s []))
      (nth block.decayed (16 * n + g)) (2 * block.groups) (nth block.sums (16 * n + g))

def ok (block : Block) (target : AMDGPU.Target) (G : Graph) (shared : Shared) : Bool :=
  block.valuesOk target G && (block.readsOk target G shared && (block.rawsOk (block.rawOk target G shared) &&
    (block.topOk target G && (block.massOk target G && (block.sumsOk target G && block.noneStarted 0 (16 * block.groups))))))

end Block

end AMDGPU.Symbolic.Softmax
