import AMDGPU.AITER.BwdPreprocess
import AMDGPU.AITER.BwdPreprocessCover

/-!
Whether the words that a compiled `_bwd_preprocess` stores to LDS are the reduced rows. `agrees` compares
the graph below a stored node with one `DotTree`, for one lane, up to the order of the operands of a sum
or a product. A factor is one half of a word of `Out` or `DO`, whose row and element the address check
gives. Elements from `ACTUAL_HEAD_DIM_V` on are zeros.

`BwdPreprocessTreeSound` states what follows for the stored words.
-/

namespace AMDGPU.AITER.BwdPreprocess.Addresses

open Symbolic Symbolic.Checked

/-- An operand of a product: for each lane an element of a row of `Out` (argument 0) or `DO` (argument 2),
`skip` elements after element `d`, or 0 where `on` is 0. -/
structure Factor where
  pointer : Nat
  on : Nat
  m : Nat
  d : Nat
  skip : Nat
  deriving DecidableEq, Repr

namespace Shape

variable (s : Shape)

/-- The places of a word that is read from an input. -/
def wordPlaces (G : Graph) (log : Log (Option Wide)) (id : Id) : Option Factor :=
  match G.get id with
  | some ⟨.readBuffer false delta, [low, high, offset, records']⟩ =>
    bif G.const? records' == some records && (delta % 2).beq 0 then
      (s.pointer G low high).bind fun pointer => (G.wideMasked log guardDepth offset).bind fun masked =>
        bif pointer.beq 0 || pointer.beq 2 then
          (s.wideInputPlace (strides pointer) masked).map fun place =>
            ⟨pointer, masked.guard.on, place.1, place.2, delta / 2⟩
        else none
    else none
  | _ => none

/-- A load of 16 bits gives the lower half of a word at the same address, and the word itself has the same
lower half. -/
def halfOf (G : Graph) (id : Id) : Id :=
  match G.get id with
  | some ⟨.lanes (.narrow { short := true, signed := false, place := .word }), [word, _]⟩ => word
  | _ => id

/-- A half of such a word, moved to the upper half of the register. -/
def factor (G : Graph) (log : Log (Option Wide)) (id : Id) : Option Factor :=
  match G.get id with
  | some ⟨.lanes (.bin .and), [word, bits]⟩ =>
    bif G.const? bits == some 0xffff0000 then
      (s.wordPlaces G log word).map fun place => { place with skip := place.skip + 1 }
    else none
  | some ⟨.lanes (.bin .shl), [word, bits]⟩ =>
    bif G.const? bits == some 16 then s.wordPlaces G log (halfOf G word) else none
  | _ => none

/-- All factors of a graph. -/
def factors (G : Graph) (log : Log (Option Wide)) : Log Factor :=
  (List.range G.size).foldl (fun factors id =>
    match s.factor G log id with
    | some factor => factors.push id factor
    | none => factors) .empty

/-- The factor is element `d` of row `m` in this lane. -/
def isElement (G : Graph) (factors : Log Factor) (pointer id lane m d : Nat) : Bool :=
  id.blt G.size && match factors.get id with
  | none => false
  | some factor => factor.pointer.beq pointer &&
      bif (Lanes.lane factor.on lane).beq 0 then s.headDim.ble d
      else (Lanes.lane factor.m lane).beq m && ((Lanes.lane factor.d lane + factor.skip).beq d &&
        d.blt s.headDim)

def isProduct (G : Graph) (factors : Log Factor) (x y lane m d : Nat) : Bool :=
  (s.isElement G factors 0 x lane m d && s.isElement G factors 2 y lane m d) ||
    (s.isElement G factors 2 x lane m d && s.isElement G factors 0 y lane m d)

/-- The node and the lane whose value a node takes in this lane, for a node that only moves values. -/
def source (G : Graph) (id : Id) (lane : Nat) : Option (Id × Nat) :=
  match G.get id with
  | some ⟨.permute select, [a]⟩ =>
    let lane := Fin.ofNat 64 lane
    bif select.inRange lane then force (select.source lane).val fun lane => some (a, lane) else none
  | some ⟨.atLane from', [a]⟩ => some (a, from'.val)
  | some ⟨.lanes .select, [condition, a, b]⟩ =>
    match G.get condition with
    | some ⟨.laneBit, [low, high]⟩ =>
      match G.const? low, G.const? high with
      | some low, some high => some (bif (pair (BitVec.ofNat 32 low) (BitVec.ofNat 32 high)).getLsbD lane then a else b, lane)
      | _, _ => none
    | _ => none
  | _ => none

/-- The node computes the tree for row `m` in this lane. -/
def agrees (G : Graph) (factors : Log Factor) (target : Target) (m : Nat) :
    Nat → DotTree → Id → Nat → Bool
  | 0, _, _, _ => false
  | fuel + 1, tree, id, lane =>
    match G.get id with
    | some ⟨.lanes (.fadd target'), [a, b]⟩ =>
      match tree with
      | .sum left right => decide (target' = target) &&
          ((agrees G factors target m fuel left a lane && agrees G factors target m fuel right b lane) ||
            (agrees G factors target m fuel right a lane && agrees G factors target m fuel left b lane))
      | _ => false
    | some ⟨.lanes (.fmul target'), [a, b]⟩ =>
      match tree with
      | .product d => decide (target' = target) && s.isProduct G factors a b lane m d
      | _ => false
    | some ⟨.lanes (.ffma target'), [a, b, c]⟩ =>
      match tree with
      | .fused d rest => decide (target' = target) && (s.isProduct G factors a b lane m d &&
          agrees G factors target m fuel rest c lane)
      | _ => false
    | _ => match source G id lane with
      | some (a, lane) => agrees G factors target m fuel tree a lane
      | none => false

/-- How many nodes lie between a stored word and a factor at most. -/
def height : Nat := 40

/-- Every word that a wave stores to LDS before the barrier is the tree of its row. `rows` names the row
of each word of LDS. -/
def treesOk (G : Graph) (factors : Log Factor) (target : Target) (tree : DotTree) (rows : List Nat)
    (places : Places) (stores : List (Id × List (Nat × Id))) (wave : Nat) : Bool :=
  stores.all fun store => (List.range 64).all fun lane => force lane fun lane =>
    match places.at_ store.1 wave lane with
    | some start => store.2.all fun word => force (rows.getD ((start + word.1) / 4) s.preBlock) fun m =>
        m.blt s.preBlock && s.agrees G factors target m height tree word.2 lane
    | none => false

/-- Each entry of `Delta` that a wave stores is the word of its row, loaded from LDS in interval `final`. -/
def deltaOk (G : Graph) (log : Log (Option Wide)) (bytes : Nat) (rows : List Nat) (places : Places)
    (wave final : Nat) : Event → Bool
  | .access _ (.store _ _ (.buffer _ _ offset _) data _) =>
    match (G.wideMasked log guardDepth offset).bind fun masked =>
        (s.wideDeltaPlace masked).map (masked.guard.on, ·), data with
    | some (on, m), [(0, stored)] =>
      match G.get stored with
      | some ⟨.readLds interval delta, [address]⟩ => interval.beq final && (List.range 64).all fun lane => force lane fun lane =>
          bif (Lanes.lane on lane).beq 0 then true
          else match places.at_ address wave lane with
            | some start => force (start + delta) fun byte => (byte % 4).beq 0 && ((byte + 4).ble bytes &&
                (rows.getD (byte / 4) s.preBlock).beq (Lanes.lane m lane))
            | none => false
      | _ => false
    | _, _ => false
  | _ => true

/-- A scalar load reads arguments, or `q_start` and `q_end`. A store to a buffer is made by all lanes. -/
def scalarOk (G : Graph) (kernargBytes : Nat) : Event → Bool
  | .access _ (.sload _ low high delta count) => (delta % 4).beq 0 &&
      ((G.isSgpr 0 low && (G.isSgpr 1 high && (delta + 4 * count).ble kernargBytes)) ||
        (s.varlen && (s.rowPointer G low high && (delta + 4 * count).ble 8)))
  | .access _ (.store low high (.buffer ..) _ _) => G.isOnes low && G.isOnes high
  | _ => true

/-- What a wave stores to LDS and to `Delta`. -/
def waveReduces (G : Graph) (target : Target) (bytes : Nat) (tree : DotTree) (rows : List Nat)
    (events : List Event) (wave : Nat) : Bool :=
  let log := G.wides (s.uniform G wave)
  let places := Checked.places G s.waves events
  s.treesOk G (s.factors G log) target tree rows places (ldsStores 0 events) wave &&
    events.all (s.deltaOk G log bytes rows places wave 1)

end Shape

/-! ### Finding the tree

The tree and the rows of a program are found by evaluation and need no proof. -/

namespace Shape

/-- The tree below a node in one lane. A factor that is zero takes the next element that the row does not
have. -/
partial def findTree (G : Graph) (factors : Log Factor) (id : Id) (lane : Fin 64) (zeros : Nat) :
    Option (DotTree × Nat) :=
  let element (id : Id) : Option Nat := (factors.get id).bind fun factor =>
    if Lanes.lane factor.on lane = 0 then none else some (Lanes.lane factor.d lane + factor.skip)
  let product (a : Id) : Nat × Nat := match element a with
    | some d => (d, zeros)
    | none => (zeros, zeros + 1)
  if let some (a, lane) := source G id lane then findTree G factors a (Fin.ofNat 64 lane) zeros else
  match G.get id with
  | some ⟨.lanes (.fadd _), [a, b]⟩ => do
    let (left, zeros) ← findTree G factors a lane zeros
    let (right, zeros) ← findTree G factors b lane zeros
    return (.sum left right, zeros)
  | some ⟨.lanes (.fmul _), [a, _]⟩ => let (d, zeros) := product a; some (.product d, zeros)
  | some ⟨.lanes (.ffma _), [a, _, c]⟩ => do
    let (d, zeros) := product a
    let (rest, zeros) ← findTree G factors c lane zeros
    return (.fused d rest, zeros)
  | _ => none

/-- The row that a node reduces in one lane. -/
partial def findRow (G : Graph) (factors : Log Factor) (id : Id) (lane : Fin 64) : Option Nat :=
  if let some (a, lane) := source G id lane then findRow G factors a (Fin.ofNat 64 lane) else
  match G.get id with
  | some ⟨.lanes (.fadd _), [a, b]⟩ => (findRow G factors a lane).or (findRow G factors b lane)
  | some ⟨.lanes _, [a, _]⟩ | some ⟨.lanes _, [a, _, _]⟩ => (factors.get a).bind fun factor =>
      if Lanes.lane factor.on lane = 0 then none else some (Lanes.lane factor.m lane)
  | _ => none

end Shape

end AMDGPU.AITER.BwdPreprocess.Addresses
