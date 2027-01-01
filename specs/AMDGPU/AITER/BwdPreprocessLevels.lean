import AMDGPU.AITER.BwdPreprocessTree
import AMDGPU.Symbolic.Rounds

/-!
A reduction across barriers. A round loads partial sums from LDS and stores their sums. The level of an interval
names, for each word of LDS that the interval may load, the row and the partial sum in it. A partial sum is an
index in `trees`, and `joins` says which of them are the sum of two others. `roundReduces` compares the words
that a round stores with the next level.

`BwdPreprocessLevelsSound` states what follows for the words of LDS.
-/

namespace AMDGPU.AITER.BwdPreprocess.Addresses

open Symbolic Symbolic.Checked

/-- For each word its row and its partial sum. -/
abbrev Level := List (Nat × Nat)

structure Reduction where
  trees : List DotTree
  /-- Partial sum, and the two partial sums it adds. -/
  joins : List (Nat × Nat × Nat)
  /-- The levels, by the interval that loads them. -/
  levels : List (Nat × Level)
  deriving DecidableEq, Repr

namespace Reduction

/-- The row and the partial sum of a word when `interval` begins. -/
def at_ (reduction : Reduction) (interval word : Nat) : Option (Nat × Nat) :=
  match reduction.levels.find? (·.1.beq interval) with
  | some level => level.2[word]?
  | none => none

def joined (reduction : Reduction) (sum : Nat) : Option (Nat × Nat) :=
  match reduction.joins.find? (·.1.beq sum) with
  | some join => some join.2
  | none => none

def joinsOk (reduction : Reduction) : Bool :=
  reduction.joins.all fun join =>
    match reduction.trees[join.1]?, reduction.trees[join.2.1]?, reduction.trees[join.2.2]? with
    | some whole, some left, some right => decide (whole = .sum left right)
    | _, _, _ => false

/-- Each level is stored by the round before it, and its partial sums are listed. -/
def levelsOk (reduction : Reduction) (rounds : List Round) : Bool :=
  reduction.levels.all fun level => (level.2.all fun word => word.2.blt reduction.trees.length) &&
    rounds.any fun round => (round.interval + 1).beq level.1 && level.2.length.beq round.words

/-- The partial sum of a row, as the first word of the level for this row has it. -/
def sumOf (reduction : Reduction) (interval row : Nat) : Option Nat :=
  match reduction.levels.find? (·.1.beq interval) with
  | some level => (level.2.find? (·.1.beq row)).map (·.2)
  | none => none

/-- The order in which a row is summed. The compiler may contract an addition for some rows only, so the rows
need not share one. -/
def treeOf (reduction : Reduction) (interval fallback row : Nat) : DotTree :=
  (reduction.trees[(reduction.sumOf interval row).getD fallback]?).getD (.product 0)

/-- The words of the level for one row are one partial sum, which is among `sums`. -/
def whole (reduction : Reduction) (interval : Nat) (sums : List Nat) : Bool :=
  match reduction.levels.find? (·.1.beq interval) with
  | some level => level.2.all fun word => sums.any (·.beq word.2) &&
      match reduction.sumOf interval word.1 with
      | some sum => sum.beq word.2
      | none => false
  | none => false

/-- The rows of the words of a level. -/
def rows (reduction : Reduction) (interval : Nat) : List Nat :=
  match reduction.levels.find? (·.1.beq interval) with
  | some level => level.2.map (·.1)
  | none => []

end Reduction

namespace Shape

variable (s : Shape)

/-- The node computes the partial sum for row `m` in this lane, from factors and from words of the levels
before `limit`. -/
def combines (G : Graph) (factors : Log Factor) (target : Target) (places : Places) (reduction : Reduction)
    (wave limit m : Nat) : Nat → Nat → Id → Nat → Bool
  | 0, _, _, _ => false
  | fuel + 1, sum, id, lane =>
    match source G id lane with
    | some (a, lane) => combines G factors target places reduction wave limit m fuel sum a lane
    | none =>
    match G.get id with
    | some ⟨.readLds interval delta, [address]⟩ => interval.blt limit &&
        match places.at_ address wave lane with
        | some start => force (start + delta) fun byte => (byte % 4).beq 0 &&
            match reduction.at_ interval (byte / 4) with
            | some (row, sum') => row.beq m && sum'.beq sum
            | none => false
        | none => false
    | some ⟨op, args⟩ =>
      match reduction.joined sum with
      | some (left, right) => match op, args with
        | .lanes (.fadd target'), [a, b] => decide (target' = target) &&
          ((combines G factors target places reduction wave limit m fuel left a lane &&
              combines G factors target places reduction wave limit m fuel right b lane) ||
            (combines G factors target places reduction wave limit m fuel right a lane &&
              combines G factors target places reduction wave limit m fuel left b lane))
        | _, _ => false
      | none => match reduction.trees[sum]? with
        | some tree => s.agrees G factors target m height tree id lane
        | none => false
    | none => false

/-- Every word that a wave stores in the round is the partial sum that the next level names for it. -/
def roundReduces (G : Graph) (factors : Log Factor) (target : Target) (places : Places) (reduction : Reduction)
    (round : Round) (events : List Event) (wave : Nat) : Bool :=
  (ldsStores round.interval events).all fun store => (List.range 64).all fun lane => force lane fun lane =>
    match places.at_ store.1 wave lane with
    | some start => store.2.all fun word =>
        match reduction.at_ (round.interval + 1) ((start + word.1) / 4) with
        | some (m, sum) => m.blt s.preBlock &&
            s.combines G factors target places reduction wave (round.interval + 1) m height sum word.2 lane
        | none => false
    | none => false

end Shape

/-! ### Finding the partial sums

The levels of a program are found by evaluation and need no proof. -/

namespace Shape

/-- Whether a node depends on a word of LDS. -/
partial def loads (G : Graph) (id : Id) (lane : Fin 64) : Bool :=
  if let some (a, lane) := source G id lane then loads G a (Fin.ofNat 64 lane) else
  match G.get id with
  | some ⟨.readLds .., _⟩ => true
  | some ⟨.lanes (.fadd _), [a, b]⟩ => loads G a lane || loads G b lane
  | _ => false

/-- The tree below a node in one lane, with the element that each factor has in the row, also where it is zero. -/
partial def findPart (G : Graph) (factors : Log Factor) (id : Id) (lane : Fin 64) : Option DotTree :=
  let element (id : Id) : Nat := match factors.get id with
    | some factor => Lanes.lane factor.d lane + factor.skip
    | none => 0
  if let some (a, lane) := source G id lane then findPart G factors a (Fin.ofNat 64 lane) else
  match G.get id with
  | some ⟨.lanes (.fadd _), [a, b]⟩ => return .sum (← findPart G factors a lane) (← findPart G factors b lane)
  | some ⟨.lanes (.fmul _), [a, _]⟩ => some (.product (element a))
  | some ⟨.lanes (.ffma _), [a, _, c]⟩ => return .fused (element a) (← findPart G factors c lane)
  | _ => none

/-- The row of the first factor below a node, also where the factor is zero. -/
partial def firstRow (G : Graph) (factors : Log Factor) (id : Id) (lane : Fin 64) : Option Nat :=
  if let some (a, lane) := source G id lane then firstRow G factors a (Fin.ofNat 64 lane) else
  match G.get id with
  | some ⟨.lanes (.fadd _), [a, _]⟩ => firstRow G factors a lane
  | some ⟨.lanes _, [a, _]⟩ | some ⟨.lanes _, [a, _, _]⟩ => (factors.get a).map fun factor => Lanes.lane factor.m lane
  | _ => none

/-- The index of a tree, which is added if it is new. -/
def _root_.AMDGPU.AITER.BwdPreprocess.Addresses.Reduction.index (reduction : Reduction) (tree : DotTree) : Reduction × Nat :=
  match reduction.trees.findIdx? (· = tree) with
  | some index => (reduction, index)
  | none => ({ reduction with trees := reduction.trees ++ [tree] }, reduction.trees.length)

/-- The row and the partial sum that a node computes in one lane. -/
partial def findSum (G : Graph) (factors : Log Factor) (places : Places) (wave : Nat) (id : Id) (lane : Fin 64)
    (reduction : Reduction) : Option (Reduction × Nat × Nat) :=
  if let some (a, lane) := source G id lane then
    findSum G factors places wave a (Fin.ofNat 64 lane) reduction else
  match G.get id with
  | some ⟨.readLds interval delta, [address]⟩ => do
    let start ← places.at_ address wave lane
    let (row, sum) ← reduction.at_ interval ((start + delta) / 4)
    return (reduction, row, sum)
  | some ⟨.lanes (.fadd _), [a, b]⟩ =>
    if loads G id lane then do
      let (reduction, row, left) ← findSum G factors places wave a lane reduction
      let (reduction, _, right) ← findSum G factors places wave b lane reduction
      match reduction.joins.find? fun join => join.2 = (left, right) || join.2 = (right, left) with
      | some join => return (reduction, row, join.1)
      | none =>
        let sum := reduction.trees.length
        return ({ reduction with
          trees := reduction.trees ++ [.sum (← reduction.trees[left]?) (← reduction.trees[right]?)]
          joins := reduction.joins ++ [(sum, left, right)] }, row, sum)
    else base reduction
  | _ => base reduction
where
  base (reduction : Reduction) : Option (Reduction × Nat × Nat) := do
    let tree ← findPart G factors id lane
    let (reduction, sum) := reduction.index tree
    return (reduction, (← (findRow G factors id lane).or (firstRow G factors id lane)), sum)

/-- The level that a round leaves. -/
def nextLevel (s : Shape) (G : Graph) (places : Places) (events : List Event) (round : Round)
    (reduction : Reduction) : Option Reduction := do
  let mut reduction := reduction
  let mut level : Array (Option (Nat × Nat)) := Array.replicate round.words none
  for wave in List.range s.waves do
    let factors := s.factors G (G.wides (s.uniform G wave))
    for (address, words) in ldsStores round.interval events do
      for lane in List.finRange 64 do
        for (delta, word) in words do
          let index := ((← places.at_ address wave lane) + delta) / 4
          if (level[index]?).join.isNone then
            let (next, row, sum) ← findSum G factors places wave word lane reduction
            reduction := next
            level := level.set! index (some (row, sum))
  let words ← level.toList.mapM id
  return { reduction with levels := reduction.levels ++ [(round.interval + 1, words)] }

def reductionOf (s : Shape) (last : SymPoint) (events : List Event) (rounds : List Round) : Option Reduction :=
  let G := last.regs.graph
  let places := Checked.places G s.waves events
  rounds.foldlM (fun reduction round => s.nextLevel G places events round reduction) ⟨[], [], []⟩

/-- How many words an LDS access of the interval stores. -/
def wordsIn (interval : Nat) (events : List Event) : Nat :=
  (events.findSome? fun
    | .access at_ (.store _ _ (.lds _) _ words) => if at_ = interval then some words else none
    | _ => none).getD 1

/-- The rounds of a run. -/
def roundsOf (s : Shape) (last : SymPoint) (events : List Event) : List Round := Id.run do
  let places := Checked.places last.regs.graph s.waves events
  let mut rounds := []
  for interval in List.range last.interval do
    let stores := ldsStores interval events
    unless stores.isEmpty do
      let mut table : Array (Option Site) := #[]
      let mut owned := true
      for site in sites s.waves 1 stores do
        let word := ((places.at_ site.offset site.wave site.lane).getD 0 + site.delta) / 4
        if word < 65536 then
          if table.size ≤ word then table := table ++ Array.replicate (word + 1 - table.size) none
          match table[word]?.join with
          | some first => if first.wave ≠ site.wave then owned := false
          | none => table := table.set! word (some site)
      rounds := rounds ++ [⟨interval, table.size, table.toList.map (·.getD ⟨0, 0, 0, 0, 0⟩), owned,
        if owned then 1 else wordsIn interval events⟩]
  return rounds

end Shape

end AMDGPU.AITER.BwdPreprocess.Addresses
