import AMDGPU.Reconstruct.FootprintCertSpec
import AMDGPU.Symbolic.Linear

/-! Expected statements for the separation of global stores.

`OneWriter` for the global stores of a grid is what `FootprintCertSpec.CheckExpected` leaves to prove. The
stores of one tensor lie at `base + stride₀ * index₀ + stride₁ * index₁ + …` with strides that are at least as
long as what they contain. `check` finds these forms in the graph of a symbolic run, for every lane of every
wave of a workgroup, and compares the places of all stores. The strides, the extents, the pointers and the
number of workgroups stay unknown. -/

namespace AMDGPU.Separation

open Symbolic

/-- One dimension of a tensor. The inner dimensions come first. -/
structure Axis where
  stride : Nat
  extent : Nat

/-- The offset of an element. -/
def offset : List Axis → List Nat → Nat
  | axis :: axes, index :: indices => axis.stride * index + offset axes indices
  | _, _ => 0

def InRange : List Axis → List Nat → Prop
  | [], [] => True
  | axis :: axes, index :: indices => index < axis.extent ∧ InRange axes indices
  | _, _ => False

/-- The bytes from the first element to the end of the last one. -/
def span (size : Nat) : List Axis → Nat
  | [] => size
  | axis :: axes => span ((axis.extent - 1) * axis.stride + size) axes

/-- Each stride is at least the span of the dimensions inside it. -/
def Nested (size : Nat) : List Axis → Prop
  | [] => True
  | axis :: axes => size ≤ axis.stride ∧ Nested ((axis.extent - 1) * axis.stride + size) axes

/-- Where the elements of a tensor are stored. -/
structure Region where
  base : Nat
  size : Nat
  axes : List Axis

def Region.end (region : Region) : Nat := region.base + span region.size region.axes

/-- Stores to the elements of nested tensors that lie apart have one writer, if the place of an element
determines the writer and the value. -/
def RegionsExpected : Prop :=
  ∀ (ι : Type) (stores : ι → List Stored) (regions : List Region)
    (place : ι → Stored → Nat × List Nat),
    (∀ region ∈ regions, Nested region.size region.axes) →
    regions.Pairwise (fun a b => a.end ≤ b.base ∨ b.end ≤ a.base) →
    (∀ i, ∀ entry ∈ stores i, ∃ region, regions[(place i entry).1]? = some region ∧
      InRange region.axes (place i entry).2 ∧ entry.size = region.size ∧
      entry.address = region.base + offset region.axes (place i entry).2) →
    (∀ i j, ∀ a ∈ stores i, ∀ b ∈ stores j, place i a = place j b → i = j ∧ a.value = b.value) →
    OneWriter stores

/-! ### The check -/

/-- A dimension as the code computes it. The index is `digit + count * group`, where `digit < count` is a
number for each lane and `group` is a coordinate of the workgroup, or `digit` alone. -/
structure Dim where
  stride : Affine
  count : Nat
  group : Option Nat := none

/-- A tensor with the nodes of its pointer. -/
structure Tensor where
  low : Id
  high : Id
  size : Nat
  dims : List Dim

def Dim.index (dim : Dim) (digit : Nat) : Affine :=
  match dim.group with
  | none => ⟨digit, []⟩
  | some atom => ⟨digit, [(atom, dim.count)]⟩

/-- The offset of an element as a linear form. -/
def form (product : Nat → Nat → Option Nat) : List Dim → List Nat → Option Affine
  | [], [] => some ⟨0, []⟩
  | dim :: dims, digit :: digits =>
    (dim.stride.expand product (dim.index digit)).bind fun part =>
      (form product dims digits).map fun rest => part.add rest
  | _, _ => none

/-- One stored value of an operation. -/
structure Piece where
  maskLow : Id
  maskHigh : Id
  address : Symbolic.Address
  delta : Nat
  size : Nat
  data : Id

def pieces : SymOp → List Piece
  | .store low high address data => data.map fun entry => ⟨low, high, address, entry.1, 4, entry.2⟩
  | .nstore short low high address delta data => [⟨low, high, address, delta, if short then 2 else 1, data⟩]
  | _ => []

/-- The values that a run stores to global memory. Their position is their number. -/
def globalPieces (events : List Event) : List Piece :=
  (events.flatMap fun
    | .access _ op | .update _ op | .readback _ op _ => pieces op
    | _ => []).filter fun piece => match piece.address with
      | .lds _ => false
      | _ => true

/-- Every digit is below its count. -/
def fits : List Dim → List Nat → Bool
  | [], [] => true
  | dim :: dims, digit :: digits => Nat.blt digit dim.count && fits dims digits
  | _, _ => false

/-- A lane whose guard fails has no address. -/
def noAddress (G : Graph) (piece : Piece) (outside : Word) : Bool :=
  match piece.address with
  | .buffer _ _ _ records => match G.const? records with
    | some limit => Nat.ble limit (outside.toNat + piece.delta)
    | none => false
  | _ => false

def Piece.offset? (piece : Piece) : Option Id :=
  match piece.address with
  | .buffer _ _ offset _ => some offset
  | _ => none

/-- The guard of a lane fails in every workgroup, so the lane stores nothing. -/
def silent (G : Graph) (uniform : Uniform) (depth : Nat) (piece : Piece) (lane : Fin 64) : Bool :=
  match piece.offset?.bind (G.masked uniform depth lane) with
  | some masked => masked.guard == Guard.const false && noAddress G piece masked.outside
  | none => false

/-- The address of a piece in one lane is that of the element at `place`. -/
def pieceAt (G : Graph) (uniform : Uniform) (depth : Nat) (tensors : List Tensor) (piece : Piece)
    (lane : Fin 64) (place : Nat × List Nat) : Bool :=
  let nodes := match piece.address with
    | .buffer low high offset _ => some (low, high, offset)
    | .global low high offset => if piece.delta = 0 then some (low, high, offset) else none
    | .lds _ => none
  match nodes, tensors[place.1]? with
  | some (low, high, offset), some tensor => match G.masked uniform depth lane offset with
    | some masked => low == tensor.low && high == tensor.high && piece.size == tensor.size &&
        Nat.blt 0 piece.size && fits tensor.dims place.2 &&
        (form uniform.product tensor.dims place.2).map Affine.tidy ==
          some (masked.offset.add ⟨piece.delta, []⟩).tidy &&
        (masked.guard == Guard.const true || noAddress G piece masked.outside)
    | none => false
  | _, _ => false

/-- The digits of a place as one number. -/
def mix : List Dim → List Nat → Nat
  | dim :: dims, digit :: digits => digit + dim.count * mix dims digits
  | _, _ => 0

def key (tensors : List Tensor) (place : Nat × List Nat) : Nat :=
  place.1 + tensors.length * mix ((tensors[place.1]?.map (·.dims)).getD []) place.2

/-- No number occurs twice or is in the bitmap. -/
def fresh : List Nat → Nat → Bool
  | [], _ => true
  | key :: keys, seen => match seen.testBit key with
    | true => false
    | false => fresh keys (seen ||| 2 ^ key)

/-- Waves, numbers of stored values and lanes. -/
def slots (waves count : Nat) : List (Fin waves × Fin count × Fin 64) :=
  (List.finRange waves).flatMap fun i => (List.finRange count).flatMap fun n =>
    (List.finRange 64).map fun lane => (i, n, lane)

/-- For all lanes of the waves of a workgroup that may store, `place` names the element that each value goes
to, and no two values go to one element. -/
def check {waves : Nat} (G : Graph) (uniforms : Fin waves → Uniform) (depth : Nat) (tensors : List Tensor)
    (events : List Event) (place : Fin waves → Nat → Fin 64 → Nat × List Nat) : Bool :=
  let list := globalPieces events
  let active := (slots waves list.length).filter fun slot =>
    !silent G (uniforms slot.1) depth list[slot.2.1] slot.2.2
  active.all (fun slot =>
    pieceAt G (uniforms slot.1) depth tensors list[slot.2.1] slot.2.2 (place slot.1 slot.2.1 slot.2.2)) &&
  fresh (active.map fun slot => key tensors (place slot.1 slot.2.1 slot.2.2)) 0

/-- What the check decides, in both directions, about the lanes that may store: each address is the one of the
element that `place` names, and two stored values never have the same element. `CheckExpected` gives the
meaning of the first part. -/
def DecisionExpected : Prop :=
  ∀ (waves : Nat) (G : Graph) (uniforms : Fin waves → Uniform) (depth : Nat) (tensors : List Tensor)
    (events : List Event) (place : Fin waves → Nat → Fin 64 → Nat × List Nat),
  let mayStore (i : Fin waves) (n : Nat) (lane : Fin 64) :=
    ∃ piece, (globalPieces events)[n]? = some piece ∧ silent G (uniforms i) depth piece lane = false
  check G uniforms depth tensors events place = true ↔
    (∀ (i : Fin waves) (n : Nat) (lane : Fin 64), mayStore i n lane → ∃ piece,
      (globalPieces events)[n]? = some piece ∧ pieceAt G (uniforms i) depth tensors piece lane (place i n lane) = true) ∧
    ∀ (i j : Fin waves) (n m : Nat) (lane lane' : Fin 64), mayStore i n lane → mayStore j m lane' →
      place i n lane = place j m lane' → i = j ∧ n = m ∧ lane = lane'

/-! ### Atoms of a launch -/

/-- Atom `k` is `s[k]` for `k < 128`. The next 128 are the first words of the kernel arguments, to which
`s[0:1]` points. The atoms from `2 ^ 16` on are the products of two of these. -/
def launchAtoms (scalars : SReg → Word) (global : Memory) (atom : Nat) : Word :=
  let one (atom : Nat) : Word :=
    if atom < 128 then scalars atom
    else global.read ((pair (scalars 0) (scalars 1)).toNat + 4 * (atom - 128))
  if atom < 2 ^ 16 then one atom else one (atom / 256 % 256) * one (atom % 256)

def launchProduct (a b : Nat) : Option Nat :=
  if a < 256 ∧ b < 256 then some (2 ^ 16 + 256 * min a b + max a b) else none

/-- The registers and arguments of a wave whose lanes have consecutive work-item ids. -/
def launchUniform (G : Graph) (item : Nat) : Uniform where
  item
  product := launchProduct
  node id := match G.get id with
    | some ⟨.sgpr index, []⟩ => if index < 128 then some ⟨0, [(index, 1)]⟩ else none
    | some ⟨.readGlobal false delta, [low, high, offset]⟩ =>
      if G.isSgpr 0 low && G.isSgpr 1 high && G.const? offset == some 0 && delta % 4 == 0 && Nat.blt delta 512
      then some ⟨0, [(128 + delta / 4, 1)]⟩ else none
    | _ => none

def LaunchUniformExpected : Prop :=
  ∀ (G : Graph) (env : Env) (item : Nat) (scalars : SReg → Word), G.Wf →
    (∀ index < 128, env.regs.sgpr index = scalars index) →
    (∀ lane : Fin 64, (env.regs.vgpr 0)[lane] = BitVec.ofNat 32 (item + lane)) →
    (launchUniform G item).Holds (launchAtoms scalars env.global) G env

/-! ### What it establishes -/

/-- The indices of an element in the workgroup with these atoms. -/
def indices (atoms : Nat → Word) : List Dim → List Nat → List Nat
  | dim :: dims, digit :: digits =>
    (digit + (dim.group.elim 0 fun atom => dim.count * (atoms atom).toNat)) :: indices atoms dims digits
  | _, _ => []

variable {Group : Type} {waves : Nat}

/-- The environment in which a wave issues its stores. -/
noncomputable def storeEnv (start : Machine Group waves) (G : Graph) (events : List Event) (g : Group)
    (i : Fin waves) : Env :=
  { regs := (start.wave g i).regs, param := fun _ => 0, laneParam := fun _ _ => 0
    global := start.global, final := start.global, lds := Footprint.ldsAt start G events g, start := 0 }

/-- The tensors of a launch. `atoms` gives the values of the atoms in each workgroup. -/
structure Layout (start : Machine Group waves) (G : Graph) (events : List Event)
    (uniforms : Fin waves → Uniform) (depth : Nat) (tensors : List Tensor)
    (place : Fin waves → Nat → Fin 64 → Nat × List Nat) (atoms : Group → Nat → Word)
    (regions : List Region) : Prop where
  uniform : ∀ g i, Machine.Runs start g i → (uniforms i).Holds (atoms g) G (storeEnv start G events g i)
  /-- The tensors are those of the check, with the pointers and strides of this launch. -/
  size : regions.map (·.size) = tensors.map (·.size)
  base : ∀ g i, Machine.Runs start g i → ∀ (n : Nat) (tensor : Tensor) (region : Region), tensors[n]? = some tensor →
    regions[n]? = some region → ∀ lane, (pair (G.value (storeEnv start G events g i) tensor.low lane)
      (G.value (storeEnv start G events g i) tensor.high lane)).toNat = region.base
  strides : ∀ g (n : Nat) (tensor : Tensor) (region : Region), tensors[n]? = some tensor → regions[n]? = some region →
    tensor.dims.map (fun dim => (dim.stride.value (atoms g)).toNat) = region.axes.map (·.stride)
  nested : ∀ region ∈ regions, Nested region.size region.axes ∧ span region.size region.axes ≤ 2 ^ 32
  apart : regions.Pairwise fun a b => a.end ≤ b.base ∨ b.end ≤ a.base
  /-- The coordinates on the dimensions of one tensor identify the workgroup. -/
  group : ∀ g h, ∀ tensor ∈ tensors,
    (∀ dim ∈ tensor.dims, ∀ atom ∈ dim.group, atoms g atom = atoms h atom) → g = h
  /-- A lane stores only if its guard holds, and then to an element of the tensor. -/
  inside : ∀ g i, Machine.Runs start g i → ∀ (n : Nat) (piece : Piece), (globalPieces events)[n]? = some piece →
    ∀ (lane : Fin 64) (tensor : Tensor) (region : Region), tensors[(place i n lane).1]? = some tensor →
    regions[(place i n lane).1]? = some region →
    (laneMask (storeEnv start G events g i) G piece.maskLow piece.maskHigh)[lane] = true →
    (∀ low high offset records masked, piece.address = .buffer low high offset records →
      G.masked (uniforms i) depth lane offset = some masked → masked.guard.holds (atoms g) = true) →
    InRange region.axes (indices (atoms g) tensor.dims (place i n lane).2)

/-- A successful check proves that the global stores of the grid have one writer. -/
def CheckExpected : Prop :=
  ∀ (Group : Type) (waves : Nat) (start : Machine Group waves) (G : Graph) (events : List Event)
    (uniforms : Fin waves → Uniform) (depth : Nat) (tensors : List Tensor)
    (place : Fin waves → Nat → Fin 64 → Nat × List Nat) (atoms : Group → Nat → Word)
    (regions : List Region), G.Wf → check G uniforms depth tensors events place = true →
    Layout start G events uniforms depth tensors place atoms regions →
    OneWriter (Footprint.allStores start G events).global

end AMDGPU.Separation
