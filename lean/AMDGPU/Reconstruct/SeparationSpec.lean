import AMDGPU.Reconstruct.FootprintCertSpec
import AMDGPU.Symbolic.Linear
import AMDGPU.Symbolic.Wide

/-! Expected statements for the separation of global stores.

`OneWriter` for the global stores of a grid is what `FootprintCertSpec.CheckExpected` leaves to prove. The
stores of one tensor lie at `base + stride₀ * index₀ + stride₁ * index₁ + …` with strides that are at least as
long as what they contain. `check` finds these forms in the graph of a symbolic run, for every lane of every
wave of a workgroup, and compares the places of all stores. The strides, the extents, the pointers and the
number of workgroups stay unknown.

A kernel guards a store by selecting between its offset and one beyond the end of the buffer. The check needs
no meaning of the condition: whichever side is selected, the lane stores to its own element or nowhere. -/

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

/-- A tensor with the nodes that hold its pointer. A program may calculate the pointer again for a store. -/
structure Tensor where
  pointers : List (Id × Id)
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
  | .store low high address data _ => data.map fun entry => ⟨low, high, address, entry.1, 4, entry.2⟩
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

/-- The form of one lane. -/
def laneForm (x : Wide) (lane : Fin 64) : Affine :=
  ⟨Lanes.lane x.constant lane, x.terms.map fun term => (term.1, Lanes.lane term.2 lane)⟩

/-- Whether a word is not 0 in a lane, if the forms of the nodes tell. -/
def truth (G : Graph) (forms : Log (Option Wide)) : Nat → Fin 64 → Id → Option Bool
  | 0, _, _ => none
  | fuel + 1, lane, id =>
    match (forms.get id).join with
    | some ⟨constant, []⟩ => some !(Lanes.lane constant lane).beq 0
    | _ => match G.get id with
      | some ⟨.lanes .nonzero, [a]⟩ => truth G forms fuel lane a
      | some ⟨.lanes (.carry .mulI32), [_, _, old]⟩ => truth G forms fuel lane old
      | some ⟨.lanes (.bin .and), [a, b]⟩ =>
        match truth G forms fuel lane a, truth G forms fuel lane b with
        | some false, _ | _, some false => some false
        | _, _ => none
      | some ⟨.lanes (.bin .or), [a, b]⟩ =>
        match truth G forms fuel lane a, truth G forms fuel lane b with
        | some true, _ | _, some true => some true
        | some false, some false => some false
        | _, _ => none
      | some ⟨.laneBit, [low, high]⟩ => (G.guardWord (if lane.val < 32 then low else high)).bind fun half =>
        truth G forms fuel (half.1.getD lane) half.2
      | _ => none

/-- The forms of the values that a node may have in a lane. -/
def candidates (G : Graph) (forms : Log (Option Wide)) : Nat → Fin 64 → Id → Option (List Affine)
  | 0, _, _ => none
  | fuel + 1, lane, id =>
    match (forms.get id).join with
    | some form => some [laneForm form lane]
    | none => match G.get id with
      | some ⟨.lanes .select, [condition, a, b]⟩ => match truth G forms fuel lane condition with
        | some true => candidates G forms fuel lane a
        | some false => candidates G forms fuel lane b
        | none => (candidates G forms fuel lane a).bind fun first =>
          (candidates G forms fuel lane b).map fun second => first ++ second
      | _ => none

/-- `truth` and `candidates` are right in every environment that the forms describe. -/
def CandidatesExpected : Prop :=
  ∀ (G : Graph) (env : Env) (uniform : Uniform) (atoms : Nat → Word), G.Wf → uniform.Holds atoms G env →
    ∀ (fuel : Nat) (lane : Fin 64) (id : Id),
      (∀ holds, truth G (G.wides uniform) fuel lane id = some holds → (G.value env id lane != 0) = holds) ∧
      ∀ list, candidates G (G.wides uniform) fuel lane id = some list →
        ∃ x ∈ list, G.value env id lane = x.value atoms

/-- A lane with this offset has no address, because the offset is beyond the records of the buffer. -/
def beyond (G : Graph) (piece : Piece) (offset : Affine) : Bool :=
  match piece.address, offset.tidy with
  | .buffer _ _ _ records, ⟨constant, []⟩ => match G.const? records with
    | some limit => Nat.ble limit (constant + piece.delta)
    | none => false
  | _, _ => false

def Piece.offset? (piece : Piece) : Option Id :=
  match piece.address with
  | .buffer _ _ offset _ => some offset
  | _ => none

/-- `EXEC` disables the lane. -/
def disabled (forms : Log (Option Wide)) (piece : Piece) (lane : Fin 64) : Bool :=
  match (forms.get (if lane.val < 32 then piece.maskLow else piece.maskHigh)).join with
  | some ⟨constant, []⟩ => !(Lanes.lane constant 0).testBit (lane.val % 32)
  | _ => false

/-- The lane stores nothing in any workgroup. -/
def silent (G : Graph) (forms : Log (Option Wide)) (fuel : Nat) (piece : Piece) (lane : Fin 64) : Bool :=
  disabled forms piece lane ||
    match piece.offset?.bind (candidates G forms fuel lane) with
    | some offsets => offsets.all (beyond G piece)
    | none => false

/-- The address of a piece in one lane is that of the element at `place`, if the lane has an address. -/
def pieceAt (G : Graph) (product : Nat → Nat → Option Nat) (forms : Log (Option Wide)) (fuel : Nat)
    (tensors : List Tensor) (piece : Piece) (lane : Fin 64) (place : Nat × List Nat) : Bool :=
  let nodes := match piece.address with
    | .buffer low high offset _ => some (low, high, offset)
    | .global low high offset => if piece.delta = 0 then some (low, high, offset) else none
    | .lds _ => none
  match nodes, tensors[place.1]? with
  | some (low, high, offset), some tensor =>
    tensor.pointers.contains (low, high) && piece.size == tensor.size &&
      Nat.blt 0 piece.size && fits tensor.dims place.2 &&
      match (form product tensor.dims place.2).map Affine.tidy, candidates G forms fuel lane offset with
      | some element, some offsets => offsets.all fun offset =>
        beyond G piece offset || element == (offset.add ⟨piece.delta, []⟩).tidy
      | _, _ => false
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
def check {waves : Nat} (G : Graph) (uniforms : Fin waves → Uniform) (forms : Fin waves → Log (Option Wide))
    (fuel : Nat) (tensors : List Tensor) (events : List Event) (place : Fin waves → Nat → Fin 64 → Nat × List Nat) : Bool :=
  let list := globalPieces events
  let active := (slots waves list.length).filter fun slot =>
    !silent G (forms slot.1) fuel list[slot.2.1] slot.2.2
  active.all (fun slot =>
    pieceAt G (uniforms slot.1).product (forms slot.1) fuel tensors list[slot.2.1] slot.2.2
      (place slot.1 slot.2.1 slot.2.2)) &&
  fresh (active.map fun slot => key tensors (place slot.1 slot.2.1 slot.2.2)) 0

/-- What the check decides, in both directions, about the lanes that may store: each address is the one of the
element that `place` names, and two stored values never have the same element. `CheckExpected` gives the
meaning of the first part. -/
def DecisionExpected : Prop :=
  ∀ (waves : Nat) (G : Graph) (uniforms : Fin waves → Uniform)
    (forms : Fin waves → Log (Option Wide)) (fuel : Nat) (tensors : List Tensor)
    (events : List Event) (place : Fin waves → Nat → Fin 64 → Nat × List Nat),
  let mayStore (i : Fin waves) (n : Nat) (lane : Fin 64) :=
    ∃ piece, (globalPieces events)[n]? = some piece ∧ silent G (forms i) fuel piece lane = false
  check G uniforms forms fuel tensors events place = true ↔
    (∀ (i : Fin waves) (n : Nat) (lane : Fin 64), mayStore i n lane → ∃ piece,
      (globalPieces events)[n]? = some piece ∧
        pieceAt G (uniforms i).product (forms i) fuel tensors piece lane (place i n lane) = true) ∧
    ∀ (i j : Fin waves) (n m : Nat) (lane lane' : Fin 64), mayStore i n lane → mayStore j m lane' →
      place i n lane = place j m lane' → i = j ∧ n = m ∧ lane = lane'

/-! ### Atoms of a launch -/

/-- No node has a name. -/
def unnamed : Nat → Word := fun _ => 0

/-- Atom `k` is `s[k]` for `k < 128`. The next 112 are the first words of the kernel arguments, to which
`s[0:1]` points, and the last 16 below 256 are `named`. The atoms from `2 ^ 16` on are the products of two of
these. -/
def launchAtoms (scalars : SReg → Word) (global : Memory) (named : Nat → Word) (atom : Nat) : Word :=
  let one (atom : Nat) : Word :=
    if atom < 128 then scalars atom
    else if atom < 240 then global.read ((pair (scalars 0) (scalars 1)).toNat + 4 * (atom - 128))
    else named (atom - 240)
  if atom < 2 ^ 16 then one atom else one (atom / 256 % 256) * one (atom % 256)

def launchProduct (a b : Nat) : Option Nat :=
  if a < 256 ∧ b < 256 then some (2 ^ 16 + 256 * min a b + max a b) else none

/-- The registers and arguments of a wave whose lanes have consecutive work-item ids. `fixed` lists registers
whose value is known, such as `EXEC`. `names` lists nodes that count as atoms, such as a tensor index that the
program calculates from a workgroup coordinate by more than a linear form. -/
def launchUniform (G : Graph) (item : Nat) (fixed : List (Nat × Word) := []) (names : List Id := []) :
    Uniform where
  item
  product := launchProduct
  node id := match names.findIdx? (Nat.beq id) with
    | some index => if index < 16 then some ⟨0, [(240 + index, 1)]⟩ else none
    | none => match G.get id with
      | some ⟨.sgpr index, []⟩ => match fixed.lookup index with
        | some word => some ⟨word.toNat, []⟩
        | none => if index < 128 then some ⟨0, [(index, 1)]⟩ else none
      | some ⟨.readGlobal false delta, [low, high, offset]⟩ =>
        if G.isSgpr 0 low && G.isSgpr 1 high && G.const? offset == some 0 && delta % 4 == 0 && Nat.blt delta 448
        then some ⟨0, [(128 + delta / 4, 1)]⟩ else none
      | _ => none

def LaunchUniformExpected : Prop :=
  ∀ (G : Graph) (env : Env) (item : Nat) (fixed : List (Nat × Word)) (names : List Id) (scalars : SReg → Word)
    (named : Nat → Word), G.Wf →
    (∀ entry ∈ fixed, env.regs.sgpr entry.1 = entry.2) →
    (∀ index < 128, env.regs.sgpr index = scalars index) →
    (∀ (index : Nat) (id : Id), names[index]? = some id → ∀ lane, G.value env id lane = named index) →
    (∀ lane : Fin 64, (env.regs.vgpr 0)[lane] = BitVec.ofNat 32 (item + lane)) →
    (launchUniform G item fixed names).Holds (launchAtoms scalars env.global named) G env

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

/-- The tensors as the program finds them in one workgroup. `atoms` gives the values of the atoms. -/
structure GroupLayout (start : Machine Group waves) (G : Graph) (events : List Event)
    (uniforms : Fin waves → Uniform) (tensors : List Tensor)
    (place : Fin waves → Nat → Fin 64 → Nat × List Nat) (atoms : Nat → Word) (regions : List Region) (g : Group) :
    Prop where
  uniform : ∀ i, Machine.Runs start g i → (uniforms i).Holds atoms G (storeEnv start G events g i)
  /-- The tensors are those of the check, with the pointers and strides of this launch. -/
  size : regions.map (·.size) = tensors.map (·.size)
  base : ∀ i, Machine.Runs start g i → ∀ (n : Nat) (tensor : Tensor) (region : Region), tensors[n]? = some tensor →
    regions[n]? = some region → ∀ pointer ∈ tensor.pointers, ∀ lane,
      (pair (G.value (storeEnv start G events g i) pointer.1 lane)
        (G.value (storeEnv start G events g i) pointer.2 lane)).toNat = region.base
  strides : ∀ (n : Nat) (tensor : Tensor) (region : Region), tensors[n]? = some tensor → regions[n]? = some region →
    tensor.dims.map (fun dim => (dim.stride.value atoms).toNat) = region.axes.map (·.stride)
  /-- A lane that stores has an element of the tensor. -/
  inside : ∀ i, Machine.Runs start g i → ∀ (n : Nat) (piece : Piece), (globalPieces events)[n]? = some piece →
    ∀ (lane : Fin 64) (tensor : Tensor) (region : Region), tensors[(place i n lane).1]? = some tensor →
    regions[(place i n lane).1]? = some region →
    (laneMask (storeEnv start G events g i) G piece.maskLow piece.maskHigh)[lane] = true →
    (∃ address, piece.address.byte? (storeEnv start G events g i) G piece.delta lane = some address) →
    InRange region.axes (indices atoms tensor.dims (place i n lane).2)

/-- The tensors do not overlap, and neither do their elements. -/
structure Placed (regions : List Region) : Prop where
  nested : ∀ region ∈ regions, Nested region.size region.axes ∧ span region.size region.axes ≤ 2 ^ 32
  apart : regions.Pairwise fun a b => a.end ≤ b.base ∨ b.end ≤ a.base

/-- The tensors of a launch. `atoms` gives the values of the atoms in each workgroup. -/
structure Layout (start : Machine Group waves) (G : Graph) (events : List Event)
    (uniforms : Fin waves → Uniform) (tensors : List Tensor)
    (place : Fin waves → Nat → Fin 64 → Nat × List Nat) (atoms : Group → Nat → Word)
    (regions : List Region) : Prop where
  each : ∀ g, GroupLayout start G events uniforms tensors place (atoms g) regions g
  placed : Placed regions
  /-- The coordinates on the dimensions of one tensor identify the workgroup. -/
  group : ∀ g h, ∀ tensor ∈ tensors,
    (∀ dim ∈ tensor.dims, ∀ atom ∈ dim.group, atoms g atom = atoms h atom) → g = h

/-- A successful check proves that the global stores of the grid have one writer. -/
def CheckExpected : Prop :=
  ∀ (Group : Type) (waves : Nat) (start : Machine Group waves) (G : Graph) (events : List Event)
    (uniforms : Fin waves → Uniform) (forms : Fin waves → Log (Option Wide)) (fuel : Nat)
    (tensors : List Tensor) (place : Fin waves → Nat → Fin 64 → Nat × List Nat) (atoms : Group → Nat → Word)
    (regions : List Region), G.Wf → (∀ i, G.wides (uniforms i) = forms i) →
    check G uniforms forms fuel tensors events place = true →
    Layout start G events uniforms tensors place atoms regions →
    OneWriter (Footprint.allStores start G events).global

/-- The check of one path through a program. -/
structure Sites (waves : Nat) where
  uniforms : Fin waves → Uniform
  forms : Fin waves → Log (Option Wide)
  fuel : Nat
  tensors : List Tensor
  place : Fin waves → Nat → Fin 64 → Nat × List Nat

/-- `CheckExpected` for a grid whose workgroups take different paths. The paths write the same tensors, with
the same dimensions, so equal places come from one workgroup and therefore from one path. -/
def RoutesExpected : Prop :=
  ∀ (Group : Type) (waves : Nat) (start : Machine Group waves) (take : Group → Footprint.Route waves)
    (sites : Group → Sites waves) (atoms : Group → Nat → Word) (regions : List Region),
  let G (g : Group) := (take g).last.regs.graph
  (∀ g i, Machine.Runs start g i → (G g).Wf) →
  (∀ g i, (G g).wides ((sites g).uniforms i) = (sites g).forms i) →
  (∀ g, check (G g) (sites g).uniforms (sites g).forms (sites g).fuel (sites g).tensors (take g).events
    (sites g).place = true) →
  (∀ g, GroupLayout start (G g) (take g).events (sites g).uniforms (sites g).tensors (sites g).place (atoms g)
    regions g) →
  Placed regions →
  (∀ g h, (sites g).tensors.map (·.dims) = (sites h).tensors.map (·.dims)) →
  (∀ g h, ∀ tensor ∈ (sites g).tensors,
    (∀ dim ∈ tensor.dims, ∀ atom ∈ dim.group, atoms g atom = atoms h atom) → g = h) →
    OneWriter (Footprint.routeStores start take).global

/-! ### Runs that start anywhere -/

/-- The number of a tensor to which a run may store. -/
def Sites.Uses (sites : Sites waves) (G : Graph) (events : List Event) (number : Nat) : Prop :=
  ∃ i n lane piece, (globalPieces events)[n]? = some piece ∧ silent G (sites.forms i) sites.fuel piece lane = false ∧
    (sites.place i n lane).1 = number

/-- The tensors as the waves of one run find them, which start in the environments `env`. The pointer of a tensor
may have moved along its outer dimensions, as in a loop that adds a stride to a pointer. `outer` gives the indices
in these dimensions for each tensor. -/
structure RunLayout (runs : Fin waves → Prop) (env : Fin waves → Env) (G : Graph) (events : List Event)
    (uniforms : Fin waves → Uniform) (tensors : List Tensor) (place : Fin waves → Nat → Fin 64 → Nat × List Nat)
    (atoms : Nat → Word) (outer : Nat → List Nat) (regions : List Region) : Prop where
  uniform : ∀ i, runs i → (uniforms i).Holds atoms G (env i)
  size : regions.map (·.size) = tensors.map (·.size)
  base : ∀ i, runs i → ∀ (n : Nat) (tensor : Tensor) (region : Region), tensors[n]? = some tensor →
    regions[n]? = some region → ∀ pointer ∈ tensor.pointers, ∀ lane,
      (pair (G.value (env i) pointer.1 lane) (G.value (env i) pointer.2 lane)).toNat =
        region.base + offset (region.axes.drop tensor.dims.length) (outer n)
  strides : ∀ (n : Nat) (tensor : Tensor) (region : Region), tensors[n]? = some tensor → regions[n]? = some region →
    tensor.dims.map (fun dim => (dim.stride.value atoms).toNat) =
      (region.axes.take tensor.dims.length).map (·.stride) ∧
    span region.size (region.axes.take tensor.dims.length) ≤ 2 ^ 32
  /-- A lane that stores has an element of the tensor. -/
  inside : ∀ i, runs i → ∀ (n : Nat) (piece : Piece), (globalPieces events)[n]? = some piece →
    ∀ (lane : Fin 64) (tensor : Tensor) (region : Region), tensors[(place i n lane).1]? = some tensor →
    regions[(place i n lane).1]? = some region →
    (laneMask (env i) G piece.maskLow piece.maskHigh)[lane] = true →
    (∃ address, piece.address.byte? (env i) G piece.delta lane = some address) →
    InRange region.axes (indices atoms tensor.dims (place i n lane).2 ++ outer (place i n lane).1)

open Classical in
/-- The global stores of one wave in one run. -/
noncomputable def runStores (runs : Prop) (env : Env) (G : Graph) (events : List Event) : List Stored :=
  if runs then (operations env G events).flatMap fun entry => entriesOf entry.2 .global else []

/-- The global stores of a family of runs, such as the passes of a loop, have one writer and stay inside the tensors.
Two runs that may store to one tensor differ in a coordinate of it. -/
def RunsExpected : Prop :=
  ∀ (Key : Type) (waves : Nat) (runs : Key → Fin waves → Prop) (env : Key → Fin waves → Env) (G : Key → Graph)
    (events : Key → List Event) (sites : Key → Sites waves) (atoms : Key → Nat → Word) (outer : Key → Nat → List Nat)
    (regions : List Region),
  (∀ k i, runs k i → (G k).Wf) →
  (∀ k i, (G k).wides ((sites k).uniforms i) = (sites k).forms i) →
  (∀ k, check (G k) (sites k).uniforms (sites k).forms (sites k).fuel (sites k).tensors (events k)
    (sites k).place = true) →
  (∀ k, RunLayout (runs k) (env k) (G k) (events k) (sites k).uniforms (sites k).tensors (sites k).place (atoms k)
    (outer k) regions) →
  (∀ region ∈ regions, Nested region.size region.axes) →
  (regions.Pairwise fun a b => a.end ≤ b.base ∨ b.end ≤ a.base) →
  (∀ k l number tensor tensor', (sites k).Uses (G k) (events k) number → (sites l).Uses (G l) (events l) number →
    (sites k).tensors[number]? = some tensor → (sites l).tensors[number]? = some tensor' →
    tensor.dims = tensor'.dims ∧
    ((∀ dim ∈ tensor.dims, ∀ atom ∈ dim.group, atoms k atom = atoms l atom) → outer k number = outer l number →
      k = l)) →
  (OneWriter fun w : Key × Fin waves => runStores (runs w.1 w.2) (env w.1 w.2) (G w.1) (events w.1)) ∧
  ∀ k i, ∀ entry ∈ runStores (runs k i) (env k i) (G k) (events k), ∃ region ∈ regions,
    region.base ≤ entry.address ∧ entry.address + entry.size ≤ region.end

/-- The stores of a run, no more and no less: each enabled lane of a piece that has an address stores one element of a tensor.
`place` names the element for the lane, and its indices give the address. -/
def RunElementExpected : Prop :=
  ∀ (waves : Nat) (runs : Fin waves → Prop) (env : Fin waves → Env) (G : Graph) (events : List Event) (sites : Sites waves)
    (atoms : Nat → Word) (outer : Nat → List Nat) (regions : List Region), G.Wf →
  (∀ i, G.wides (sites.uniforms i) = sites.forms i) →
  check G sites.uniforms sites.forms sites.fuel sites.tensors events sites.place = true →
  RunLayout runs env G events sites.uniforms sites.tensors sites.place atoms outer regions →
  ∀ i, runs i → ∀ entry, entry ∈ runStores (runs i) (env i) G events ↔
    ∃ (n : Nat) (piece : Piece) (lane : Fin 64) (tensor : Tensor) (region : Region),
      (globalPieces events)[n]? = some piece ∧ (laneMask (env i) G piece.maskLow piece.maskHigh)[lane] = true ∧
      (piece.address.byte? (env i) G piece.delta lane).isSome = true ∧
      sites.tensors[(sites.place i n lane).1]? = some tensor ∧ regions[(sites.place i n lane).1]? = some region ∧
      let element := indices atoms tensor.dims (sites.place i n lane).2 ++ outer (sites.place i n lane).1
      InRange region.axes element ∧
        entry = ⟨region.base + offset region.axes element, region.size, G.value (env i) piece.data lane⟩

end AMDGPU.Separation
