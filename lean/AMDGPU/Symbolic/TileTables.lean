import AMDGPU.Symbolic.LdsTables

/-!
How Triton lays out tiles of 128 columns in the LDS of a workgroup of 4 waves with 64 lanes, as tables for
`LdsTables`. A row of 16-bit numbers has 256 bytes. Its blocks are permuted by the row's number, 16 bytes at a
time when 8 numbers are stored or read at once and 8 bytes at a time for the tiles that are read transposed.
Every formula is compared with the run by `LdsTables.check`.
-/

namespace AMDGPU.Symbolic.Tiles

/-- Byte address of a block of 16 bytes. -/
def swizzled (row block : Nat) : Nat := 256 * row + 16 * (block ^^^ (row % 16))

/-- Byte address of a block of 8 bytes. -/
def swizzled8 (row block : Nat) : Nat := 256 * row + 8 * (block ^^^ (row % 16))

/-- Read `step` of 16 bytes by the lane of row `32 * wave + lane % 32`. -/
def readPlace (step wave lane : Nat) : Nat := swizzled (32 * wave + lane % 32) (2 * step + lane / 32)

def nth (list : List Nat) (k : Nat) : Nat := list.getD k 0

/-- The nodes of the addresses that the blocks of keys use. -/
structure BlockNodes where
  /-- Where the two halves of 16 bytes of a tile that is read transposed are stored. -/
  halves : Id × Id
  /-- The reads of rows 0 to 31 by every wave. -/
  common : List Id
  /-- The transposed reads. -/
  transposed : Id

/-- The nodes of the LDS addresses of a kernel. -/
structure Nodes where
  /-- Where 16 bytes of 16 rows are stored. -/
  rows : Id
  /-- Where the two halves of 16 bytes of a tile that is read transposed are stored. -/
  halves : Id × Id
  /-- The reads of the rows that belong to a wave, 8 steps of 16 bytes. -/
  own : List Id
  /-- The reads of rows 0 to 31 by every wave. -/
  common : List Id
  /-- The transposed reads. -/
  transposed : Id
  /-- Where one number for each row is stored and read. -/
  sums : Id × Id
  /-- The addresses of the blocks that compute them again. -/
  again : List BlockNodes := []

/-- The addresses of the blocks, those of the first block first. -/
def Nodes.groups (nodes : Nodes) : List BlockNodes := ⟨nodes.halves, nodes.common, nodes.transposed⟩ :: nodes.again

def Nodes.group (nodes : Nodes) (k : Nat) : BlockNodes := nodes.groups.getD k ⟨nodes.halves, nodes.common, nodes.transposed⟩

/-- What an interval stores. A load of 16 rows fills 4 consecutive nodes, of which the first is given. `group` says
which addresses of `Nodes.groups` the values are stored at. -/
inductive Exchange where
  | rows (loads : List Id)
  | values (loads : List Id) (group : Nat := 0)
  | sums (id : Id)

def BlockNodes.places (nodes : BlockNodes) : Places :=
  (nodes.halves.1, fun wave lane => swizzled8 (4 * wave + lane / 16) (2 * (lane % 16))) ::
    (nodes.halves.2, fun wave lane => swizzled8 (4 * wave + lane / 16) (2 * (lane % 16) + 1)) ::
    (nodes.transposed, fun _ lane =>
      swizzled8 (lane % 16 / 4 + 4 * (lane / 32)) (lane % 4 + 4 * (lane / 16 % 2))) ::
    nodes.common.zipIdx.map fun entry => (entry.1, fun _ => readPlace entry.2 0)

def places (nodes : Nodes) : Places :=
  (nodes.rows, fun wave lane => swizzled (4 * wave + lane / 16) (lane % 16)) ::
    (nodes.sums.1, fun wave lane => 128 * wave + 4 * (lane % 32)) ::
    (nodes.sums.2, fun wave lane => 256 * (wave % 2) + 4 * lane) ::
    (nodes.own.zipIdx.map (fun entry => (entry.1, readPlace entry.2)) ++ nodes.groups.flatMap BlockNodes.places)

theorem Nodes.group_mem (nodes : Nodes) (k : Nat) : nodes.group k ∈ nodes.groups := by
  unfold Nodes.group
  rw [List.getD_eq_getElem?_getD]
  cases found : nodes.groups[k]? with
  | none => exact List.mem_cons_self
  | some group => exact List.mem_of_getElem? found

theorem group_places (nodes : Nodes) (k : Nat) {entry : Id × (Nat → Nat → Nat)} (member : entry ∈ (nodes.group k).places) :
    entry ∈ places nodes :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨_, nodes.group_mem k, member⟩))))

/-- The store of a word. -/
def site (nodes : Nodes) (exchange : Exchange) (word : Nat) : Site :=
  let row := word / 64
  match exchange with
  | .rows loads =>
    let block := (word / 4 % 16) ^^^ (row % 16)
    ⟨row % 16 / 4, 16 * (row % 4) + block, nodes.rows, 4096 * (row / 16) + 4 * (word % 4),
      nth loads (row / 16) + word % 4⟩
  | .values loads group =>
    let halves := (nodes.group group).halves
    let block := (word / 2 % 32) ^^^ (row % 16)
    ⟨row % 16 / 4, 16 * (row % 4) + block / 2, if (block % 2).beq 0 then halves.1 else halves.2,
      4096 * (row / 16) + 4 * (word % 2), nth loads (row / 16) + 2 * (block % 2) + word % 2⟩
  | .sums id => ⟨word / 32, word % 32, nodes.sums.1, 0, id⟩

/-- The number of words that an interval stores. -/
def Exchange.words : Exchange → Nat
  | .rows loads | .values loads _ => 1024 * loads.length
  | .sums _ => 128

/-- Lanes `l` and `l + 32` store the same word of the sums. The lower one is named. -/
def Exchange.canon : Exchange → Nat → Nat
  | .sums _, lane => lane % 32
  | _, lane => lane

def exchangeIn (exchanges : List (Nat × Exchange)) (interval : Nat) : Exchange :=
  match exchanges.find? fun entry => entry.1.beq interval with
  | some entry => entry.2
  | none => .rows []

/-- The tables of a kernel, given which interval stores what. -/
def tables (known : Nat → Known) (nodes : Nodes) (exchanges : List (Nat × Exchange)) : LdsTables where
  known
  places := places nodes
  storing := exchanges.map Prod.fst
  words interval := (exchangeIn exchanges interval).words
  writer interval := site nodes (exchangeIn exchanges interval)
  canon interval := (exchangeIn exchanges interval).canon

end AMDGPU.Symbolic.Tiles
