import AMDGPU.AITER.BwdPreprocessAddresses

/-!
Whether the global accesses of a compiled `_bwd_preprocess` are those of the source, in parts that the
kernel evaluates one at a time. A part is one wave: `waveCover` compares the guard and the offset of
every access, for all lanes at once, with `off_o`, `off_do`, `off_delta` and `mask_m` of
`bwd.py:2794-2848`, and returns which elements the wave loads and which entries of `Delta` it stores.
`joinAll` joins the waves, and `Cover.full` asks for every element and for each entry once.

`BwdPreprocessCoverSound` states what follows for a launch.
-/

namespace AMDGPU.AITER.BwdPreprocess.Addresses

open Symbolic Symbolic.Checked

/-- What accesses reach, as bit masks: bit `headDim * m + d` of `out` and `dOut` for a loaded element
`d` of row `m`, and bit `m` of `delta` for a stored entry. -/
structure Cover where
  out : Nat := 0
  dOut : Nat := 0
  delta : Nat := 0
  deriving DecidableEq, Repr

/-- Both together, if no entry of `Delta` is stored by both. -/
def Cover.join (x y : Cover) : Option Cover :=
  bif (x.delta &&& y.delta).beq 0 then
    some ⟨x.out ||| y.out, x.dOut ||| y.dOut, x.delta ||| y.delta⟩
  else none

def joinAll : List Cover → Option Cover
  | [] => some {}
  | cover :: rest => (joinAll rest).bind cover.join

namespace Shape

variable (s : Shape)

/-- The atom for the product of two atoms. -/
def pairAtom (a b : Nat) : Nat := 1000 + 200 * min a b + max a b

/-- A number in every lane. -/
def each (value : Nat) : Nat := value % 2 ^ 32 * Lanes.ones

def twice (packed : Nat) : Nat := Lanes.add packed packed

/-- `offs_m[row]` with a row number for each lane. -/
def wideRow (m : Nat) : Wide := ⟨m, [(group 0, each s.preBlock)]⟩

/-- The number of rows of the sequence. -/
def wideCount : Wide :=
  if s.varlen then ⟨0, [(qStart, Lanes.full), (qEnd, Lanes.ones)]⟩
  else if s.oneLongest then ⟨Lanes.ones, []⟩ else ⟨0, [(s.longest, Lanes.ones)]⟩

/-- Byte offset of element `d` of row `m`. The strides are three arguments from `first` on. -/
def wideInput (first m d : Nat) : Wide :=
  let rest := [(pairAtom (group 1) first, each 2), (pairAtom (group 2) (first + 1), each 2),
    (pairAtom (group 0) (first + 2), each (2 * s.preBlock))]
  ⟨twice d, (first + 2, twice m) ::
    if s.varlen then rest ++ [(pairAtom qStart (first + 2), each 2)] else rest⟩

/-- Byte offset of the entry of row `m`. -/
def wideDelta (m : Nat) : Wide :=
  let batch := (if s.oneB then group 1 else pairAtom (group 1) 12, each 4)
  let head := (if s.oneH then group 2 else pairAtom (group 2) s.afterB, each 4)
  let rest := [batch, head, (group 0, each (4 * s.preBlock))]
  ⟨twice (twice m), if s.varlen then rest ++ [(qStart, each 4)] else rest⟩

/-- Whether the guard is `x * PRE_BLOCK < 0` for rows behind the first one of their workgroup. It is what remains
of `x * PRE_BLOCK + m < 1` if the sequences have length 1. Neither ever holds. -/
def beyondOne (on : Nat) (row count : Wide) (m : Nat) : Bool :=
  (s.oneLongest && !s.varlen) && (Wide.agree on count ⟨0, []⟩ && (Wide.agree on row (s.wideRow 0) &&
    (List.range 64).all fun lane => (Lanes.lane on lane).beq 0 || !(Lanes.lane m lane).beq 0))

/-- Whether a guard holds where row `m` is active, and the offset is outside the buffer elsewhere. With
`blocks` the guard may compare another row of the same 16. -/
def guarded (masked : WideMasked) (m : Nat) : Bool :=
  (match Lanes.uniform? masked.outside with
    | some outside => records.ble outside
    | none => false) &&
  match masked.guard.test with
  | none => masked.guard.on.beq 0
  | some (row, count) =>
    let block := each (if s.blocks then 4 else 0)
    (Wide.agree masked.guard.on count s.wideCount &&
      Wide.agree masked.guard.on row (s.wideRow row.constant) &&
      ((Lanes.shr row.constant block ^^^ Lanes.shr m block) &&& Wide.chosen masked.guard.on).beq 0) ||
      s.beyondOne masked.guard.on row count m

/-- The row and the first element of an input that each lane loads from. -/
def wideInputPlace (first : Nat) (masked : WideMasked) : Option (Nat × Nat) :=
  let coefficient := ((masked.offset.terms.find? (·.1.beq (first + 2))).map (·.2)).getD 0
  force (Lanes.shr coefficient Lanes.ones) fun m =>
    force (Lanes.shr masked.offset.constant Lanes.ones) fun d =>
      bif s.guarded masked m && Wide.agree masked.guard.on masked.offset (s.wideInput first m d) then
        some (m, d) else none

/-- The row whose `Delta` entry each lane stores. -/
def wideDeltaPlace (masked : WideMasked) : Option Nat :=
  force (Lanes.shr masked.offset.constant (each 2)) fun m =>
    bif s.guarded masked m && Wide.agree masked.guard.on masked.offset (s.wideDelta m) then some m
    else none

/-- The elements that a load of `size` bytes reads from element `d` of row `m` on. -/
def elements (size m d : Nat) : Nat := (2 ^ (size / 2) - 1) <<< (s.headDim * m + d)

/-- The elements of the row that a lane loads at the byte distances `deltas`, each aligned to its size. -/
def laneCover (size m d : Nat) : List Nat → Option Nat
  | [] => some 0
  | extra :: rest =>
    bif (extra % 2).beq 0 && ((size % 2).beq 0 && (((2 * d + extra) % size).beq 0 &&
        (2 * d + extra + size).ble (2 * s.headDim))) then
      (laneCover size m d rest).map (s.elements size m (d + extra / 2) ||| ·) else none

/-- The elements that the lanes from `lane` on load. -/
def loadCover (on m d : Nat) (deltas : List Nat) (size : Nat) : List Nat → Option Nat
  | [] => some 0
  | lane :: rest =>
    (loadCover on m d deltas size rest).bind fun cover =>
      bif (Lanes.lane on lane).beq 0 then some cover
      else force (Lanes.lane m lane) fun row => force (Lanes.lane d lane) fun element =>
        bif row.blt s.preBlock then (s.laneCover size row element deltas).map (· ||| cover) else none

/-- The entries that the lanes from `lane` on store, if they are different. -/
def storeCover (on m : Nat) : List Nat → Option Nat
  | [] => some 0
  | lane :: rest =>
    (storeCover on m rest).bind fun cover =>
      bif (Lanes.lane on lane).beq 0 then some cover
      else force (Lanes.lane m lane) fun row =>
        bif row.blt s.preBlock && !cover.testBit row then some (2 ^ row ||| cover) else none

/-- The first stride argument of the input whose pointer is argument `pointer`. -/
def strides (pointer : Nat) : Nat := if pointer = 0 then 6 else 9

/-- What a load from a raw buffer reaches: elements of `out` or `d_out`. -/
def inputCover (G : Graph) (log : Log (Option Wide)) (low high offset records' : Id) (deltas : List Nat)
    (size : Nat) : Option Cover :=
  bif G.const? records' == some records then
    match s.pointer G low high with
    | some 0 => (cover 6).map fun cover => { out := cover }
    | some 2 => (cover 9).map fun cover => { dOut := cover }
    | _ => none
  else none
where
  cover (first : Nat) : Option Nat :=
    (G.wideMasked log guardDepth offset).bind fun masked => (s.wideInputPlace first masked).bind fun place =>
      s.loadCover masked.guard.on place.1 place.2 deltas size (List.range 64)

/-- What an event reaches, or `none` if it is no access of the source. -/
def eventCover (G : Graph) (log : Log (Option Wide)) : Event → Option Cover
  | .access _ (.vload _ _ _ (.lds _) _) | .access _ (.store _ _ (.lds _) _ _) | .check _
  | .access _ (.sload ..) => some {}
  | .access _ (.vload _ _ _ (.buffer low high offset records') deltas) =>
    s.inputCover G log low high offset records' deltas 4
  | .access _ (.nload _ _ _ _ (.buffer low high offset records') delta _) =>
    s.inputCover G log low high offset records' [delta] 2
  | .access _ (.store _ _ (.buffer low high offset records') [(0, _)]) =>
    bif G.const? records' == some records && s.pointer G low high == some 4 then
      (G.wideMasked log guardDepth offset).bind fun masked => (s.wideDeltaPlace masked).bind fun m =>
        (s.storeCover masked.guard.on m (List.range 64)).map fun cover => { delta := cover }
    else none
  | _ => none

def eventsCover (G : Graph) (log : Log (Option Wide)) : List Event → Option Cover
  | [] => some {}
  | event :: rest => (eventsCover G log rest).bind fun rest => (s.eventCover G log event).bind (·.join rest)

/-- What a wave of the program reaches. -/
def waveCover (G : Graph) (events : List Event) (wave : Nat) : Option Cover :=
  s.eventsCover G (G.wides (s.uniform G wave)) events

/-- Whether everything is reached. -/
def full (cover : Cover) : Bool :=
  cover.out.beq (2 ^ (s.preBlock * s.headDim) - 1) && (cover.dOut.beq (2 ^ (s.preBlock * s.headDim) - 1) &&
    cover.delta.beq (2 ^ s.preBlock - 1))

/-- The waves together. -/
def covers (G : Graph) (events : List Event) : Bool :=
  (s.preloaded.ble 16 && Checked.ordered G) &&
    match ((List.range s.waves).mapM (s.waveCover G events)).bind joinAll with
    | some cover => s.full cover
    | none => false

end Shape

end AMDGPU.AITER.BwdPreprocess.Addresses
