import AMDGPU.Symbolic.LdsTables

/-!
LDS tables in which every address is an exclusive or of constants, one for each set bit of the wave and lane
number. Triton permutes the blocks of a tile by the row's number, so its addresses have this form on both
targets, whatever the width of the loads and stores is. The storing lane of a word is the inverse map, which has
the same form. `LdsTables.check` compares all of it with the run.
-/

namespace AMDGPU.Symbolic

/-- `base`, exclusive or `masks[k]` for every set bit `k` of the argument. -/
structure XorMap where
  base : Nat
  masks : List Nat

namespace XorMap

def sum : List Nat → Nat → Nat
  | [], _ => 0
  | mask :: rest, x => bif (x % 2).beq 0 then sum rest (x / 2) else mask ^^^ sum rest (x / 2)

def at_ (map : XorMap) (x : Nat) : Nat := map.base ^^^ sum map.masks x

end XorMap

/-- What an interval stores in the first `words` words. `sites` maps a word to the lane, plus 64 times the wave,
plus 256 times the slot. A slot names the address node, the displacement and the stored node. Lanes that are
equal modulo `lanes` store the same word. -/
structure XorStores where
  words : Nat
  sites : XorMap
  slots : List (Id × Nat × Id)
  lanes : Nat := 64

def XorStores.site (stores : XorStores) (word : Nat) : Site :=
  let place := stores.sites.at_ word
  let slot := stores.slots.getD (place / 256) (0, 0, 0)
  ⟨place / 64 % 4, place % 64, slot.1, slot.2.1, slot.2.2⟩

/-- A wave knows the numbers of its work-items and nothing about the launch. -/
def Known.items (wave : Nat) : Known where
  sgpr _ := none
  item := 64 * wave
  argument _ := none
  product _ _ := none

/-- The tables of a run, given the address nodes and which interval stores what. -/
def xorTables (places : List (Id × XorMap)) (storing : List (Nat × XorStores))
    (swapped : List Nat := []) (numbers links : List Id := []) : LdsTables where
  known := .items
  places := places.map fun entry => (entry.1, fun wave lane => entry.2.at_ (64 * wave + lane))
  storing := storing.map Prod.fst
  words interval := (storesIn interval).words
  writer interval := (storesIn interval).site
  canon interval lane := lane % (storesIn interval).lanes
  swapped
  numbers
  links
where
  storesIn (interval : Nat) : XorStores :=
    match storing.find? fun entry => entry.1.beq interval with
    | some entry => entry.2
    | none => ⟨0, ⟨0, []⟩, [], 64⟩

end AMDGPU.Symbolic
