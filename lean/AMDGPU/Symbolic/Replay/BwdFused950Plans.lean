import AMDGPU.Symbolic.Meaning.GradientLoops
import AMDGPU.Symbolic.Replay.BwdFused950Halves

/-!
Where the fused backward kernel of gfx950 keeps its rows, weights and gradients: LDS after each interval, the registers
that a loop starts with, and the matrix products of both loops. Compiled code finds the tiles and the chains, and the
kernel checks them in the modules that use them.
-/

namespace AMDGPU.Symbolic.Replay.Loops950

set_option maxRecDepth 1000000

deriving instance Lean.ToExpr for LdsTile
deriving instance Lean.ToExpr for RunPlan
deriving instance Lean.ToExpr for Product

def positions {α : Type} (tag : Nat) (ids : List α) : List (α × Nat × Nat) :=
  ids.zipIdx.map fun entry => (entry.1, tag, entry.2)

/-! ### Tiles -/

/-- The tile that the waves store in an interval. -/
def tileOf (run : SymPoint × List Event) (tables : List NodeTable) (sources : Supply) (interval tag count : Nat) :
    Except String LdsTile := do
  let G := run.1.regs.graph
  let mut codes : Array (Option Nat) := Array.replicate count none
  let mut writers : Array Nat := Array.replicate count 0
  for (table, wave) in tables.zipIdx do
    for (stored, position) in (storedHalves interval run.2).zipIdx do
      let leaf := G.leaf table sources stored.data stored.half
      for lane in List.range 64 do
        let index := stored.address ((table.number stored.offset).getD 0) lane / 2
        codes := codes.set! index (some (leaf.place wave lane % 65536))
        writers := writers.set! index (wave + 4 * lane + 256 * position)
  let places ← codes.toList.mapM fun code => match code with
    | some code => .ok code
    | none => .error s!"interval {interval} leaves a gap"
  return ⟨interval, ⟨tag, count, places.foldr (fun code rest => 65536 * rest + code) 0⟩,
    writers.foldr (fun entry rest => 0x100000000 * rest + entry) 0⟩

def planOf (run : SymPoint × List Event) (tables : List NodeTable) (held : List (VReg × Nat × Nat))
    (weights : List (Id × Nat × Nat)) (tiles : List (Nat × Nat × Nat)) : Except String RunPlan := do
  let sources : Supply := ⟨[], held, weights⟩
  return ⟨← tiles.mapM fun (interval, tag, count) => tileOf run tables sources interval tag count, held, weights⟩

/-- The rows of keys and values that the first loop keeps in registers, and the rows of queries and their gradients
of the second loop. -/
def heldFirst : List (VReg × Nat × Nat) :=
  positions tagK (List.range' 244 8 ++ List.range' 256 24) ++ positions tagV (List.range' 280 32)
def heldSecond : List (VReg × Nat × Nat) := positions tagQ (List.range' 180 32) ++ positions tagO (List.range' 212 32)

/-- The nodes of the weights and of the gradients, by position. -/
def weightNodes : List Id := [1476, 1478, 1480, 1482, 1552, 1554, 1388, 1390, 1392, 1394, 1396, 1398, 1400, 1402, 1404,
  1406, 1494, 1496, 1528, 1530, 1692, 1694, 1773, 1775, 1498, 1500, 1538, 1540, 1705, 1707, 1780, 1782]
def gradientNodes₁ : List Id :=
    [2088, 2090, 2092, 2094, 2097, 2098, 2101, 2102, 2105, 2106, 2109, 2110, 2128, 2130, 2132,
  2134, 2349, 2350, 2337, 2338, 2341, 2342, 2388, 2390, 2345, 2346, 2392, 2394, 2253, 2254, 2249, 2250]
def gradientNodes₂ : List Id :=
    [1890, 1891, 1894, 1895, 1898, 1899, 1902, 1903, 1906, 1907, 1910, 1911, 1914, 1915, 1918,
  1919, 1922, 1923, 1926, 1927, 1930, 1931, 1934, 1935, 1938, 1939, 1942, 1943, 1946, 1947, 1950, 1951]

evaluate_def enterPlan := planOf enter enterTables [] [] [(0, tagK, 8192), (2, tagV, 8192)]
evaluate_def firstPlan := planOf again₁ again₁Tables heldFirst
    (positions tagP weightNodes ++ positions tagS gradientNodes₁)
  [(1, tagQ, 8192), (3, tagQ, 8192), (5, tagO, 4096), (7, tagO, 4096), (9, tagP, 4096), (11, tagO, 8192),
      (13, tagS, 4096)]
evaluate_def betweenPlan := planOf between betweenTables [] [] [(1, tagQ, 8192), (3, tagO, 8192)]
evaluate_def queriesPlan := planOf queriesOnly queriesOnlyTables [] [] [(1, tagQ, 8192), (3, tagO, 8192)]
evaluate_def secondPlan := planOf again₂ again₂Tables heldSecond (positions tagS gradientNodes₂)
  [(1, tagK, 8192), (3, tagK, 8192), (5, tagV, 8192), (7, tagS, 4096)]

/-! ### Products -/

def stepsOf (G : Graph) : Nat → Id → List FactorIds × Id
  | 0, id => ([], id)
  | fuel + 1, id => match G.get id with
    | some ⟨.mfma _ .m32x32x16 _, [a0, a1, a2, a3, b0, b1, b2, b3, prev]⟩ =>
      let (steps, base) := stepsOf G fuel prev
      (steps ++ [([a0, a1, a2, a3], [b0, b1, b2, b3])], base)
    | _ => ([], id)

def productOf (G : Graph) (first : Id) : Product :=
  ⟨first, (stepsOf G 20 first).1, (List.range 16).map fun r => (stepsOf G 20 (first + r)).2⟩

def productsOf (G : Graph) (firsts : List Id) : Except Unit (List Product) := .ok (firsts.map (productOf G))

-- The scores, the products of `DO` with `V`, and the sums for `DV` and `DK`.
evaluate_def scores₁ := productsOf again₁.1.regs.graph [1050, 1074]
evaluate_def outputs₁ := productsOf again₁.1.regs.graph [1964, 2219]
evaluate_def valueSums := productsOf again₁.1.regs.graph [2713, 2729]
evaluate_def keySums := productsOf again₁.1.regs.graph [2745, 2761]
-- The scores, the products of `V` with `DO`, and the sums for `DQ`.
evaluate_def scores₂ := productsOf again₂.1.regs.graph [832, 860]
evaluate_def outputs₂ := productsOf again₂.1.regs.graph [1758, 1774]
evaluate_def querySums := productsOf again₂.1.regs.graph [2202, 2218]

end AMDGPU.Symbolic.Replay.Loops950
