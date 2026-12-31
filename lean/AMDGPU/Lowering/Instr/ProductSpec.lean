import AMDGPU.Lowering.Instr.LayoutSpec

/-!
`wgmma.mma_async` and `tcgen05.mma` through the matrix core. PTX multiplies one large matrix, spread over a
warpgroup or over tensor memory. An AMD wave multiplies a tile of 16x16 or 32x32 elements. The accumulator is
the union of the tiles, and a larger depth `k` takes one matrix instruction after another.

PTX reads the factors from shared memory by a descriptor. A wave loads them to registers first.
-/

namespace AMDGPU.Lowering.Rows

/-- The output register and lane of element `(r, c)` of a tile. -/
def tileReg (form : MatrixForm) (r : Nat) : Nat := r % 4 + 4 * (r / (4 * (64 / form.side)))
def tileLane (form : MatrixForm) (r c : Nat) : Fin 64 := Fin.ofNat 64 (c + form.side * (r / 4 % (64 / form.side)))

/-- Row `i` of A times column `j` of B in `steps` instructions, each with the next `depth` products. -/
def deepDot (dot : List (Word × Word) → Word → Word) (depth steps : Nat) (left right : Nat → Word)
    (start : Word) : Word :=
  (List.range steps).foldl (fun sum step =>
    dot ((List.range depth).map fun k => (left (depth * step + k), right (depth * step + k))) sum) start

/-- `acc step p q` holds the accumulator registers of tile `(p, q)` before instruction `step`. Then after
`steps` instructions each element of `D = C + A B` is in one register and lane of one tile. The precision and
the order of the sum in one instruction are those of the matrix core (`AlignedMatrix`). The same holds for all
rows and columns, so `64 x N x K` takes `64 / side * (N / side) * (K / depth)` instructions. -/
def TiledProductExpected : Prop :=
  ∀ (form : MatrixForm) (dot : List (Word × Word) → Word → Word) (steps : Nat) (A B C : Nat → Nat → Word)
    (a b acc : Nat → Nat → Nat → Nat → Lanes Word),
    (∀ step < steps, ∀ p q : Nat, ∀ line < form.side, ∀ k < form.depth,
      form.factor (a step p q) line k = A (form.side * p + line) (form.depth * step + k) ∧
        form.factor (b step p q) line k = B (form.depth * step + k) (form.side * q + line)) →
    (∀ p q : Nat, ∀ r < form.side, ∀ c < form.side,
      (acc 0 p q (tileReg form r))[tileLane form r c] = C (form.side * p + r) (form.side * q + c)) →
    (∀ step < steps, ∀ p q reg : Nat, reg < form.outputRegs →
      acc (step + 1) p q reg = form.result dot (a step p q) (b step p q) (acc step p q) reg) →
    ∀ i j : Nat,
      (acc steps (i / form.side) (j / form.side) (tileReg form (i % form.side)))[
          tileLane form (i % form.side) (j % form.side)] =
        deepDot dot form.depth steps (A i) (B · j) (C i j)

/-- Every register and lane of the accumulator is one element of the tile. -/
def TileLayoutExpected : Prop :=
  ∀ (form : MatrixForm) (reg : Nat) (lane : Fin 64), reg < form.outputRegs →
    ∃! at_ : Fin form.side × Fin form.side, tileReg form at_.1 = reg ∧ tileLane form at_.1 at_.2 = lane

/-- The offset of word `word` in part `part` of a line. The instruction takes the words of a part one after
another, except in the deep products of 8-bit formats: there the first four words of all parts come before the
last four (section 7.1.5.1 of the CDNA4 manual). -/
def factorOffset (form : MatrixForm) (part word : Nat) : Nat :=
  match form.format, form.deep with
  | .fp8 .., true => 16 * (word / 4 * (64 / form.side) + part) + 4 * (word % 4)
  | _, _ => part * (4 * form.inputRegs) + 4 * word

/-- Loading the factors. `line` has its elements for `k = 0, 1, …` one after another in memory from address
`rows line`. Lane `line + side * part` loads the words of part `part`. Then the instruction sees element `k` of
the line, byte by byte, for every format. -/
def FactorLoadExpected : Prop :=
  ∀ (form : MatrixForm) (regs : Nat → Lanes Word) (rows : Nat → Nat) (memory : Memory),
    (∀ lane : Fin 64, ∀ word < form.inputRegs, ∀ byte < 4,
      wordByte (regs word)[lane] byte = memory (rows (lane.val % form.side) +
        factorOffset form (lane.val / form.side) word + byte)) →
    ∀ line < form.side, ∀ k < form.depth, ∀ byte < form.itemBits / 8,
      wordByte (form.factor regs line k) byte = memory (rows line + k * (form.itemBits / 8) + byte)

end AMDGPU.Lowering.Rows
