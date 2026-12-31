import AMDGPU.Lowering.Instr.HalfOrderSpec
import AMDGPU.Lowering.Instr.WarpProductSpec

/-!
`mma.sync` with binary16 accumulators. PTX keeps the elements `2 * j` and `2 * j + 1` of a lane in the halves of its
register `j`. The code widens them, which is exact, runs the row with binary32 accumulators, and rounds each result once.
-/

namespace AMDGPU.Lowering.Rows

/-- `c` and `dst` name two registers each, in place of those of `row`. The code uses six more VGPRs from `w`. -/
structure WarpProductHalf where
  row : WarpProduct
  c : Nat → Nat
  dst : Nat → Nat
  w : Nat

namespace WarpProductHalf

variable (p : WarpProductHalf)

/-- The row with its accumulator in the registers from `w`. -/
def wide : WarpProduct := { p.row with c := (p.w + ·), dst := (p.w + ·) }

def widen : List Instr :=
  (List.range 4).flatMap fun item => widenHalf p.row.target .f16 (p.w + item) (.vgpr (p.c (item / 2))) (item % 2 == 1)

def narrow (reg : Nat) : List Instr :=
  packHalf p.row.target (p.dst reg) (p.w + 4) (.vgpr (p.w + (2 * reg + 1))) (.vgpr (p.w + 2 * reg))

def code : List Instr := p.widen ++ (p.wide.code ++ (p.narrow 0 ++ p.narrow 1))

structure Apart : Prop where
  wide : p.wide.Apart
  a : ∀ k < 4, p.row.a k < p.w ∨ p.w + 6 ≤ p.row.a k
  b : ∀ k < 4, p.row.b k < p.w ∨ p.w + 6 ≤ p.row.b k
  c : ∀ k < 2, p.c k < p.w ∨ p.w + 6 ≤ p.c k
  result : ∀ k < 2, (p.dst k < p.w ∨ p.w + 6 ≤ p.dst k) ∧ (p.dst k < p.row.v ∨ p.row.v + 16 ≤ p.dst k)
  dst : p.dst 0 ≠ p.dst 1

end WarpProductHalf

/-- PTX needs all lanes of the warp. `C` holds the accumulator in binary32, exactly. -/
def WarpProductHalfExpected : Prop :=
  ∀ (p : WarpProductHalf) (r : Regs), p.Apart →
    ∃ r', Run p.code r r' ∧
      (∀ lane : Fin 64, let warp := lane.val / 32
        (∀ l < 32, r.exec[WarpProduct.laneOf warp l] = true) → ∃ C : Nat → Nat → Word,
          (∀ l < 32, ∀ item < 4, F32.decode (C (WarpMma.atC l item).1 (WarpMma.atC l item).2) =
            F16.decode (half (r.vgpr (p.c (item / 2)))[WarpProduct.laneOf warp l] (item % 2 == 1))) ∧
          ∀ A B : Nat → Nat → Word,
            (∀ l < 32, ∀ item < p.row.shape.itemsA, A (p.row.shape.atA l item).1 (p.row.shape.atA l item).2 =
              p.row.item r p.row.a (WarpProduct.laneOf warp l) item) →
            (∀ row k, p.row.shape.depth ≤ k → A row k = 0) →
            (∀ l < 32, ∀ item < p.row.shape.itemsB, B (p.row.shape.atB l item).1 (p.row.shape.atB l item).2 =
              p.row.item r p.row.b (WarpProduct.laneOf warp l) item) →
            (∀ k column, p.row.shape.depth ≤ k → B k column = 0) →
            ∀ item < 4, F16.decode (half (r'.vgpr (p.dst (item / 2)))[lane] (item % 2 == 1)) =
              let place := WarpMma.atC (lane.val % 32) item
              F16.roundValue (F32.decode
                (deepDot p.row.dot p.row.form.depth p.row.steps (A place.1) (B · place.2) (C place.1 place.2)))) ∧
      (∀ lane : Fin 64, r.exec[lane] = false → ∀ reg < 2, (r'.vgpr (p.dst reg))[lane] = (r.vgpr (p.dst reg))[lane]) ∧
      r'.exec = r.exec ∧
      Keeps r r' ((List.range 16).map (p.row.v + ·) ++ ((List.range 6).map (p.w + ·) ++ (List.range 2).map p.dst))
        [p.row.s, p.row.s + 2, p.row.s + 3, execReg, execReg + 1]

end AMDGPU.Lowering.Rows
