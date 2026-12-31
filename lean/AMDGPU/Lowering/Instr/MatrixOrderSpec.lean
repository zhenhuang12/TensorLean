import AMDGPU.Lowering.Instr.AmongSpec
import AMDGPU.Lowering.Instr.StraightSpec

/-!
`wgmma.fence`, `wgmma.commit_group` and `wgmma.wait_group n`. In PTX a product is performed at some time after its issue. The
accumulators and the registers of the first factor are pending until a wait covers the group. An AMDGPU matrix
instruction reads its registers and writes its result in the step that issues it, and no counter counts it. So the three
instructions have no code. The wait cycles between a matrix instruction and the reader of its result are those of
`PaddedSpacedExpected`.
-/

namespace AMDGPU.Lowering.Rows

variable {Group : Type} [DecidableEq Group] {waves : Nat}

/-- `v_mfma_*`, also with block scales. -/
inductive _root_.AMDGPU.Instr.Product : Instr → Prop where
  | dot (target shape dst a b c) : Product (.mfma target shape dst a b c)
  | matrix (target form dst a b c) : Product (.matrix target form dst a b c)
  | scaled (target form dst a b c scaleA scaleB) : Product (.matrixScaled target form dst a b c scaleA scaleB)

/-- The product in the issue order of PTX: the registers `r'` after the instructions from the registers `r` before them. A
fence, a commit or a wait may stand between any two of them. -/
inductive ProductsRun (program : Program) (g : Group) (i : Fin waves) (start : Machine Group waves) :
    List Instr → Machine Group waves → Prop where
  | start : ProductsRun program g i start [] start
  | issue {done m instr size writes} (before : ProductsRun program g i start done m) (product : instr.Product)
      (running : (m.wave g i).status = .running) (fetch : program (m.wave g i).pc = some (instr, size))
      (effect : instr.effect (m.wave g i).regs ((m.wave g i).pc + size) = .regs writes ((m.wave g i).pc + size)) :
      ProductsRun program g i start (done ++ [instr])
        (m.setWave g i { m.wave g i with regs := (m.wave g i).regs.setAll writes, pc := (m.wave g i).pc + size })
  | other {done m m'} (before : ProductsRun program g i start done m) (step : m.Step program m') (wave : m'.wave g i = m.wave g i) :
      ProductsRun program g i start done m'

/-- With every lane active, a product has one effect, on registers. The wave can issue it whatever is outstanding, the step
leaves nothing outstanding that was not before, and it is the only way for the wave to go on. After any number of products, with any
steps of others in between, the registers are those of all products in the order of issue. So whenever PTX has passed
`wait_group n`, for any `n`, the results of every group are there. -/
def MatrixOrderExpected (Group : Type) [DecidableEq Group] (waves : Nat) : Prop :=
  (∀ (instr : Instr) (r : Regs) (next : Nat), instr.Product → r.full = true → ∃ writes, instr.effect r next = .regs writes next) ∧
  (∀ (program : Program) (g : Group) (i : Fin waves) (m : Machine Group waves) (instr : Instr) (size : Nat) (writes : List RegWrite),
    instr.Product → (m.wave g i).status = .running → program (m.wave g i).pc = some (instr, size) →
    instr.effect (m.wave g i).regs ((m.wave g i).pc + size) = .regs writes ((m.wave g i).pc + size) →
    ∀ w, Machine.Issue program (m.wave g i) w ↔
      w = { m.wave g i with regs := (m.wave g i).regs.setAll writes, pc := (m.wave g i).pc + size }) ∧
  ∀ (program : Program) (g : Group) (i : Fin waves) (start m : Machine Group waves) (done : List Instr),
    ProductsRun program g i start done m →
      Run done (start.wave g i).regs (m.wave g i).regs ∧ (m.wave g i).outstanding = (start.wave g i).outstanding ∧ start.Reachable program m

end AMDGPU.Lowering.Rows
