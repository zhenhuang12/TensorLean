import AMDGPU.Symbolic.Elements

/-!
The tensors of the fused backward kernels, and the forms of the registers at the ends of a run. The captured objects
of gfx950 and gfx942 have the same arguments, so both replays use these definitions.
-/

namespace AMDGPU.Symbolic.Replay.BwdFused

deriving instance Lean.ToExpr for Wide
deriving instance Lean.ToExpr for Heads

/-- A tensor of `bf16` with rows of 128. -/
def rowsOf (low batch rows : Nat) : RowTensor :=
  ⟨low, low + 1, batch, batch + 1, some (batch + 2), rows, 2, 256⟩

/-- A tensor of `f32` with one element for each query. -/
def perQuery (low batch : Nat) : RowTensor := ⟨low, low + 1, batch, batch + 1, none, 179, 4, 4⟩

/-- The tensors `Q`, `K`, `V`, `DO`, `DQ`, `DK`, `DV`, `M` and `Delta`. Atom 18 is the batch and atom 242 the head.
Atoms 179 and 180 are the numbers of queries and keys. -/
def setting : Setting where
  coordinates := { batch := 18, head := 242 }
  tensors := [rowsOf 2 148 179, rowsOf 4 151 180, rowsOf 6 154 180, rowsOf 10 170 179, rowsOf 12 157 179,
    rowsOf 14 160 180, rowsOf 142 163 180, perQuery 144 166, perQuery 146 168]
  short := [3, 5, 7, 11, 13, 15, 143, 145, 147]
  arguments := 232

/-- The registers whose forms a table has: the scalar ones, the first `registers` vector ones, where 256 is `a0`, and lanes
of `v255`, in which the compiler saves scalars. -/
def probes (registers : Nat) : List Nat × List Nat × List (Nat × Fin 64) :=
  (List.range 128, List.range registers, (List.finRange 16).map fun lane => (255, lane.castLE (by decide)))

def endForms (registers : Nat) (heads : Heads) (names : List (Id × Nat)) (run : SymPoint × List Event) : Heads :=
  heads.ends ⟨names, setting.short⟩ run.1.regs (probes registers)

def loopForms (registers pass : Nat) (first : Heads) (again : SymPoint × List Event) : Except Unit Heads :=
  .ok ((first.along pass (endForms registers first [] again)).stable ⟨[], setting.short⟩ pass again.1.regs 4)

/-- The registers of wave `wave` at the entry point. -/
def atLaunch (wave : Nat) : Heads := .launch (64 * wave)

end AMDGPU.Symbolic.Replay.BwdFused
