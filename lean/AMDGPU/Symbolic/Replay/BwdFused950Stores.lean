import AMDGPU.Symbolic.Replay.BwdFused950Tables

/-!
The gradients that each way through the fused backward kernel of gfx950 stores: every sum goes to its row and column.
-/

namespace AMDGPU.Symbolic.Replay.Loops950

set_option maxRecDepth 1000000

/-- The registers of the sums for a gradient, by the half of the columns. -/
def queryRegisters : List VReg := [0, 16]
def keyRegisters : List VReg := [18, 2]
def valueRegisters : List VReg := [34, 50]

def storesAt (run : SymPoint × List Event) (tables : List NodeTable) (sites : List (List ElementSite))
    (tensor : RowTensor)
    (scale : Option SReg) (source : Graph → Nat → Id → Bool) (wave : Fin 4) : Bool :=
  run.1.regs.graph.stores (tableAt tables wave) (sites.getD wave []) tensor wave scale (source run.1.regs.graph)

theorem between_values : ∀ wave : Fin 4, storesAt between betweenTables betweenSites (rowsOf 142 163 180) none
    (·.isSum valueRegisters) wave = true :=
  every_wave (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem between_keys : ∀ wave : Fin 4, storesAt between betweenTables betweenSites (rowsOf 14 160 180) (some 8)
    (·.isSum keyRegisters) wave = true :=
  every_wave (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem keysOnly_values : ∀ wave : Fin 4, storesAt keysOnly keysOnlyTables keysOnlySites (rowsOf 142 163 180) none
    (·.isSum valueRegisters) wave = true :=
  every_wave (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem keysOnly_keys : ∀ wave : Fin 4, storesAt keysOnly keysOnlyTables keysOnlySites (rowsOf 14 160 180) (some 8)
    (·.isSum keyRegisters) wave = true :=
  every_wave (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem leave_queries : ∀ wave : Fin 4, storesAt leave leaveTables leaveSites (rowsOf 12 157 179) (some 8)
    (·.isSum queryRegisters) wave = true :=
  every_wave (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem noQueries_values : ∀ wave : Fin 4, storesAt noQueries noQueriesTables noQueriesSites (rowsOf 142 163 180) none
    Graph.isZero wave = true :=
  every_wave (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem noQueries_keys : ∀ wave : Fin 4, storesAt noQueries noQueriesTables noQueriesSites (rowsOf 14 160 180)
    (some 8) Graph.isZero wave = true :=
  every_wave (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem noKeys_queries : ∀ wave : Fin 4, storesAt noKeys noKeysTables noKeysSites (rowsOf 12 157 179) (some 8)
    Graph.isZero wave = true :=
  every_wave (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

end AMDGPU.Symbolic.Replay.Loops950
