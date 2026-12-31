/- The wave64 targets from amdgcn-backend (4e522a9), independent of PTX. -/
namespace AMDGPU

inductive Target where
  | gfx950
  | gfx942
  deriving DecidableEq, Repr

def Target.lanes (_ : Target) : Nat := 64

end AMDGPU
