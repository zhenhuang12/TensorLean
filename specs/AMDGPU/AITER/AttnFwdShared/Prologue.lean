import AMDGPU.Frontend.DecodeMode
import AMDGPU.Symbolic.Evaluate
import AMDGPU.Symbolic.MetaTheory.StoredRuns

/-!
The first 64 words of `.text`, which all builds share. On firmware without preloading they load the arguments
that preloading firmware has put in registers 2 to 15, and then branch to word 64. All builds start in
`Mode.standard`.
-/

namespace AMDGPU.AITER.AttnFwdShared

open Symbolic

set_option maxRecDepth 1000000

def prologueWords : List Nat :=
  [0xc0060080, 0x0, 0xc00e0100, 0x8, 0xc00a0300, 0x28, 0xbf8cc07f, 0xbf820038] ++ List.replicate 56 0xbf800000

evaluate_def prologueCode := (Decode.codeInMode .gfx950 .standard prologueWords).map Code.ofEntries

evaluate_def prologue := run prologueCode [64] 100 [] { regs := .launch [], pc := 0 }

/-- `EXEC` enables every lane, because a workgroup has 4 full waves. -/
def known : List (SReg × Word) := [(126, 0xffffffff), (127, 0xffffffff)]

end AMDGPU.AITER.AttnFwdShared
