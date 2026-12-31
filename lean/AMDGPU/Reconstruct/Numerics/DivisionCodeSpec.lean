import AMDGPU.Reconstruct.Numerics.DivisionSpec
import AMDGPU.Reconstruct.Numerics.BwdPreprocessDotSpec

/-!
The reciprocal in AITER's gfx950 `attn_fwd` (code object capture `89051081…`), code offsets `0x3520`
to `0x356C`, decoded from its words. Three scalar instructions that belong to other computations are
scheduled between.
-/

namespace AMDGPU.Reconstruct.Numerics.AttnReciprocal

def words : List Nat := [
  0xD1E00042, 0x03CA0100, 0x7E864542, 0xD1E06A44, 0x03CA00F2, 0xB0000080, 0xBF8CC07F, 0x92011307,
  0xD1CB0045, 0x23CA8742, 0x76868745, 0x0A8A8744, 0xD1CB0046, 0x25128B42, 0x768A8746, 0xD1CB0042,
  0x25128B42, 0xD1E20042, 0x05168742, 0xD1DE0000, 0x03CA0142]

def code : List Instr :=
  match Decode.codeInMode .gfx950 .standard words with
  | .ok entries => entries.filterMap fun entry => entry.map Prod.fst
  | .error _ => []

/-- The block decodes, and in every active lane `v0` becomes the division sequence of `1.0` by the
old `v0`. So `ReciprocalErrorExpected` and `DivisionSpecialExpected` apply to the captured code. -/
def CodeExpected : Prop :=
  (Decode.codeInMode .gfx950 .standard words).toOption.isSome ∧ code.length = 14 ∧
  ∀ regs : Regs, ∃ after, BwdPreprocess.run code regs = some after ∧ after.exec = regs.exec ∧
    ∀ lane : Fin 64, regs.exec[lane] = true →
      (after.vgpr 0)[lane] = divisionSequence .gfx950 0x3f800000 (regs.vgpr 0)[lane]

end AMDGPU.Reconstruct.Numerics.AttnReciprocal
