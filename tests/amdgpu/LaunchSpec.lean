import AMDGPU.Frontend.Launch

open AMDGPU AMDGPU.Launch

/- Check the conclusion of check_sound without using the checker's
Accepts, Covered, modes, Fits, Before, machine or Target.lanes definitions. -/
/- Name, lowest bit in the descriptor, width and accepted values of the fields of compute_pgm_rsrc3 (byte 44) and
compute_pgm_rsrc1 (byte 48) that select a mode or are reserved. Written out from the LLVM tables. -/
def expectedModes : List Mode :=
  [⟨"compute_pgm_rsrc3 bits 6 to 15", 358, 10, [0]⟩, ⟨"TG_SPLIT", 368, 1, [0]⟩,
    ⟨"compute_pgm_rsrc3 bits 17 to 31", 369, 15, [0]⟩, ⟨"PRIORITY", 394, 2, [0]⟩,
    ⟨"FLOAT_ROUND_MODE_32", 396, 2, [0]⟩, ⟨"FLOAT_ROUND_MODE_16_64", 398, 2, [0]⟩,
    ⟨"FLOAT_DENORM_MODE_32", 400, 2, [0, 3]⟩, ⟨"FLOAT_DENORM_MODE_16_64", 402, 2, [3]⟩,
    ⟨"PRIV", 404, 1, [0]⟩, ⟨"ENABLE_DX10_CLAMP", 405, 1, [0, 1]⟩, ⟨"DEBUG_MODE", 406, 1, [0]⟩,
    ⟨"ENABLE_IEEE_MODE", 407, 1, [0, 1]⟩, ⟨"BULKY", 408, 1, [0]⟩, ⟨"CDBG_USER", 409, 1, [0]⟩,
    ⟨"FP16_OVFL", 410, 1, [0]⟩, ⟨"compute_pgm_rsrc1 bits 27 to 31", 411, 5, [0]⟩]

def ExpectedLaunch (t : Target) (d : Descriptor) : Prop :=
  d.flags % 256 = (match t with | .gfx950 => 0x4f | .gfx942 => 0x4c) ∧
  d.wave = 64 ∧ d.address % 64 = 0 ∧
  (d.address : Int) + d.entryOffset = d.entryPC ∧ d.entryPC % 256 = 0 ∧
  0 < d.codeBytes ∧ d.codeBytes % 4 = 0 ∧
  d.bits >>> 64 % 2 ^ 32 = d.kernargBytes ∧
  ((d.bits >>> 128 % 2 ^ 64 : Nat) : Int) = d.entryOffset % 2 ^ 64 ∧
  ((∀ mode ∈ expectedModes, d.bits >>> mode.low % 2 ^ mode.width ∈ mode.values) ∧
    -- at most 112 SGPRs, and ACCUM_OFFSET within the VGPRs
    8 * (d.bits >>> 390 % 2 ^ 4 + 1) ≤ 112 ∧
    4 * (d.bits >>> 352 % 2 ^ 6 + 1) ≤ 8 * (d.bits >>> 384 % 2 ^ 6 + 1)) ∧
  (∀ a ∈ d.args, 0 ≤ a.offset ∧ 0 < a.size ∧ a.offset + a.size ≤ d.kernargBytes) ∧
  d.args.Pairwise (fun a b => a.offset + a.size ≤ b.offset)
