import AMDGPU.Reconstruct.Replay.AttnFwd950.Stores.First
import AMDGPU.Reconstruct.Replay.AttnFwd950.Stores.Later
import AMDGPU.Reconstruct.Replay.AttnFwd950.Stores.ShortBlocks
import AMDGPU.Reconstruct.Replay.AttnFwd950.Stores.NarrowRows
import AMDGPU.Reconstruct.Replay.AttnFwd950.Stores.SameWaves
import AMDGPU.Reconstruct.Replay.AttnFwd950.Stores.LaterRows

/-! The global stores of the captured `attn_fwd` kernel of gfx950 have one writer, for any mixture of workgroups on
its two paths. The kernel stores one number for each row to the tensor at `s[8:9]` and 128 halfwords for each row,
in 64 words, to the tensor at `s[10:11]`. -/

namespace AMDGPU.Footprint.AttnFwd950

open Separation

set_option maxRecDepth 1000000

theorem stores_checked (taken : Bool) :
    Separation.check (graph taken) (uniforms taken) (forms taken) 20 (tensors taken) (events taken) place = true :=
  match taken with
  | true => checked_first
  | false => checked_later

/-- The check fails if blocks have 64 rows, if columns are taken for 32 words, if the last two waves have the numbers
of the first two, or if the rows of lanes 32 to 63 are taken for those of a later block. -/
theorem stores_rejected :
    let checkWith (tensors : List Tensor) (place : Fin 4 → Nat → Fin 64 → Nat × List Nat) :=
      Separation.check (graph true) (uniforms true) (forms true) 20 tensors (events true) place
    checkWith ((tensors true).map fun tensor => { tensor with dims := tensor.dims.map fun dim =>
      if dim.count = 128 then { dim with count := 64 } else dim }) place = false ∧
    checkWith ((tensors true).map fun tensor => { tensor with dims := tensor.dims.map fun dim =>
      if dim.count = 64 then { dim with count := 32 } else dim }) place = false ∧
    checkWith (tensors true) (fun i => place (Fin.ofNat 4 (i.val % 2))) = false ∧
    checkWith (tensors true) (fun i n lane => if n = 0 then place i n lane else
      (1, [8 * ((n - 1) / 4) + (n - 1) % 4, 32 * i + lane, 0, 0])) = false :=
  ⟨short_blocks_rejected, narrow_rows_rejected, same_waves_rejected, later_rows_rejected⟩

end AMDGPU.Footprint.AttnFwd950
