import AMDGPU.Symbolic.Contracts.LdsUse
import AMDGPU.Symbolic.Replay.AttnFwd942DenseFirst.Time
import AMDGPU.Symbolic.Replay.AttnFwd942DenseFirst.Places0
import AMDGPU.Symbolic.Replay.AttnFwd942DenseFirst.Places1
import AMDGPU.Symbolic.Replay.AttnFwd942DenseFirst.Places2
import AMDGPU.Symbolic.Replay.AttnFwd942DenseFirst.Places3
import AMDGPU.Symbolic.Replay.AttnFwd942DenseFirst.Places4
import AMDGPU.Symbolic.Replay.AttnFwd942DenseFirst.Accesses0
import AMDGPU.Symbolic.Replay.AttnFwd942DenseFirst.Accesses1
import AMDGPU.Symbolic.Replay.AttnFwd942DenseFirst.Interval0
import AMDGPU.Symbolic.Replay.AttnFwd942DenseFirst.Interval1
import AMDGPU.Symbolic.Replay.AttnFwd942DenseFirst.Interval2
import AMDGPU.Symbolic.Replay.AttnFwd942DenseFirst.Interval3
import AMDGPU.Symbolic.Replay.AttnFwd942DenseFirst.Interval4
import AMDGPU.Symbolic.Replay.AttnFwd942DenseFirst.Interval5
import AMDGPU.Symbolic.Replay.AttnFwd942DenseFirst.Interval6
import AMDGPU.Symbolic.Replay.AttnFwd942DenseFirst.Interval7
import AMDGPU.Symbolic.Replay.AttnFwd942DenseFirst.Interval8
import AMDGPU.Symbolic.Replay.AttnFwd942DenseFirst.Interval9
import AMDGPU.Symbolic.Replay.AttnFwd942DenseFirst.Interval10
import AMDGPU.Symbolic.Replay.AttnFwd942DenseFirst.Interval11
import AMDGPU.Symbolic.Replay.AttnFwd942DenseFirst.Interval12
import AMDGPU.Symbolic.Replay.AttnFwd942DenseFirst.Interval13

/-!
The use of LDS by the captured gfx942 `attn_fwd` with SHA-256 `74faf337…`, for the workgroups whose waves take the
conditional branches as in `decisions`. This is no certificate of the kernel.
-/

namespace AMDGPU.Symbolic.Replay.AttnFwd942Dense.First

set_option maxRecDepth 1000000

theorem checked : tables.check graph result.2 = true := by
  refine LdsTables.check_of_parts (placesOk_of_chunks 40 5 (by kernel_rfl) ?_)
    (LdsTables.accessesOk_of_chunks 600 2 (by kernel_rfl) ?_) (all_of_chunks 1 14 (by kernel_rfl) ?_)
  · intro k small
    match k, small with
    | 0, _ => exact places0
    | 1, _ => exact places1
    | 2, _ => exact places2
    | 3, _ => exact places3
    | 4, _ => exact places4
  · intro k small
    match k, small with
    | 0, _ => exact accesses0
    | 1, _ => exact accesses1
  · intro k small
    match k, small with
    | 0, _ => exact interval0
    | 1, _ => exact interval1
    | 2, _ => exact interval2
    | 3, _ => exact interval3
    | 4, _ => exact interval4
    | 5, _ => exact interval5
    | 6, _ => exact interval6
    | 7, _ => exact interval7
    | 8, _ => exact interval8
    | 9, _ => exact interval9
    | 10, _ => exact interval10
    | 11, _ => exact interval11
    | 12, _ => exact interval12
    | 13, _ => exact interval13

/-- Every access of LDS is aligned and in bounds, no access races with a store, and each stored word has the
named writer. In interval 26 this holds if `numbers` are no NaN. -/
theorem lds_use : Contracts.LdsUseExpected .gfx942 words decisions tables :=
  .of_check decoded (code_eq ▸ ran) finished wf time checked

end AMDGPU.Symbolic.Replay.AttnFwd942Dense.First
