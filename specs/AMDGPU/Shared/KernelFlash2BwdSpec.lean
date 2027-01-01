import AMDGPU.Shared.KernelFlash2Spec
import AMDGPU.Shared.KernelLayout
import CUDA.flash_attention_2.src.csrc.flash_attn.src.flash_bwd_launch_template

/-!
Expected behaviour of the three kernels of the FlashAttention-2 backward pass, written entry by entry
from the gradients of `attention_ref` without importing proofs.
-/

noncomputable section

namespace AMDGPU.Shared.Flash2

open Spec CUDA.flash_attention_2.src.csrc.flash_attn.src.flash_bwd_launch_template

/-! ### Memory layout -/

/-- The offset of row `i` and head `h` of problem `b`, for a tensor whose fields in the source start
with `name`. Problems follow each other by `cu_seqlens` when it is given, otherwise by a stride. -/
def rowOffset (env : SourceEnv) (name seqlens : String) (b i h : ℕ) : ℤ :=
  (if env.value seqlens ≠ 0 then env.array seqlens b * env.value (name ++ "_row_stride")
    else b * env.value (name ++ "_batch_stride")) +
    i * env.value (name ++ "_row_stride") + h * env.value (name ++ "_head_stride")

/-- The first row of problem `b` in the workspaces of the backward pass, which hold whole tiles. -/
def paddedStart (env : SourceEnv) (b : ℕ) : ℤ :=
  if env.value "params.cu_seqlens_q" ≠ 0 then env.array "params.cu_seqlens_q" b + 128 * b
  else b * env.value "params.seqlen_q_rounded"

/-- The offset of `dsoftmax_sum[b, h, i]`. Unpadded, a head's rows of all problems are together, with
128 rows of padding before each problem but the first. -/
def dsoftmaxOffset (env : SourceEnv) (b h i : ℕ) : ℤ :=
  if env.value "params.unpadded_lse" ≠ 0 then
    h * (env.value "params.total_q" + 128 * env.value "params.b") + 128 * b + i +
      (if env.value "params.cu_seqlens_q" ≠ 0 then env.array "params.cu_seqlens_q" b
        else b * env.value "params.seqlen_q_rounded")
  else (b * env.value "params.h" + h) * env.value "params.seqlen_q_rounded" + i

/-- Row and column of element `(m, n)` of a tile of `32 * tiles` rows of `dq_accum`. The element is
in one register of one of 256 threads, and the threads store their registers in rounds of 8 rows
(one a warp) by 32 columns (one a lane), going down the tile first. -/
def accumPlace (tiles m n : ℤ) : ℤ × ℤ :=
  let lane := 4 * (m % 8) + n / 2 % 4
  let warp := m / 16 % 2 + 2 * (n / 8 % 4)
  let atomValue := n % 2 + 2 * (m / 8 % 2)
  let register := atomValue + 4 * (m / 32) + 4 * tiles * (n / 32)
  (warp + 8 * (register % (4 * tiles)), lane + 32 * (register / (4 * tiles)))

/-- The offset of `dq_accum[b, i, h, d]` in one split. -/
def accumOffset (env : SourceEnv) (tiles : ℕ) (b i h d : ℕ) : ℤ :=
  let place := accumPlace tiles ((i : ℤ) % (32 * tiles)) d
  let row := paddedStart env b + (i : ℤ) / (32 * tiles) * (32 * tiles) + place.1
  row * (env.value "params.h" * env.value "params.d_rounded") + h * env.value "params.d_rounded" +
    place.2

/-- The rows of one split of `dq_accum`, with 128 rows of padding a problem. -/
def accumRows (env : SourceEnv) : ℤ :=
  if env.value "params.cu_seqlens_q" ≠ 0 then env.value "params.total_q" + 128 * env.value "params.b"
  else env.value "params.b" * env.value "params.seqlen_q_rounded"

/-- The host allocates `rows` rows of `dq_accum`, each holding every head. -/
def accumStorage (env : SourceEnv) (rows : ℤ) (tolerance : Option Tolerance := none) : Storage where
  tolerance := tolerance
  allocated := some (env.value "params.dq_accum_ptr",
    rows * env.value "params.h" * env.value "params.d_rounded")

/-- The host allocates a padded row of `dsoftmax_sum` for every head of every problem. -/
def dsoftmaxStorage (env : SourceEnv) (tolerance : Option Tolerance := none) : Storage where
  tolerance := tolerance
  allocated := some (env.value "params.dsoftmax_sum",
    if env.value "params.cu_seqlens_q" ≠ 0 then
      env.value "params.h" * (env.value "params.total_q" + 128 * env.value "params.b")
    else env.value "params.b" * env.value "params.h" * env.value "params.seqlen_q_rounded")

/-- The tile the kernels are built with: `32 * tiles` rows, two row atoms and eight warps. -/
def HasTile (env : SourceEnv) (tiles : ℕ) : Prop :=
  0 < tiles ∧ env.value "Kernel_traits.kBlockM" = 32 * tiles ∧
    env.value "Kernel_traits.AtomLayoutMdQ" = 2 ∧ env.value "Kernel_traits.kNWarps" = 8

/-- Different elements of a tile have different places inside it. -/
def AccumPlaceExpected : Prop :=
  ∀ tiles : ℕ, 0 < tiles → ∀ m n m' n' : ℕ, m < 32 * tiles → m' < 32 * tiles →
    (0 ≤ (accumPlace tiles m n).1 ∧ (accumPlace tiles m n).1 < 32 * tiles) ∧
    (accumPlace tiles m n = accumPlace tiles m' n' → m = m' ∧ n = n')

/-! ### `flash_bwd_dot_do_o_kernel` -/

/-- `dsoftmax_sum[b, h, i]` is the inner product of the rows of `dO` and `O`. -/
def DotDoOExpected : Prop :=
  ∀ (B H D : ℕ) (seqlen_q : Fin B → ℕ) (clear : Bool) (state) (input) (b : Fin B) (h : Fin H)
    (i : Fin (seqlen_q b)),
    ((flash_bwd_dot_do_o_kernel_spec (𝕜 := ℝ) B H D seqlen_q clear).f_math state input).dsoftmax_sum
      b h i = ∑ d, input.dout b i h d * input.o b i h d

/-- With `Clear_dQaccum` every entry of `dq_accum` becomes `0`. Without it every entry is kept. -/
def DotDoOStateExpected : Prop :=
  ∀ (B H D : ℕ) (seqlen_q : Fin B → ℕ) (clear : Bool) (state) (input) (b : Fin B)
    (i : Fin (seqlen_q b)) (h : Fin H) (d : Fin D),
    let after := (flash_bwd_dot_do_o_kernel_spec (𝕜 := ℝ) B H D seqlen_q clear).f_machine state input
    (input.Clear_dQaccum = true → after b i h d = 0) ∧
    (input.Clear_dQaccum = false → after b i h d = state b i h d)

/-- The inputs lie within six standard deviations. -/
def DotDoOPreExpected : Prop :=
  ∀ (B H D : ℕ) (seqlen_q : Fin B → ℕ) (clear : Bool) (state) (input),
    (flash_bwd_dot_do_o_kernel_spec (𝕜 := ℝ) B H D seqlen_q clear).Pre state input ↔
      (∀ b i h d, |input.o b i h d| ≤ 6) ∧ ∀ b i h d, |input.dout b i h d| ≤ 6

/-- The shapes of the inputs of the layout in order, its scalars, its conditions and the grid and block
sizes included. -/
def dotDoOInputs (B H D : ℕ) (seqlen_q : Fin B → ℕ) : List Spec.Shape :=
  [.dim B fun b => dims [seqlen_q b, H, D], .dim B fun b => dims [seqlen_q b, H, D], dims [B]] ++
  scalars 5 ++ [dims [B]] ++ scalars 10 ++ [dims [3]] ++ scalars 2 ++
  [dims [3], .dim B fun b => dims [seqlen_q b, H, D]]

/-- The shapes of its outputs. -/
def dotDoOOutputs (B H D : ℕ) (seqlen_q : Fin B → ℕ) (clear : Bool) : List Spec.Shape :=
  .dim B (fun b => dims [H, seqlen_q b]) ::
    if clear then [.dim B fun b => dims [seqlen_q b, H, D]] else []

/-- Where `dot_do_o` reads `O`, `dO` and `dq_accum`, and writes `dsoftmax_sum`. `dq_accum` is an
output exactly in the clearing build. -/
abbrev DotDoOLayout (B H D : ℕ) (seqlen_q : Fin B → ℕ) (clear : Bool)
    (layout : Shared.LayoutOf (flash_bwd_dot_do_o_kernel_spec (𝕜 := ℝ) B H D seqlen_q clear)) : Prop :=
  let spec := flash_bwd_dot_do_o_kernel_spec (𝕜 := ℝ) B H D seqlen_q clear
  Shaped layout (dotDoOInputs B H D seqlen_q) (dotDoOOutputs B H D seqlen_q clear) ∧
    ∀ (env : SourceEnv) (tiles : ℕ), HasTile env tiles →
    ∀ (state) (input),
      let outcome : Outcome _ _ _ :=
        ⟨state, input, spec.f_machine state input, spec.f_math state input⟩
      let accum := env.value "params.dq_accum_ptr"
      (∀ b : Fin B,
        Derives layout env state input [b] (seqlen_q b)
          (problemLength env "params.cu_seqlens_q" "params.seqlen_q" b)) ∧
      Passes layout state input "Clear_dQaccum" input.Clear_dQaccum ∧
      Passes layout state input "Clear_dQaccum" clear ∧
      (∀ (b : Fin B) (i : Fin (seqlen_q b)) (h : Fin H) (d : Fin D),
        Reads layout env state input [b, i, h, d] (input.o b i h d) (env.value "params.o_ptr")
          (rowOffset env "params.o" "params.cu_seqlens_q" b i h + d)) ∧
      (∀ (b : Fin B) (i : Fin (seqlen_q b)) (h : Fin H) (d : Fin D),
        Reads layout env state input [b, i, h, d] (input.dout b i h d) (env.value "params.do_ptr")
          (rowOffset env "params.do" "params.cu_seqlens_q" b i h + d)) ∧
      (∀ (b : Fin B) (i : Fin (seqlen_q b)) (h : Fin H) (d : Fin D),
        Reads layout env state input [b, i, h, d] (state b i h d) accum
          (accumOffset env tiles b i h d) (accumStorage env (accumRows env))) ∧
      (∀ (b : Fin B) (i : Fin (seqlen_q b)) (h : Fin H),
        Writes layout env outcome [b, h, i] (outcome.output.dsoftmax_sum b h i)
          (env.value "params.dsoftmax_sum") (dsoftmaxOffset env b h i)
          (dsoftmaxStorage env (some .intermediate))) ∧
      (∀ (b : Fin B) (i : Fin (seqlen_q b)) (h : Fin H) (d : Fin D),
        clear = true → Writes layout env outcome [b, i, h, d] (outcome.state b i h d) accum
          (accumOffset env tiles b i h d) (accumStorage env (accumRows env)))

def DotDoOLayoutExpected : Prop :=
  ∀ (B H D : ℕ) (seqlen_q : Fin B → ℕ) (clear : Bool),
    let spec := flash_bwd_dot_do_o_kernel_spec (𝕜 := ℝ) B H D seqlen_q clear
    ∃ layout, spec.Layout = some layout ∧ DotDoOLayout B H D seqlen_q clear layout

/-! ### Launch conditions -/

/-- The host rounds a head's size up to a multiple of 32, of 64 above 128. -/
def HeadRounded (env : SourceEnv) : Prop :=
  env.value "params.d_rounded" =
    if env.value "params.d" ≤ 128 then roundUp (env.value "params.d") 32
    else roundUp (env.value "params.d") 64

/-- The kernel is built for the least supported head size that holds `params.d`, a multiple of 8. -/
def HeadFits (env : SourceEnv) : Prop :=
  env.value "params.d" ≤ env.value "Kernel_traits.kHeadDim" ∧ (env.value "params.d").tmod 8 = 0 ∧
    if env.value "Kernel_traits.kHeadDim" ≤ 32 then 0 ≤ env.value "params.d"
    else if env.value "Kernel_traits.kHeadDim" ≤ 128 then
      env.value "Kernel_traits.kHeadDim" < env.value "params.d" + 32
    else env.value "Kernel_traits.kHeadDim" < env.value "params.d" + 64

/-- With `cu_seqlens_q` given, problem `b` has the rows between two sums that do not decrease, start
at `0` or later, and stay within `total_q`. No problem is longer than `seqlen_q`. -/
def QueryRows (env : SourceEnv) (b : ℕ) : Prop :=
  env.value "params.cu_seqlens_q" ≠ 0 →
    0 ≤ env.array "params.cu_seqlens_q" b ∧
    env.array "params.cu_seqlens_q" b ≤ env.array "params.cu_seqlens_q" (b + 1) ∧
    env.array "params.cu_seqlens_q" (b + 1) ≤ env.value "params.total_q" ∧
    env.array "params.cu_seqlens_q" (b + 1) - env.array "params.cu_seqlens_q" b ≤
      env.value "params.seqlen_q"

/-- The rows of all problems are within `total_q`. -/
def RowsWithinTotal (env : SourceEnv) : Prop :=
  env.value "params.cu_seqlens_q" ≠ 0 →
    env.array "params.cu_seqlens_q" (env.value "params.b") ≤ env.value "params.total_q"

/-- One split of `dq_accum` is two row atoms high and eight warps wide in every tile. -/
def AccumTile (env : SourceEnv) : Prop :=
  env.value "Kernel_traits.AtomLayoutMdQ" = 2 ∧ env.value "Kernel_traits.kNWarps" = 8

/-- `dot_do_o` runs one block for each tile of queries, problem and head. Its arrays are aligned for
copies of 16 bytes and lie in the address space. -/
def DotDoOLaunchExpected : Prop :=
  ∀ (B H D : ℕ) (seqlen_q : Fin B → ℕ) (clear : Bool),
    ∃ layout, (flash_bwd_dot_do_o_kernel_spec (𝕜 := ℝ) B H D seqlen_q clear).Layout = some layout ∧
      layout.inputs.length = 24 ∧
      ∀ (env : SourceEnv) (state) (input),
        Passes layout state input "params.p_dropout" (1 : ℝ) ∧
        (Launches layout env state input ↔
          (∀ b : Fin B, problemLength env "params.cu_seqlens_q" "params.seqlen_q" b = seqlen_q b) ∧
          Flag (env.value "Clear_dQaccum") input.Clear_dQaccum ∧
          Flag (env.value "Clear_dQaccum") clear ∧
          env.value "params.b" = B ∧ env.value "params.h" = H ∧ env.value "params.d" = D ∧
          (∀ b : Fin B, QueryRows env b) ∧
          HeadRounded env ∧
          env.value "params.seqlen_q_rounded" = roundUp (env.value "params.seqlen_q") 128 ∧
          env.value "params.unpadded_lse" = (if env.value "params.cu_seqlens_q" ≠ 0 then 1 else 0) ∧
          RowsWithinTotal env ∧
          EndsInMemory env "params.cu_seqlens_q" (env.value "params.b" + 1) ∧
          PointersAligned env ["params.o_ptr", "params.do_ptr", "params.dq_accum_ptr"] ∧
          env.value "params.dq_accum_ptr" +
            accumRows env * env.value "params.h" * env.value "params.d_rounded" ≤ addressEnd ∧
          StridesAligned env ["params.o", "params.do"] ∧
          StridesNonnegative env ["params.o", "params.do"] ∧
          GridIs env (tileCount (env.value "params.seqlen_q") (env.value "Kernel_traits.kBlockM"))
            (env.value "params.b") (env.value "params.h") ∧
          AccumTile env ∧ HeadFits env ∧ BlockIs env (env.value "Kernel_traits.kNWarps" * 32))

/-! ### `flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel` -/

section Gradients

variable {B Hk G D Lk Nsplit : ℕ} {seqlen_q seqlen_k : Fin B → ℕ}
  (input : flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel_In ℝ B Hk G D Lk Nsplit seqlen_q seqlen_k)

open Classical in
/-- The attention probability, recovered from the score and the row's log-sum-exp. -/
def probability (b : Fin B) (h : Fin (Hk * G)) (i : Fin (seqlen_q b)) (j : Fin (seqlen_k b)) : ℝ :=
  if Sees (input.problem b) i j then
    Real.exp (score (input.problem b) h i j - input.softmax_lse b h i)
  else 0

/-- The loss gradient in one entry of `q @ k.mT`: softmax's gradient, then the score's. -/
def productGradient (b : Fin B) (h : Fin (Hk * G)) (i : Fin (seqlen_q b)) (j : Fin (seqlen_k b)) :
    ℝ :=
  probability input b h i j *
    (∑ d, input.dout b i h d * input.v b j (kvHead h) d - input.dsoftmax_sum b h i) *
    deriv (fun product => softcapped input.softcap (input.scale_softmax * product))
      (dotProduct (input.problem b) h i j)

/-- The factor left out of `dq_accum`. -/
def accumScale : ℝ :=
  if input.softcap = 0 then input.scale_softmax else input.softcap

open Classical in
/-- The query gradient of the keys of split `s`, over `accumScale`. -/
def splitGradient (s : Fin Nsplit) (b : Fin B) (i : Fin (seqlen_q b)) (h : Fin (Hk * G))
    (d : Fin D) : ℝ :=
  (∑ j : Fin (seqlen_k b), if ∀ inside : (j : ℕ) < Lk, input.keySplit ⟨j, inside⟩ = s then
    productGradient input b h i j * input.k b j (kvHead h) d else 0) / accumScale input

/-! What the rounding errors are relative to: the same sums with every term by its magnitude. -/

def productMagnitude (b : Fin B) (h : Fin (Hk * G)) (i : Fin (seqlen_q b)) (j : Fin (seqlen_k b)) :
    ℝ :=
  probability input b h i j *
    (∑ d, |input.dout b i h d| * |input.v b j (kvHead h) d| + |input.dsoftmax_sum b h i|) *
    |deriv (fun product => softcapped input.softcap (input.scale_softmax * product))
      (dotProduct (input.problem b) h i j)|

open Classical in
def dqMagnitude (state : Fin Nsplit → (b : Fin B) → Tensor ℝ [seqlen_q b, Hk * G, D])
    (s : Fin Nsplit) (b : Fin B) (i : Fin (seqlen_q b)) (h : Fin (Hk * G)) (d : Fin D) : ℝ :=
  |state s b i h d| +
    (∑ j : Fin (seqlen_k b), if ∀ inside : (j : ℕ) < Lk, input.keySplit ⟨j, inside⟩ = s then
      productMagnitude input b h i j * |input.k b j (kvHead h) d| else 0) / |accumScale input|

def dkMagnitude (b : Fin B) (j : Fin (seqlen_k b)) (h : Fin (Hk * G)) (d : Fin D) : ℝ :=
  ∑ i, productMagnitude input b h i j * |input.q b i h d|

def dvMagnitude (b : Fin B) (j : Fin (seqlen_k b)) (h : Fin (Hk * G)) (d : Fin D) : ℝ :=
  ∑ i, probability input b h i j * |input.dout b i h d|

end Gradients

/-- The scale is a normal number up to `1`, a softcap one up to `50`, and slopes are up to `0.3`. -/
def SettingsInRange (scale softcap : ℝ) {B H : ℕ} (slopes : Option (Tensor ℝ [B, H])) : Prop :=
  (1 / 2 ^ 126 ≤ scale ∧ scale ≤ 1) ∧ (0 ≤ softcap ∧ softcap ≤ 50) ∧
    (softcap = 0 ∨ 1 / 2 ^ 126 ≤ softcap) ∧
    ∀ given, slopes = some given → ∀ b h, 0 ≤ given b h ∧ given b h ≤ 3 / 10

/-- The launch starts from a cleared `dq_accum`, with inputs within six standard deviations and the
forward's results within what such inputs can give, for at most 131072 queries and keys. -/
def DqDkDvPreExpected : Prop :=
  ∀ (B Hk G D Lk Nsplit : ℕ) (seqlen_q seqlen_k : Fin B → ℕ) (state) (input),
    (flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel_spec (𝕜 := ℝ) B Hk G D Lk Nsplit seqlen_q
      seqlen_k).Pre state input ↔
      accumScale input ≠ 0 ∧
      (∀ b i h d, |input.q b i h d| ≤ 6) ∧ (∀ b j g d, |input.k b j g d| ≤ 6) ∧
      (∀ b j g d, |input.v b j g d| ≤ 6) ∧
      SettingsInRange input.scale_softmax input.softcap input.alibi_slopes ∧
      (∀ b i h d, |input.dout b i h d| ≤ 6) ∧ (∀ b h i, |input.dsoftmax_sum b h i| ≤ 9216) ∧
      (∀ b h i, -(5952 / 5) ≤ input.softmax_lse b h i ∧ input.softmax_lse b h i ≤ 584) ∧
      (∀ b, seqlen_q b ≤ 2 ^ 17) ∧ (∀ b, seqlen_k b ≤ 2 ^ 17) ∧
      ∀ s b i h d, state s b i h d = 0

/-- With sequence lengths given, problem `b` is not longer than `longest`. -/
def WithinLongest (env : SourceEnv) (seqlens longest : String) (b : ℕ) : Prop :=
  env.value seqlens ≠ 0 → env.array seqlens (b + 1) - env.array seqlens b ≤ env.value longest

/-- The build takes any window when local. Otherwise it is causal, or without a window. -/
def WindowMatchesBuild (env : SourceEnv) : Prop :=
  if env.value "Is_local" ≠ 0 then True
  else if env.value "Is_causal" ≠ 0 then env.value "params.window_size_right" = 0
  else env.value "params.window_size_left" < 0 ∧ env.value "params.window_size_right" < 0

/-- A build for even heads gets exactly its head size. -/
def EvenHead (env : SourceEnv) : Prop :=
  env.value "Is_even_K" ≠ 0 → env.value "params.d" = env.value "Kernel_traits.kHeadDim"

/-- A build for even blocks gets whole blocks of one length, without the arrays in `absent`. -/
def EvenBlocks (env : SourceEnv) (absent : List String) : Prop :=
  env.value "Is_even_MN" ≠ 0 → Unused env absent ∧
    (env.value "params.seqlen_k").tmod (env.value "Kernel_traits.kBlockN") = 0 ∧
    (env.value "params.seqlen_q").tmod (env.value "Kernel_traits.kBlockM") = 0

/-- The gradient kernel runs one block for each block of keys, or for each split when the launch is
deterministic. It has no dropout, padding or cached keys. -/
def DqDkDvLaunchExpected : Prop :=
  ∀ (B Hk G D Lk Nsplit : ℕ) (seqlen_q seqlen_k : Fin B → ℕ),
    ∃ layout, (flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel_spec (𝕜 := ℝ) B Hk G D Lk Nsplit seqlen_q
        seqlen_k).Layout = some layout ∧ layout.inputs.length = 42 ∧
      ∀ (env : SourceEnv) (state) (input),
        Passes layout state input "params.scale_softmax_log2" (input.scale_softmax / Real.log 2) ∧
        Passes layout state input "params.scale_softmax_rp_dropout" input.scale_softmax ∧
        (Launches layout env state input ↔
          (∀ b : Fin B, problemLength env "params.cu_seqlens_q" "params.seqlen_q" b = seqlen_q b) ∧
          (∀ b : Fin B, problemLength env "params.cu_seqlens_k" "params.seqlen_k" b = seqlen_k b) ∧
          env.value "params.window_size_left" = input.window_size_left ∧
          env.value "params.window_size_right" = input.window_size_right ∧
          (∀ j : Fin Lk, (if env.value "params.deterministic" ≠ 0 then
            ((j : ℤ).tdiv (env.value "Kernel_traits.kBlockN")).tmod (env.value "gridDim.x") else 0) =
              input.keySplit j) ∧
          (if env.value "params.deterministic" ≠ 0 then env.value "gridDim.x" else 1) = Nsplit ∧
          env.value "params.seqlen_k" = Lk ∧ env.value "params.b" = B ∧
          env.value "params.h" = (Hk * G : ℕ) ∧ env.value "params.h_k" = Hk ∧
          env.value "params.h_h_k_ratio" = G ∧ env.value "params.d" = D ∧
          (∀ b : Fin B, WithinLongest env "params.cu_seqlens_q" "params.seqlen_q" b) ∧
          (∀ b : Fin B, WithinLongest env "params.cu_seqlens_k" "params.seqlen_k" b) ∧
          HeadRounded env ∧
          env.value "params.seqlen_q_rounded" = roundUp (env.value "params.seqlen_q") 128 ∧
          env.value "params.unpadded_lse" = (if env.value "params.cu_seqlens_q" ≠ 0 then 1 else 0) ∧
          RowsWithinTotal env ∧
          Unused env ["params.seqused_k", "params.leftpad_k", "params.knew_ptr", "params.seqlen_knew"] ∧
          env.value "params.is_seqlens_k_cumulative" = 1 ∧
          (env.value "params.deterministic" ≠ 0 → 0 < env.value "gridDim.x") ∧
          GridIs env (if env.value "params.deterministic" ≠ 0 then env.value "gridDim.x"
            else tileCount (env.value "params.seqlen_k") (env.value "Kernel_traits.kBlockN"))
            (env.value "params.b") (env.value "params.h") ∧
          AccumTile env ∧ HeadFits env ∧
          Flag (env.value "Is_softcap") (decide (input.softcap ≠ 0)) ∧
          WindowMatchesBuild env ∧
          Flag (env.value "Has_alibi") input.alibi_slopes.isSome ∧
          EvenHead env ∧ EvenBlocks env ["params.cu_seqlens_q", "params.cu_seqlens_k"] ∧
          BlockIs env (env.value "Kernel_traits.kNWarps" * 32))

/-- Each split of `dq_accum` keeps what it held and adds the gradient of its keys. -/
def DqAccumExpected : Prop :=
  ∀ (B Hk G D Lk Nsplit : ℕ) (seqlen_q seqlen_k : Fin B → ℕ) (state) (input) (s : Fin Nsplit)
    (b : Fin B) (i : Fin (seqlen_q b)) (h : Fin (Hk * G)) (d : Fin D),
    (flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel_spec (𝕜 := ℝ) B Hk G D Lk Nsplit seqlen_q
      seqlen_k).f_machine state input s b i h d = state s b i h d + splitGradient input s b i h d

/-- `dk` and `dv` of every query head, not summed over the heads that share a key-value head. -/
def DkDvExpected : Prop :=
  ∀ (B Hk G D Lk Nsplit : ℕ) (seqlen_q seqlen_k : Fin B → ℕ) (state) (input) (b : Fin B)
    (j : Fin (seqlen_k b)) (h : Fin (Hk * G)) (d : Fin D),
    let output := (flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel_spec (𝕜 := ℝ) B Hk G D Lk Nsplit
      seqlen_q seqlen_k).f_math state input
    output.dk b j h d = ∑ i, productGradient input b h i j * input.q b i h d ∧
    output.dv b j h d = ∑ i, probability input b h i j * input.dout b i h d

/-- Gradients are stored to 7% of their magnitude, plus `1e-5`. -/
def gradientTolerance : Tolerance := .scaled (7 / 100) (1 / 100000)

/-- The shapes of the inputs of the layout in order, its scalars, its conditions and the grid and block
sizes included. -/
def dqDkDvInputs (B Hk G D Lk Nsplit : ℕ) (seqlen_q seqlen_k : Fin B → ℕ) : List Spec.Shape :=
  [.dim B fun b => dims [seqlen_q b, Hk * G, D], .dim B fun b => dims [seqlen_k b, Hk, D],
   .dim B fun b => dims [seqlen_k b, Hk, D], dims [B], dims [B]] ++ scalars 4 ++
  [dims [B, Hk * G], .dim B fun b => dims [seqlen_q b, Hk * G, D],
   .dim B fun b => dims [Hk * G, seqlen_q b], .dim B fun b => dims [Hk * G, seqlen_q b],
   .dim Nsplit fun _ => .dim B fun b => dims [seqlen_q b, Hk * G, D], dims [Lk]] ++ scalars 7 ++
  [dims [B], dims [B]] ++ scalars 9 ++ [dims [3]] ++ scalars 7 ++ [dims [3]]

/-- The shapes of its outputs. -/
def dqDkDvOutputs (B Hk G D Nsplit : ℕ) (seqlen_q seqlen_k : Fin B → ℕ) : List Spec.Shape :=
  [.dim Nsplit fun _ => .dim B fun b => dims [seqlen_q b, Hk * G, D],
   .dim B fun b => dims [seqlen_k b, Hk * G, D], .dim B fun b => dims [seqlen_k b, Hk * G, D]]

/-- Where the gradient kernel reads its inputs and writes `dq_accum`, `dk` and `dv`. A deterministic
launch deals the key blocks to the splits in turn. Any other launch has one split. -/
abbrev DqDkDvLayout (B Hk G D Lk Nsplit : ℕ) (seqlen_q seqlen_k : Fin B → ℕ)
    (layout : Shared.LayoutOf (flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel_spec (𝕜 := ℝ) B Hk G D Lk Nsplit
      seqlen_q seqlen_k)) : Prop :=
  let spec := flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel_spec (𝕜 := ℝ) B Hk G D Lk Nsplit
      seqlen_q seqlen_k
  Shaped layout (dqDkDvInputs B Hk G D Lk Nsplit seqlen_q seqlen_k)
      (dqDkDvOutputs B Hk G D Nsplit seqlen_q seqlen_k) ∧
    ∀ (env : SourceEnv) (tiles : ℕ), HasTile env tiles →
    ∀ (state) (input),
      let outcome : Outcome _ _ _ :=
        ⟨state, input, spec.f_machine state input, spec.f_math state input⟩
      let read (d : Fin D) {β : Type} (index : List ℕ) (value : β) (name seqlens : String) :=
        Reads layout env state input (index ++ [d.val]) value (env.value (name ++ "_ptr"))
          (rowOffset env name seqlens (index.getD 0 0) (index.getD 1 0) (index.getD 2 0) + d)
      let write (b : Fin B) (j : Fin (seqlen_k b)) (h : Fin (Hk * G)) (d : Fin D) (value : ℝ)
          (name : String) (magnitude : ℝ) :=
        Writes layout env outcome [b, j, h, d] value (env.value (name ++ "_ptr"))
          (rowOffset env name "params.cu_seqlens_k" b j h + d)
          { tolerance := some gradientTolerance } (some magnitude)
      let accum := env.value "params.dq_accum_ptr"
      let split (s : Fin Nsplit) := s * env.value "params.dq_accum_split_stride"
      let rows := (if env.value "params.deterministic" ≠ 0 then env.value "gridDim.x" else 1) *
        accumRows env
      (∀ b : Fin B,
        Derives layout env state input [b] (seqlen_q b)
          (problemLength env "params.cu_seqlens_q" "params.seqlen_q" b)) ∧
      (∀ b : Fin B,
        Derives layout env state input [b] (seqlen_k b)
          (problemLength env "params.cu_seqlens_k" "params.seqlen_k" b)) ∧
      Derives layout env state input [] Nsplit
        (if env.value "params.deterministic" ≠ 0 then env.value "gridDim.x" else 1) ∧
      (∀ key : Fin Lk, Derives layout env state input [key] (input.keySplit key)
        (if env.value "params.deterministic" ≠ 0 then
          ((key : ℤ).tdiv (env.value "Kernel_traits.kBlockN")).tmod (env.value "gridDim.x")
        else 0)) ∧
      (∀ (b : Fin B) (i : Fin (seqlen_q b)) (h : Fin (Hk * G)) (d : Fin D),
        read d [b, i, h] (input.q b i h d) "params.q" "params.cu_seqlens_q") ∧
      (∀ (b : Fin B) (j : Fin (seqlen_k b)) (g : Fin Hk) (d : Fin D),
        read d [b, j, g] (input.k b j g d) "params.k" "params.cu_seqlens_k") ∧
      (∀ (b : Fin B) (j : Fin (seqlen_k b)) (g : Fin Hk) (d : Fin D),
        read d [b, j, g] (input.v b j g d) "params.v" "params.cu_seqlens_k") ∧
      (∀ (b : Fin B) (i : Fin (seqlen_q b)) (h : Fin (Hk * G)) (d : Fin D),
        read d [b, i, h] (input.dout b i h d) "params.do" "params.cu_seqlens_q") ∧
      Passes layout state input "params.scale_softmax" input.scale_softmax ∧
      Passes layout state input "params.softcap" input.softcap ∧
      Passes layout state input "params.window_size_left" input.window_size_left ∧
      Passes layout state input "params.window_size_right" input.window_size_right ∧
      (∀ (b : Fin B) (h : Fin (Hk * G)),
        Reads layout env state input [b, h] (input.alibi_slopes.map fun slopes => slopes b h)
          (env.value "params.alibi_slopes_ptr")
          (b * env.value "params.alibi_slopes_batch_stride" + h)) ∧
      (∀ (b : Fin B) (i : Fin (seqlen_q b)) (h : Fin (Hk * G)),
        Reads layout env state input [b, h, i] (input.softmax_lse b h i)
          (env.value "params.softmax_lse_ptr")
          (if env.value "params.unpadded_lse" ≠ 0 then
            h * env.value "params.total_q" + i +
              (if env.value "params.cu_seqlens_q" ≠ 0 then env.array "params.cu_seqlens_q" b
                else b * env.value "params.seqlen_q")
          else (b * env.value "params.h" + h) * env.value "params.seqlen_q" + i)) ∧
      (∀ (b : Fin B) (i : Fin (seqlen_q b)) (h : Fin (Hk * G)),
        Reads layout env state input [b, h, i] (input.dsoftmax_sum b h i)
          (env.value "params.dsoftmax_sum") (dsoftmaxOffset env b h i) (dsoftmaxStorage env)) ∧
      (∀ (s : Fin Nsplit) (b : Fin B) (i : Fin (seqlen_q b)) (h : Fin (Hk * G)) (d : Fin D),
        Reads layout env state input [s, b, i, h, d] (state s b i h d) accum
          (split s + accumOffset env tiles b i h d) (accumStorage env rows)) ∧
      (∀ (s : Fin Nsplit) (b : Fin B) (i : Fin (seqlen_q b)) (h : Fin (Hk * G)) (d : Fin D),
        Writes layout env outcome [s, b, i, h, d] (outcome.state s b i h d) accum
          (split s + accumOffset env tiles b i h d) (accumStorage env rows (some gradientTolerance))
          (some (dqMagnitude input state s b i h d))) ∧
      (∀ (b : Fin B) (j : Fin (seqlen_k b)) (h : Fin (Hk * G)) (d : Fin D),
        write b j h d (outcome.output.dk b j h d) "params.dk" (dkMagnitude input b j h d)) ∧
      (∀ (b : Fin B) (j : Fin (seqlen_k b)) (h : Fin (Hk * G)) (d : Fin D),
        write b j h d (outcome.output.dv b j h d) "params.dv" (dvMagnitude input b j h d))

def DqDkDvLayoutExpected : Prop :=
  ∀ (B Hk G D Lk Nsplit : ℕ) (seqlen_q seqlen_k : Fin B → ℕ),
    let spec := flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel_spec (𝕜 := ℝ) B Hk G D Lk Nsplit
      seqlen_q seqlen_k
    ∃ layout, spec.Layout = some layout ∧ DqDkDvLayout B Hk G D Lk Nsplit seqlen_q seqlen_k layout

/-! ### `flash_bwd_convert_dq_kernel` -/

/-- `dq` sums the splits and applies the scale left out of `dq_accum`. -/
def ConvertDqExpected : Prop :=
  ∀ (Nsplit B H D : ℕ) (seqlen_q : Fin B → ℕ) (input) (b : Fin B) (i : Fin (seqlen_q b)) (h : Fin H)
    (d : Fin D),
    ((flash_bwd_convert_dq_kernel_spec (𝕜 := ℝ) Nsplit B H D seqlen_q).f_math () input).dq b i h d =
      ∑ s, input.scale_softmax_rp_dropout * input.dq_accum s b i h d

/-- The splits are within what the gradient kernel can leave, at most 132 of them. -/
def ConvertDqPreExpected : Prop :=
  ∀ (Nsplit B H D : ℕ) (seqlen_q : Fin B → ℕ) (input),
    (flash_bwd_convert_dq_kernel_spec (𝕜 := ℝ) Nsplit B H D seqlen_q).Pre () input ↔
      (∀ s b i h d, |input.dq_accum s b i h d| ≤ 1769472) ∧
      (0 < input.scale_softmax_rp_dropout ∧ input.scale_softmax_rp_dropout ≤ 50) ∧
      1 ≤ Nsplit ∧ Nsplit ≤ 132

/-- `convert_dq` runs one block for each tile of queries, problem and head. A deterministic launch
has the splits after each other, any other launch has one. -/
def ConvertDqLaunchExpected : Prop :=
  ∀ (Nsplit B H D : ℕ) (seqlen_q : Fin B → ℕ),
    ∃ layout, (flash_bwd_convert_dq_kernel_spec (𝕜 := ℝ) Nsplit B H D seqlen_q).Layout = some layout ∧
      layout.inputs.length = 22 ∧
      ∀ (env : SourceEnv) (input), Launches layout env () input ↔
        (∀ b : Fin B, problemLength env "params.cu_seqlens_q" "params.seqlen_q" b = seqlen_q b) ∧
        env.value "nsplits" = Nsplit ∧ env.value "params.b" = B ∧ env.value "params.h" = H ∧
        env.value "params.d" = D ∧
        (∀ b : Fin B, QueryRows env b) ∧
        HeadRounded env ∧
        env.value "params.seqlen_q_rounded" = roundUp (env.value "params.seqlen_q") 128 ∧
        (1 ≤ env.value "nsplits" ∧ env.value "nsplits" ≤ 132) ∧
        (if env.value "params.deterministic" ≠ 0 then
          env.value "params.dq_accum_split_stride" =
            accumRows env * env.value "params.h" * env.value "params.d_rounded"
        else env.value "nsplits" = 1 ∧ env.value "params.dq_accum_split_stride" = 0) ∧
        RowsWithinTotal env ∧
        EndsInMemory env "params.cu_seqlens_q" (env.value "params.b" + 1) ∧
        PointersAligned env ["params.dq_ptr", "params.dq_accum_ptr"] ∧
        env.value "params.dq_accum_ptr" + env.value "nsplits" *
          accumRows env * env.value "params.h" * env.value "params.d_rounded" ≤ addressEnd ∧
        StridesAligned env ["params.dq"] ∧
        StridesNonnegative env ["params.dq"] ∧
        GridIs env (tileCount (env.value "params.seqlen_q") (env.value "Kernel_traits.kBlockM"))
          (env.value "params.b") (env.value "params.h") ∧
        AccumTile env ∧ HeadFits env ∧ BlockIs env (env.value "Kernel_traits.kNWarps" * 32)

/-- An output cast to BF16 or FP16 is stored to that format's `rtol` of its magnitude, plus `1e-5`. -/
def castTolerance (bf16 : ℚ) : Tolerance :=
  .byFormat [(.bf16, .scaled bf16 (1 / 100000)), (.fp16, .scaled (1 / 1000) (1 / 100000))]

/-- The shapes of the inputs of the layout in order, its scalars, its conditions and the grid and block
sizes included. -/
def convertDqInputs (Nsplit B H D : ℕ) (seqlen_q : Fin B → ℕ) : List Spec.Shape :=
  [.dim Nsplit fun _ => .dim B fun b => dims [seqlen_q b, H, D], dims [B]] ++ scalars 5 ++
  [dims [B]] ++ scalars 10 ++ [dims [3]] ++ scalars 2 ++ [dims [3]]

/-- The shapes of its outputs. -/
def convertDqOutputs (B H D : ℕ) (seqlen_q : Fin B → ℕ) : List Spec.Shape :=
  [.dim B fun b => dims [seqlen_q b, H, D]]

/-- Where `convert_dq` reads `dq_accum` and writes `dq`. -/
abbrev ConvertDqLayout (Nsplit B H D : ℕ) (seqlen_q : Fin B → ℕ)
    (layout : Shared.LayoutOf (flash_bwd_convert_dq_kernel_spec (𝕜 := ℝ) Nsplit B H D seqlen_q)) : Prop :=
  let spec := flash_bwd_convert_dq_kernel_spec (𝕜 := ℝ) Nsplit B H D seqlen_q
  Shaped layout (convertDqInputs Nsplit B H D seqlen_q) (convertDqOutputs B H D seqlen_q) ∧
    ∀ (env : SourceEnv) (tiles : ℕ), HasTile env tiles →
    ∀ (input),
      let outcome : Outcome _ _ _ := ⟨(), input, (), spec.f_math () input⟩
      (∀ b : Fin B,
        Derives layout env () input [b] (seqlen_q b)
          (problemLength env "params.cu_seqlens_q" "params.seqlen_q" b)) ∧
      Passes layout () input "nsplits" Nsplit ∧
      Passes layout () input "params.scale_softmax_rp_dropout" input.scale_softmax_rp_dropout ∧
      (∀ (s : Fin Nsplit) (b : Fin B) (i : Fin (seqlen_q b)) (h : Fin H) (d : Fin D),
        Reads layout env () input [s, b, i, h, d] (input.dq_accum s b i h d)
          (env.value "params.dq_accum_ptr")
          (s * env.value "params.dq_accum_split_stride" + accumOffset env tiles b i h d)
          (accumStorage env (env.value "nsplits" * accumRows env))) ∧
      (∀ (b : Fin B) (i : Fin (seqlen_q b)) (h : Fin H) (d : Fin D),
        Writes layout env outcome [b, i, h, d] (outcome.output.dq b i h d)
          (env.value "params.dq_ptr") (rowOffset env "params.dq" "params.cu_seqlens_q" b i h + d)
          { tolerance := some (castTolerance (16 / 1000)) }
          (some (|input.scale_softmax_rp_dropout| * ∑ s, |input.dq_accum s b i h d|)))

def ConvertDqLayoutExpected : Prop :=
  ∀ (Nsplit B H D : ℕ) (seqlen_q : Fin B → ℕ),
    let spec := flash_bwd_convert_dq_kernel_spec (𝕜 := ℝ) Nsplit B H D seqlen_q
    ∃ layout, spec.Layout = some layout ∧ ConvertDqLayout Nsplit B H D seqlen_q layout

end AMDGPU.Shared.Flash2
