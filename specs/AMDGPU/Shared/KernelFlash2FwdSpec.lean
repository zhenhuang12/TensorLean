import AMDGPU.Shared.KernelFlash2BwdSpec
import CUDA.flash_attention_2.src.csrc.flash_attn.src.flash_fwd_launch_template

/-!
Expected behaviour of the FlashAttention-2 forward kernels: the attention of a batch, the attention
over a key-value cache in splits, and the kernel that combines the splits. Written entry by entry from
`attention_ref` and the documented cache updates, without importing proofs.
-/

noncomputable section

namespace AMDGPU.Shared.Flash2

open Spec CUDA.flash_attention_2.src.csrc.flash_attn.src
open flash_fwd_launch_template

/-! ### `flash_fwd_kernel` -/

/-- The output is the values weighted by the softmax of the visible scores, and the log-sum-exp is
`+∞` for a query that sees no key. -/
def ForwardExpected : Prop :=
  ∀ (B Hk G D : ℕ) (seqlen_q seqlen_k : Fin B → ℕ) (input) (b : Fin B) (i : Fin (seqlen_q b))
    (h : Fin (Hk * G)),
    let output := (flash_fwd_kernel_spec (𝕜 := ℝ) B Hk G D seqlen_q seqlen_k).f_math () input
    let problem := input.problem b
    (∀ d, output.o b i h d =
      ∑ j, attentionWeight (Sees problem i) (score problem h i) j * input.v b j (kvHead h) d) ∧
    output.softmax_lse b h i = attentionLogSumTop (Sees problem i) (score problem h i)

/-- What the rounding errors of the output are relative to: the values weighted by their magnitudes. -/
def outputMagnitude {Hk G D Lq Lk : ℕ} (problem : flash.Attn ℝ Hk G D Lq Lk) (sees : Fin Lk → Prop)
    (h : Fin (Hk * G)) (i : Fin Lq) (d : Fin D) : ℝ :=
  ∑ j, attentionWeight sees (score problem h i) j * |problem.v (kvHead h) j d|

/-- Inputs within six standard deviations, the settings in range, and at most 131072 keys. -/
def ForwardPreExpected : Prop :=
  ∀ (B Hk G D : ℕ) (seqlen_q seqlen_k : Fin B → ℕ) (input),
    (flash_fwd_kernel_spec (𝕜 := ℝ) B Hk G D seqlen_q seqlen_k).Pre () input ↔
      (∀ b i h d, |input.q b i h d| ≤ 6) ∧ (∀ b j g d, |input.k b j g d| ≤ 6) ∧
      (∀ b j g d, |input.v b j g d| ≤ 6) ∧
      SettingsInRange input.scale_softmax input.softcap input.alibi_slopes ∧
      ∀ b, seqlen_k b ≤ 2 ^ 17

/-- The cache rows that problem `b` leaves free before its keys. -/
def leftPadding (env : SourceEnv) (b : ℕ) : ℤ :=
  if env.value "params.leftpad_k" ≠ 0 then env.array "params.leftpad_k" b else 0

/-- With `cu_seqlens_k` given, problem `b` has the keys between two sums that do not decrease and
start at `0` or later. No problem has more than `seqlen_k` keys. -/
def KeyRows (env : SourceEnv) (b : ℕ) : Prop :=
  env.value "params.cu_seqlens_k" ≠ 0 →
    0 ≤ env.array "params.cu_seqlens_k" b ∧
    env.array "params.cu_seqlens_k" b ≤ env.array "params.cu_seqlens_k" (b + 1) ∧
    env.array "params.cu_seqlens_k" (b + 1) - env.array "params.cu_seqlens_k" b ≤
      env.value "params.seqlen_k"

/-- The kernel's head size holds `params.d`, and equals it in a build for even heads. -/
def HeadHeld (env : SourceEnv) : Prop :=
  env.value "params.d" ≤ env.value "Kernel_traits.kHeadDim" ∧ EvenHead env

/-- The host rounds both lengths up to whole tiles of 128. -/
def LengthsRounded (env : SourceEnv) : Prop :=
  env.value "params.seqlen_q_rounded" = roundUp (env.value "params.seqlen_q") 128 ∧
    env.value "params.seqlen_k_rounded" = roundUp (env.value "params.seqlen_k") 128

/-- The forward runs one block for each tile of queries, problem and head, for at least one key and
one key-value head. It has no dropout, probabilities, splits, rotary embedding or cache. -/
def ForwardLaunchExpected : Prop :=
  ∀ (B Hk G D : ℕ) (seqlen_q seqlen_k : Fin B → ℕ),
    ∃ layout, (flash_fwd_kernel_spec (𝕜 := ℝ) B Hk G D seqlen_q seqlen_k).Layout = some layout ∧
      layout.inputs.length = 55 ∧
      ∀ (env : SourceEnv) (input),
        Passes layout () input "params.p_dropout" (1 : ℝ) ∧
        Passes layout () input "params.rp_dropout" (1 : ℝ) ∧
        Passes layout () input "params.scale_softmax_rp_dropout"
          (if input.softcap = 0 then input.scale_softmax else input.softcap) ∧
        (Launches layout env () input ↔
          (∀ b : Fin B, problemLength env "params.cu_seqlens_q" "params.seqlen_q" b = seqlen_q b) ∧
          (∀ b : Fin B, (if env.value "params.seqused_k" ≠ 0 then env.array "params.seqused_k" b
            else problemLength env "params.cu_seqlens_k" "params.seqlen_k" b) - leftPadding env b =
              seqlen_k b) ∧
          Flag (env.value "Is_softcap") (decide (input.softcap ≠ 0)) ∧
          (if env.value "Is_local" ≠ 0 then env.value "params.window_size_left" else -1) =
            input.window_size_left ∧
          (if env.value "Is_causal" ≠ 0 then 0
            else if env.value "Is_local" ≠ 0 then env.value "params.window_size_right" else -1) =
            input.window_size_right ∧
          Flag (env.value "params.is_causal")
            (decide (input.window_size_left < 0 ∧ input.window_size_right = 0)) ∧
          WindowMatchesBuild env ∧
          Flag (env.value "Has_alibi") input.alibi_slopes.isSome ∧
          env.value "params.b" = B ∧ env.value "params.h" = (Hk * G : ℕ) ∧
          env.value "params.h_k" = Hk ∧ env.value "params.h_h_k_ratio" = G ∧ env.value "params.d" = D ∧
          (∀ b : Fin B, QueryRows env b) ∧ (∀ b : Fin B, KeyRows env b) ∧
          (∀ b : Fin B, env.value "params.seqused_k" ≠ 0 →
            0 ≤ env.array "params.seqused_k" b ∧ env.array "params.seqused_k" b ≤
              problemLength env "params.cu_seqlens_k" "params.seqlen_k" b) ∧
          (∀ b : Fin B, env.value "params.leftpad_k" ≠ 0 → 0 ≤ env.array "params.leftpad_k" b) ∧
          HeadRounded env ∧ LengthsRounded env ∧
          EndsInMemory env "params.cu_seqlens_q" (env.value "params.b" + 1) ∧
          EndsInMemory env "params.cu_seqlens_k" (env.value "params.b" + 1) ∧
          EndsInMemory env "params.seqused_k" (env.value "params.b") ∧
          EndsInMemory env "params.leftpad_k" (env.value "params.b") ∧
          RowsWithinTotal env ∧
          0 < env.value "params.seqlen_k" ∧ 0 < env.value "params.h_k" ∧
          PointersAligned env ["params.q_ptr", "params.k_ptr", "params.v_ptr", "params.o_ptr"] ∧
          StridesAligned env ["params.q", "params.k", "params.v", "params.o"] ∧
          StridesNonnegative env ["params.q", "params.k", "params.v", "params.o"] ∧
          env.value "Is_dropout" = 0 ∧ env.value "params.p_dropout_in_uint8_t" = 255 ∧
          Unused env ["Return_softmax", "params.p_ptr"] ∧
          (env.value "params.rng_state" ≠ 0 ∧ env.value "params.blockmask" = 0) ∧
          (env.value "params.num_splits" ≤ 1 ∧
            Unused env ["params.oaccum_ptr", "params.softmax_lseaccum_ptr"]) ∧
          Unused env ["params.knew_ptr", "params.vnew_ptr", "params.seqlen_knew"] ∧
          Unused env ["params.rotary_cos_ptr", "params.rotary_sin_ptr", "params.rotary_dim",
            "params.is_rotary_interleaved"] ∧
          (env.value "params.block_table" = 0 ∧ env.value "params.cache_batch_idx" = 0 ∧
            env.value "params.page_block_size" ≤ env.value "params.seqlen_k") ∧
          (env.value "params.is_seqlens_k_cumulative" = 1 ∧
            AtMostOne env ["params.unpadded_lse", "params.seqlenq_ngroups_swapped"]) ∧
          (env.value "params.unpadded_lse" ≠ 0 → env.value "params.cu_seqlens_q" ≠ 0) ∧
          env.value "params.is_bf16" ≤ 1 ∧
          HeadHeld env ∧ (env.value "params.d").tmod 8 = 0 ∧
          EvenBlocks env ["params.cu_seqlens_q", "params.cu_seqlens_k", "params.leftpad_k",
            "params.seqused_k"] ∧
          GridIs env (tileCount (env.value "params.seqlen_q") (env.value "Kernel_traits.kBlockM"))
            (env.value "params.b") (env.value "params.h") ∧
          BlockIs env (env.value "Kernel_traits.kNWarps" * 32))

/-- The log-sum-exp is stored to `0.02`, plus the relative error of FP32 in `torch.allclose`. -/
def logSumTolerance : Tolerance := .allclose (2 / 100) (13 / 10000000)

/-- The offset of the log-sum-exp of row `i`, head `h`, problem `b`: rows and heads before problems
when they are swapped, the rows of all problems together when unpadded, else problem by problem. -/
def logSumOffset (env : SourceEnv) (b h i : ℕ) : ℤ :=
  if env.value "params.seqlenq_ngroups_swapped" ≠ 0 then
    (h * env.value "params.seqlen_q" + i) * env.value "params.b" + b
  else if env.value "params.unpadded_lse" ≠ 0 then
    h * env.value "params.total_q" + i +
      (if env.value "params.cu_seqlens_q" ≠ 0 then env.array "params.cu_seqlens_q" b
        else b * env.value "params.seqlen_q")
  else (b * env.value "params.h" + h) * env.value "params.seqlen_q" + i

/-- The shapes of the inputs of the layout in order, its scalars, its conditions and the grid and block
sizes included. -/
def forwardInputs (B Hk G D : ℕ) (seqlen_q seqlen_k : Fin B → ℕ) : List Spec.Shape :=
  [.dim B fun b => dims [seqlen_q b, Hk * G, D], .dim B fun b => dims [seqlen_k b, Hk, D],
   .dim B fun b => dims [seqlen_k b, Hk, D], dims [B], dims [B]] ++ scalars 14 ++
  [dims [B], dims [B], dims [B], dims [B]] ++ scalars 29 ++ [dims [3], dims [3], dims [B, Hk * G]]

/-- The shapes of its outputs. -/
def forwardOutputs (B Hk G D : ℕ) (seqlen_q : Fin B → ℕ) : List Spec.Shape :=
  [.dim B fun b => dims [seqlen_q b, Hk * G, D], .dim B fun b => dims [Hk * G, seqlen_q b]]

/-- Where the forward reads and writes. The host passes the softcap `c` and the scale `s` as `c` and
`s / c`, and just `s` without a softcap. -/
abbrev ForwardLayout (B Hk G D : ℕ) (seqlen_q seqlen_k : Fin B → ℕ)
    (layout : Shared.LayoutOf (flash_fwd_kernel_spec (𝕜 := ℝ) B Hk G D seqlen_q seqlen_k)) : Prop :=
  let spec := flash_fwd_kernel_spec (𝕜 := ℝ) B Hk G D seqlen_q seqlen_k
  Shaped layout (forwardInputs B Hk G D seqlen_q seqlen_k) (forwardOutputs B Hk G D seqlen_q) ∧
    ∀ (env : SourceEnv) (input),
      let outcome : Outcome _ _ _ := ⟨(), input, (), spec.f_math () input⟩
      let scale := if input.softcap = 0 then input.scale_softmax else input.softcap
      let keyOffset (b : Fin B) (j : Fin (seqlen_k b)) (g : Fin Hk) (d : Fin D) (name : String) : ℤ :=
        (if env.value "params.cu_seqlens_k" ≠ 0 then
            env.array "params.cu_seqlens_k" b * env.value (name ++ "_row_stride")
          else b * env.value (name ++ "_batch_stride")) +
        (if env.value "params.leftpad_k" ≠ 0 then
            env.array "params.leftpad_k" b * env.value (name ++ "_row_stride") else 0) +
        j * env.value (name ++ "_row_stride") + g * env.value (name ++ "_head_stride") + d
      (∀ b : Fin B,
        Derives layout env () input [b] (seqlen_q b)
          (problemLength env "params.cu_seqlens_q" "params.seqlen_q" b)) ∧
      (∀ b : Fin B,
        Derives layout env () input [b] (seqlen_k b)
          ((if env.value "params.seqused_k" ≠ 0 then env.array "params.seqused_k" b
            else problemLength env "params.cu_seqlens_k" "params.seqlen_k" b) - leftPadding env b)) ∧
      Passes layout () input "params.scale_softmax" scale ∧
      Passes layout () input "params.scale_softmax_log2" (scale / Real.log 2) ∧
      Passes layout () input "params.softcap"
        (if input.softcap = 0 then 0 else input.scale_softmax / input.softcap) ∧
      Derives layout env () input [] input.window_size_left
        (if env.value "Is_local" ≠ 0 then env.value "params.window_size_left" else -1) ∧
      Derives layout env () input [] input.window_size_right
        (if env.value "Is_causal" ≠ 0 then 0
          else if env.value "Is_local" ≠ 0 then env.value "params.window_size_right" else -1) ∧
      Passes layout () input "Has_alibi" input.alibi_slopes.isSome ∧
      (∀ (b : Fin B) (h : Fin (Hk * G)),
        Reads layout env () input [b, h] (input.alibi_slopes.map fun slopes => slopes b h)
          (env.value "params.alibi_slopes_ptr")
          (b * env.value "params.alibi_slopes_batch_stride" + h)) ∧
      (∀ (b : Fin B) (i : Fin (seqlen_q b)) (h : Fin (Hk * G)) (d : Fin D),
        Reads layout env () input [b, i, h, d] (input.q b i h d) (env.value "params.q_ptr")
          (rowOffset env "params.q" "params.cu_seqlens_q" b i h + d)) ∧
      (∀ (b : Fin B) (j : Fin (seqlen_k b)) (g : Fin Hk) (d : Fin D),
        Reads layout env () input [b, j, g, d] (input.k b j g d) (env.value "params.k_ptr")
          (keyOffset b j g d "params.k")) ∧
      (∀ (b : Fin B) (j : Fin (seqlen_k b)) (g : Fin Hk) (d : Fin D),
        Reads layout env () input [b, j, g, d] (input.v b j g d) (env.value "params.v_ptr")
          (keyOffset b j g d "params.v")) ∧
      (∀ (b : Fin B) (i : Fin (seqlen_q b)) (h : Fin (Hk * G)) (d : Fin D),
        Writes layout env outcome [b, i, h, d] (outcome.output.o b i h d) (env.value "params.o_ptr")
          (rowOffset env "params.o" "params.cu_seqlens_q" b i h + d)
          { tolerance := some (castTolerance (5 / 100)) }
          (some (outputMagnitude (input.problem b) (Sees (input.problem b) i) h i d))) ∧
      (∀ (b : Fin B) (i : Fin (seqlen_q b)) (h : Fin (Hk * G)),
        Writes layout env outcome [b, h, i] (outcome.output.softmax_lse b h i)
          (env.value "params.softmax_lse_ptr") (logSumOffset env b h i)
          { tolerance := some logSumTolerance })

def ForwardLayoutExpected : Prop :=
  ∀ (B Hk G D : ℕ) (seqlen_q seqlen_k : Fin B → ℕ),
    let spec := flash_fwd_kernel_spec (𝕜 := ℝ) B Hk G D seqlen_q seqlen_k
    ∃ layout, spec.Layout = some layout ∧ ForwardLayout B Hk G D seqlen_q seqlen_k layout

/-! ### `flash_fwd_splitkv_kernel` -/

section SplitKV

variable {B Hk G D Ln Cap Ro R2 : ℕ} {seqlen_q : Fin B → ℕ}

/-- `x` rotated at `position`, unchanged without rotary. -/
def rotatedAt (rotary : Option (Tensor.RotaryTable ℝ Ro R2)) (position : ℕ) (x : Tensor ℝ [D]) :
    Tensor ℝ [D] :=
  match rotary with
  | some table => table.rotate position x
  | none => x

variable (cache : KVCache ℝ B Hk D Cap)
  (input : flash_fwd_splitkv_kernel_In ℝ B Hk G D Ln Cap Ro R2 seqlen_q)

/-- The cache row of the first key that sequence `b` appends: its padding, then its cached keys. -/
def appendStart (b : Fin B) : ℕ := input.leftpad_k b + input.cache_seqlens b

/-- A cached row, `0` past the end of the cache. -/
def cachedRow (rows : Tensor ℝ [B, Cap, Hk, D]) (b : Fin B) (g : Fin Hk) (row : ℕ) (d : Fin D) : ℝ :=
  if inside : row < Cap then rows b ⟨row, inside⟩ g d else 0

/-- The attention problem of sequence `b` after its keys are appended. A new key is rotated at its
cache row. A query is rotated at the row of the key with its own number when the mask depends on
positions, otherwise at the row of the first new key. -/
def cacheProblem (b : Fin B) : flash.Attn ℝ Hk G D (seqlen_q b) (input.cache_seqlens b + Ln) where
  q := fun h i => rotatedAt input.rotary (appendStart input b +
    if 0 ≤ input.window_size_left ∨ 0 ≤ input.window_size_right then (i : ℕ) else 0) fun d => input.q b i h d
  k := fun g => Fin.addCases (fun j => cachedRow cache.k b g (input.leftpad_k b + j))
    fun r => rotatedAt input.rotary (appendStart input b + r) (input.knew b r g)
  v := fun g => Fin.addCases (fun j => cachedRow cache.v b g (input.leftpad_k b + j))
    fun r => input.vnew b r g
  scale_softmax := input.scale_softmax
  window_size_left := input.window_size_left
  window_size_right := input.window_size_right
  softcap := input.softcap
  alibi_slopes := input.alibi_slopes.map fun slopes => slopes b

/-- Query `i` sees key `j`, and the key is one of the `splitLen` keys of split `s`. -/
def SeesInSplit (s : ℕ) (b : Fin B) (i : Fin (seqlen_q b)) (j : Fin (input.cache_seqlens b + Ln)) :
    Prop :=
  Sees (cacheProblem cache input b) i j ∧
    s * input.splitLen ≤ j ∧ (j : ℕ) < (s + 1) * input.splitLen

end SplitKV

/-- The launch appends the new keys, rotated, and the new values to the cache in place. Every other
row of the cache is kept. -/
def CacheAppendExpected : Prop :=
  ∀ (B Hk G D : ℕ) (seqlen_q : Fin B → ℕ) (Ln Cap Ro R2 Nsplit : ℕ) (appends : Bool) (cache) (input)
    (b : Fin B) (row : Fin Cap) (g : Fin Hk) (d : Fin D),
    let after := (flash_fwd_splitkv_kernel_spec (𝕜 := ℝ) B Hk G D seqlen_q Ln Cap Ro R2 Nsplit
      appends).f_machine cache input
    let start := appendStart input b
    (∀ r : Fin Ln, (row : ℕ) = start + r →
      after.k b row g d = rotatedAt input.rotary (start + r) (input.knew b r g) d ∧
      after.v b row g d = input.vnew b r g d) ∧
    ((row : ℕ) < start ∨ start + Ln ≤ row →
      after.k b row g d = cache.k b row g d ∧ after.v b row g d = cache.v b row g d)

/-- A launch that appends no key leaves the whole cache as it was, whether or not the layout lists the
cache among the outputs. -/
def CacheKeepExpected : Prop :=
  ∀ (B Hk G D : ℕ) (seqlen_q : Fin B → ℕ) (Cap Ro R2 Nsplit : ℕ) (appends : Bool) (cache) (input),
    (flash_fwd_splitkv_kernel_spec (𝕜 := ℝ) B Hk G D seqlen_q 0 Cap Ro R2 Nsplit
      appends).f_machine cache input = cache

/-- The output and log-sum-exp of each split over its own keys. The final log-sum-exp, written by a
launch of one split, is `+∞` for a query that sees no key. -/
def SplitForwardExpected : Prop :=
  ∀ (B Hk G D : ℕ) (seqlen_q : Fin B → ℕ) (Ln Cap Ro R2 Nsplit : ℕ) (appends : Bool) (cache) (input)
    (b : Fin B) (h : Fin (Hk * G)) (i : Fin (seqlen_q b)),
    let output := (flash_fwd_splitkv_kernel_spec (𝕜 := ℝ) B Hk G D seqlen_q Ln Cap Ro R2 Nsplit
      appends).f_math cache input
    let problem := cacheProblem cache input b
    (∀ (s : Fin Nsplit),
      (∀ d, output.oaccum s b h i d =
        ∑ j, attentionWeight (SeesInSplit cache input s b i) (score problem h i) j *
          problem.v (kvHead h) j d) ∧
      output.softmax_lseaccum s b h i =
        attentionLogSum (SeesInSplit cache input s b i) (score problem h i)) ∧
    (0 < Nsplit → output.softmax_lse b h i =
      attentionLogSumTop (SeesInSplit cache input 0 b i) (score problem h i))

/-- Element `(row, g, d)` of the cache of sequence `b`: through the page table when there is one, by
the sequence's first row when the lengths are cumulative, else by the cache's batch index. -/
def cacheOffset (env : SourceEnv) (name : String) (b row g d : ℕ) : ℤ :=
  let rowStride := env.value (name ++ "_row_stride")
  let batchStride := env.value (name ++ "_batch_stride")
  let headStride := env.value (name ++ "_head_stride")
  if env.value "params.block_table" ≠ 0 then
    env.array "params.block_table" (b * env.value "params.block_table_batch_stride" +
      (row : ℤ).tdiv (env.value "params.page_block_size")) * batchStride +
      (row : ℤ).tmod (env.value "params.page_block_size") * rowStride + g * headStride + d
  else
    (if env.value "params.cu_seqlens_k" ≠ 0 ∧ env.value "params.is_seqlens_k_cumulative" ≠ 0 then
        env.array "params.cu_seqlens_k" b * rowStride
      else (if env.value "params.cache_batch_idx" ≠ 0 then env.array "params.cache_batch_idx" b
        else b) * batchStride) + row * rowStride + g * headStride + d

/-- The new keys fit in the cache and in the splits, and in the rotary table when there is one.
Inputs and cached rows are within six standard deviations, for a cache of at most 131072 rows. -/
def SplitForwardPreExpected : Prop :=
  ∀ (B Hk G D : ℕ) (seqlen_q : Fin B → ℕ) (Ln Cap Ro R2 Nsplit : ℕ) (appends : Bool) (cache) (input),
    (flash_fwd_splitkv_kernel_spec (𝕜 := ℝ) B Hk G D seqlen_q Ln Cap Ro R2 Nsplit appends).Pre cache
        input ↔
      (∀ b, input.leftpad_k b + input.cache_seqlens b + Ln ≤ Cap ∧
        input.cache_seqlens b + Ln ≤ Nsplit * input.splitLen ∧
        ∀ table, input.rotary = some table → 0 < Ln ∧ 2 * R2 ≤ D ∧
          input.leftpad_k b + input.cache_seqlens b + max Ln (seqlen_q b) ≤ Ro) ∧
      Cap ≤ 2 ^ 17 ∧
      (∀ b i h d, |input.q b i h d| ≤ 6) ∧
      (∀ b j g d, |cache.k b j g d| ≤ 6) ∧ (∀ b j g d, |cache.v b j g d| ≤ 6) ∧
      (∀ b r g d, |input.knew b r g d| ≤ 6) ∧ (∀ b r g d, |input.vnew b r g d| ≤ 6) ∧
      SettingsInRange input.scale_softmax input.softcap input.alibi_slopes ∧
      (∀ table, input.rotary = some table → ∀ p c, |table.cos p c| ≤ 1) ∧
      ∀ table, input.rotary = some table → ∀ p c, |table.sin p c| ≤ 1

/-- The host gives the lengths of the cached keys as prefix sums or, from the cache interface, one by
one. -/
def cachedLength (env : SourceEnv) (b : ℕ) : ℤ :=
  if env.value "params.seqused_k" ≠ 0 then env.array "params.seqused_k" b
  else if env.value "params.cu_seqlens_k" ≠ 0 then
    if env.value "params.is_seqlens_k_cumulative" ≠ 0 then
      env.array "params.cu_seqlens_k" (b + 1) - env.array "params.cu_seqlens_k" b
    else env.array "params.cu_seqlens_k" b
  else env.value "params.seqlen_k"

/-- `num_splits` in a build for splits, else one. -/
def splitCount (env : SourceEnv) : ℤ :=
  if env.value "Split" ≠ 0 then env.value "params.num_splits" else 1

/-- The arrays of the cache: lengths and paddings that keep every sequence inside its rows. -/
def CacheRows (env : SourceEnv) (problems : ℕ) : Prop :=
  let sums := env.array "params.cu_seqlens_k"
  let rows := env.value "params.seqlen_k"
  let given := env.value "params.cu_seqlens_k" ≠ 0
  let cumulative := env.value "params.is_seqlens_k_cumulative" ≠ 0
  (∀ b : Fin problems, given → if cumulative then 0 ≤ sums b ∧ sums b ≤ sums (b + 1) ∧ sums (b + 1) - sums b ≤ rows
    else 0 ≤ sums b ∧ sums b ≤ rows) ∧
  (∀ b : Fin problems, env.value "params.seqused_k" ≠ 0 → 0 ≤ env.array "params.seqused_k" b ∧
    env.array "params.seqused_k" b ≤
      if given ∧ cumulative then sums (b + 1) - sums b else if given then sums b else rows) ∧
  (∀ b : Fin problems, env.value "params.leftpad_k" ≠ 0 → 0 ≤ env.array "params.leftpad_k" b ∧
    (given ∧ cumulative → sums b + env.array "params.leftpad_k" b ≤ sums (b + 1))) ∧
  (∀ b : Fin problems, env.value "params.cache_batch_idx" ≠ 0 → 0 ≤ env.array "params.cache_batch_idx" b)

/-- The page of row block `q` of sequence `b`, `0` past its pages and without a page table. -/
def pageOf (env : SourceEnv) (b q : ℕ) : ℤ :=
  if env.value "params.block_table" ≠ 0 then
    if q * env.value "params.page_block_size" < env.value "params.seqlen_k" then
      env.array "params.block_table" (b * env.value "params.block_table_batch_stride" + q) else 0
  else 0

/-- Rotary goes with appended keys. A build for splits gets 2 to 128 of them, and their accumulators. -/
def SplitOptions (env : SourceEnv) : Prop :=
  let on (name : String) := env.value name ≠ 0
  (if on "Append_KV" then (env.value "params.rotary_dim").tmod 16 = 0 ∧
      PointersAligned env ["params.rotary_cos_ptr", "params.rotary_sin_ptr"]
    else Unused env ["params.rotary_dim", "params.rotary_cos_ptr", "params.rotary_sin_ptr"]) ∧
  (if on "Split" then 1 < env.value "params.num_splits" else env.value "params.num_splits" ≤ 1) ∧
  env.value "params.num_splits" ≤ 128 ∧
  (¬on "Split" → Unused env ["params.oaccum_ptr", "params.softmax_lseaccum_ptr"]) ∧
  (on "Split" → on "params.softmax_lse_ptr")

/-- Pages hold a multiple of 256 rows. Appended keys go with lengths given one by one, an unpadded
log-sum-exp with prefix sums, and a swapped one without sums of queries. -/
def CacheOptions (env : SourceEnv) : Prop :=
  let on (name : String) := env.value name ≠ 0
  (if on "params.block_table" then 0 < env.value "params.page_block_size" ∧
      (env.value "params.page_block_size").tmod 256 = 0
    else env.value "params.page_block_size" = 1) ∧
  AtMostOne env ["params.unpadded_lse", "params.seqlenq_ngroups_swapped", "params.is_bf16",
    "params.is_seqlens_k_cumulative"] ∧
  (on "params.unpadded_lse" → on "params.cu_seqlens_k" ∧
    env.value "params.is_seqlens_k_cumulative" = 1) ∧
  (¬on "params.is_seqlens_k_cumulative" → on "params.cu_seqlens_k" ∧ ¬on "params.seqused_k") ∧
  (on "params.knew_ptr" → on "params.cu_seqlens_k" ∧
    Unused env ["params.is_seqlens_k_cumulative", "params.seqused_k"]) ∧
  (on "params.seqlenq_ngroups_swapped" → env.value "params.unpadded_lse" = 1 ∧
    ¬on "params.cu_seqlens_q") ∧
  (on "params.cu_seqlens_q" → env.value "params.unpadded_lse" = 1) ∧
  (on "params.unpadded_lse" ∧ ¬on "params.seqlenq_ngroups_swapped" → on "params.cu_seqlens_q") ∧
  (¬on "Split" → on "params.unpadded_lse" → on "params.block_table") ∧
  0 ≤ env.value "params.seqlen_k" ∧ 0 ≤ env.value "params.total_q" ∧ 0 < env.value "params.h_k"

/-- A paged cache has neither padding nor a batch index. -/
def PagedCache (env : SourceEnv) : Prop :=
  (env.value "params.block_table" ≠ 0 →
    Unused env ["params.leftpad_k", "params.cache_batch_idx"] ∧
      0 ≤ env.value "params.block_table_batch_stride") ∧
  0 ≤ env.value "params.page_block_size"

/-- A cache whose length is that of its page table has whole pages. The host's index arrays end inside
the address space. -/
def CacheArrays (env : SourceEnv) : Prop :=
  let on (name : String) := env.value name ≠ 0
  let problems := env.value "params.b"
  let page := env.value "params.page_block_size"
  (on "params.block_table" ∧ (¬on "params.cu_seqlens_k" ∨ ¬on "params.is_seqlens_k_cumulative") →
    (env.value "params.seqlen_k").tmod page = 0) ∧
  EndsInMemory env "params.block_table" ((problems - 1) * env.value "params.block_table_batch_stride" +
    tileCount (env.value "params.seqlen_k") page) ∧
  EndsInMemory env "params.cache_batch_idx" problems ∧
  EndsInMemory env "params.leftpad_k" problems ∧
  EndsInMemory env "params.cu_seqlens_k"
    (if on "params.is_seqlens_k_cumulative" then problems + 1 else problems) ∧
  EndsInMemory env "params.cu_seqlens_q" (problems + 1) ∧
  EndsInMemory env "params.seqused_k" problems

/-- The split kernel runs one block for each tile of queries, problem and head, and each split. -/
def SplitForwardLaunchExpected : Prop :=
  ∀ (B Hk G D : ℕ) (seqlen_q : Fin B → ℕ) (Ln Cap Ro R2 Nsplit : ℕ) (appends : Bool),
    ∃ layout, (flash_fwd_splitkv_kernel_spec (𝕜 := ℝ) B Hk G D seqlen_q Ln Cap Ro R2 Nsplit
        appends).Layout = some layout ∧ layout.inputs.length = 80 ∧
      ∀ (env : SourceEnv) (cache) (input),
        let tensors := ["params.q", "params.k", "params.v", "params.o", "params.knew", "params.vnew"]
        let split := env.value "Split" ≠ 0
        Passes layout cache input "params.scale_softmax_log2" (input.scale_softmax / Real.log 2) ∧
        Passes layout cache input "params.p_dropout" (1 : ℝ) ∧
        Passes layout cache input "params.rp_dropout" (1 : ℝ) ∧
        Passes layout cache input "params.scale_softmax_rp_dropout" input.scale_softmax ∧
        (Launches layout env cache input ↔
          (∀ b : Fin B, problemLength env "params.cu_seqlens_q" "params.seqlen_q" b = seqlen_q b) ∧
          (∀ b : Fin B, cachedLength env b - leftPadding env b = input.cache_seqlens b) ∧
          (∀ b : Fin B, leftPadding env b = input.leftpad_k b) ∧
          (∀ (b : Fin B) (q : Fin Cap), pageOf env b q = input.block_table b q) ∧
          env.value "params.window_size_left" = input.window_size_left ∧
          env.value "params.window_size_right" = input.window_size_right ∧
          env.value "params.b" = B ∧ env.value "params.h" = (Hk * G : ℕ) ∧
          env.value "params.h_k" = Hk ∧ env.value "params.h_h_k_ratio" = G ∧
          env.value "params.d" = D ∧ env.value "params.seqlen_k" = Cap ∧
          HeadRounded env ∧ LengthsRounded env ∧
          Flag (env.value "params.is_causal")
            (decide (input.window_size_left < 0 ∧ input.window_size_right = 0)) ∧
          WindowMatchesBuild env ∧
          Flag (env.value "Has_alibi") input.alibi_slopes.isSome ∧
          Flag (env.value "Is_softcap") (decide (input.softcap ≠ 0)) ∧
          SplitOptions env ∧ splitCount env = Nsplit ∧
          tileCount (tileCount (env.value "params.seqlen_k") (env.value "Kernel_traits.kBlockN"))
            (splitCount env) * env.value "Kernel_traits.kBlockN" = input.splitLen ∧
          (if env.value "Append_KV" ≠ 0 then env.value "params.knew_ptr" ≠ 0
            else Unused env ["params.knew_ptr", "params.seqlen_knew"]) ∧
          env.value "params.seqlen_knew" = Ln ∧
          Flag (env.value "Append_KV") appends ∧
          env.value "params.rotary_dim" = (if input.rotary.isSome then 2 * R2 else 0 : ℕ) ∧
          CacheOptions env ∧
          (∀ b : Fin B, QueryRows env b) ∧ CacheRows env B ∧
          HeadHeld env ∧
          PointersAligned env ["params.q_ptr", "params.k_ptr", "params.v_ptr", "params.o_ptr",
            "params.oaccum_ptr", "params.knew_ptr", "params.vnew_ptr"] ∧
          StridesAligned env tensors ∧ StridesNonnegative env tensors ∧
          EvenBlocks env ["params.cu_seqlens_q", "params.cu_seqlens_k", "params.leftpad_k",
            "params.seqused_k"] ∧
          PagedCache env ∧ (∀ (b : Fin B) (q : Fin Cap), 0 ≤ input.block_table b q) ∧
          CacheArrays env ∧ RowsWithinTotal env ∧
          env.value "params.p_dropout_in_uint8_t" = 255 ∧
          Unused env ["params.p_ptr", "params.blockmask"] ∧
          GridIs env (tileCount (env.value "params.seqlen_q") (env.value "Kernel_traits.kBlockM"))
            (if split then env.value "params.num_splits" else env.value "params.b")
            (if split then env.value "params.b" * env.value "params.h" else env.value "params.h") ∧
          BlockIs env (env.value "Kernel_traits.kNWarps" * 32) ∧
          (split ↔ 1 < Nsplit))

/-- The shapes of the inputs of the layout in order, its scalars, its conditions and the grid and block
sizes included. -/
def splitForwardInputs (B Hk G D : ℕ) (seqlen_q : Fin B → ℕ) (Ln Cap Ro R2 : ℕ) : List Spec.Shape :=
  [.dim B fun b => dims [seqlen_q b, Hk * G, D], dims [B], dims [B], dims [B], dims [B, Cap]] ++
  scalars 4 ++
  [dims [B, Hk * G], dims [B, Ln, Hk, D], dims [B, Ln, Hk, D], dims [Ro, R2], dims [Ro, R2]] ++
  scalars 1 ++ [dims [B, Cap, Hk, D], dims [B, Cap, Hk, D]] ++ scalars 34 ++
  [dims [B], dims [B], dims [B], dims [B], dims [B]] ++ scalars 7 ++ [dims [B, Cap]] ++
  scalars 13 ++ [dims [3], dims [3]] ++ scalars 1

/-- The shapes of its outputs. -/
def splitForwardOutputs (B Hk G D : ℕ) (seqlen_q : Fin B → ℕ) (Cap Nsplit : ℕ) (appends : Bool) :
    List Spec.Shape :=
  (.dim Nsplit fun _ => .dim B fun b => dims [Hk * G, seqlen_q b, D]) ::
    (if 1 < Nsplit then .dim Nsplit fun _ => .dim B fun b => dims [Hk * G, seqlen_q b]
      else .dim B fun b => dims [Hk * G, seqlen_q b]) ::
    if appends then [dims [B, Cap, Hk, D], dims [B, Cap, Hk, D]] else []

/-- Where the split kernel reads its inputs, keeps the cache and writes. With several splits it writes
each split's output and log-sum-exp for combine, with one split the final ones. The cache is an output
exactly when the kernel appends. -/
abbrev SplitForwardLayout (B Hk G D : ℕ) (seqlen_q : Fin B → ℕ) (Ln Cap Ro R2 Nsplit : ℕ) (appends : Bool)
    (layout : Shared.LayoutOf (flash_fwd_splitkv_kernel_spec (𝕜 := ℝ) B Hk G D seqlen_q Ln Cap Ro R2 Nsplit appends)) : Prop :=
  let spec := flash_fwd_splitkv_kernel_spec (𝕜 := ℝ) B Hk G D seqlen_q Ln Cap Ro R2 Nsplit appends
  Shaped layout (splitForwardInputs B Hk G D seqlen_q Ln Cap Ro R2)
      (splitForwardOutputs B Hk G D seqlen_q Cap Nsplit appends) ∧
    ∀ (env : SourceEnv) (cache) (input),
      let outcome : Outcome _ _ _ := ⟨cache, input, spec.f_machine cache input, spec.f_math cache input⟩
      let newOffset (b : Fin B) (g : Fin Hk) (d : Fin D) (r : Fin Ln) (name : String) : ℤ :=
        b * env.value (name ++ "_batch_stride") +
        r * env.value (name ++ "_row_stride") + g * env.value (name ++ "_head_stride") + d
      let splitRow (s : Fin Nsplit) (b : Fin B) (i : Fin (seqlen_q b)) (h : Fin (Hk * G)) : ℤ :=
        ((s * env.value "params.b" + b) * env.value "params.h" + h) * env.value "params.seqlen_q" + i
      let splits := if env.value "Split" ≠ 0 then env.value "params.num_splits" else 1
      let blockN := env.value "Kernel_traits.kBlockN"
      (∀ b : Fin B,
        Derives layout env cache input [b] (seqlen_q b)
          (problemLength env "params.cu_seqlens_q" "params.seqlen_q" b)) ∧
      (∀ b : Fin B,
        Derives layout env cache input [b] (input.cache_seqlens b)
          ((if env.value "params.seqused_k" ≠ 0 then env.array "params.seqused_k" b
            else if env.value "params.cu_seqlens_k" ≠ 0 then
              if env.value "params.is_seqlens_k_cumulative" ≠ 0 then
                env.array "params.cu_seqlens_k" (b + 1) - env.array "params.cu_seqlens_k" b
              else env.array "params.cu_seqlens_k" b
            else env.value "params.seqlen_k") - leftPadding env b)) ∧
      (∀ b : Fin B,
        Derives layout env cache input [b] (input.leftpad_k b) (leftPadding env b)) ∧
      Derives layout env cache input [] Nsplit splits ∧
      Derives layout env cache input [] input.splitLen
        (((env.value "params.seqlen_k" + blockN - 1).tdiv blockN + splits - 1).tdiv splits * blockN) ∧
      Passes layout cache input "params.scale_softmax" input.scale_softmax ∧
      Passes layout cache input "params.softcap" input.softcap ∧
      Passes layout cache input "params.window_size_left" input.window_size_left ∧
      Passes layout cache input "params.window_size_right" input.window_size_right ∧
      Passes layout cache input "Append_KV" appends ∧
      Passes layout cache input "params.is_rotary_interleaved"
        (input.rotary.map fun table => table.interleaved) ∧
      (∀ (b : Fin B) (h : Fin (Hk * G)),
        Reads layout env cache input [b, h] (input.alibi_slopes.map fun slopes => slopes b h)
          (env.value "params.alibi_slopes_ptr")
          (b * env.value "params.alibi_slopes_batch_stride" + h)) ∧
      (∀ (p : Fin Ro) (c : Fin R2),
        Reads layout env cache input [p, c] (input.rotary.map fun table => table.cos p c)
          (env.value "params.rotary_cos_ptr") (p * (env.value "params.rotary_dim").tdiv 2 + c)) ∧
      (∀ (p : Fin Ro) (c : Fin R2),
        Reads layout env cache input [p, c] (input.rotary.map fun table => table.sin p c)
          (env.value "params.rotary_sin_ptr") (p * (env.value "params.rotary_dim").tdiv 2 + c)) ∧
      (∀ (b : Fin B) (i : Fin (seqlen_q b)) (h : Fin (Hk * G)) (d : Fin D),
        Reads layout env cache input [b, i, h, d] (input.q b i h d) (env.value "params.q_ptr")
          (rowOffset env "params.q" "params.cu_seqlens_q" b i h + d)) ∧
      (∀ (b : Fin B) (g : Fin Hk) (d : Fin D) (r : Fin Ln),
        Reads layout env cache input [b, r, g, d] (input.knew b r g d) (env.value "params.knew_ptr")
          (newOffset b g d r "params.knew")) ∧
      (∀ (b : Fin B) (g : Fin Hk) (d : Fin D) (r : Fin Ln),
        Reads layout env cache input [b, r, g, d] (input.vnew b r g d) (env.value "params.vnew_ptr")
          (newOffset b g d r "params.vnew")) ∧
      (∀ (b : Fin B) (g : Fin Hk) (d : Fin D) (row : Fin Cap),
        Reads layout env cache input [b, row, g, d] (cache.k b row g d) (env.value "params.k_ptr")
          (cacheOffset env "params.k" b row g d)) ∧
      (∀ (b : Fin B) (g : Fin Hk) (d : Fin D) (row : Fin Cap),
        Reads layout env cache input [b, row, g, d] (cache.v b row g d) (env.value "params.v_ptr")
          (cacheOffset env "params.v" b row g d)) ∧
      (∀ (s : Fin Nsplit) (b : Fin B) (i : Fin (seqlen_q b)) (h : Fin (Hk * G)) (d : Fin D),
        Writes layout env outcome [s, b, h, i, d] (outcome.output.oaccum s b h i d)
          (if env.value "Split" ≠ 0 then env.value "params.oaccum_ptr" else env.value "params.o_ptr")
          (if env.value "Split" ≠ 0 then splitRow s b i h * env.value "params.d_rounded" + d
            else rowOffset env "params.o" "params.cu_seqlens_q" b i h + d)
          { tolerance := some (.byFormat [(.fp32, .intermediate), (.bf16, .scaled (5 / 100) (1 / 100000)),
            (.fp16, .scaled (1 / 1000) (1 / 100000))]) }
          (some (outputMagnitude (cacheProblem cache input b) (SeesInSplit cache input s b i) h i d))) ∧
      (∀ (s : Fin Nsplit) (b : Fin B) (i : Fin (seqlen_q b)) (h : Fin (Hk * G)),
        1 < Nsplit → Writes layout env outcome [s, b, h, i] (outcome.output.softmax_lseaccum s b h i)
          (env.value "params.softmax_lseaccum_ptr") (splitRow s b i h) { tolerance := some logSumTolerance }) ∧
      (∀ (b : Fin B) (i : Fin (seqlen_q b)) (h : Fin (Hk * G)),
        Nsplit ≤ 1 → Writes layout env outcome [b, h, i] (outcome.output.softmax_lse b h i)
          (env.value "params.softmax_lse_ptr") (logSumOffset env b h i)
          { tolerance := some logSumTolerance }) ∧
      (∀ (b : Fin B) (g : Fin Hk) (d : Fin D) (row : Fin Cap),
        appends = true →
          Writes layout env outcome [b, row, g, d] (outcome.state.k b row g d)
            (env.value "params.k_ptr") (cacheOffset env "params.k" b row g d)
            { tolerance := some (.byFormat [(.bf16, .allclose (1 / 100000) (16 / 1000)),
              (.fp16, .allclose (1 / 1000) (1 / 1000))]) } ∧
          Writes layout env outcome [b, row, g, d] (outcome.state.v b row g d)
            (env.value "params.v_ptr") (cacheOffset env "params.v" b row g d))

def SplitForwardLayoutExpected : Prop :=
  ∀ (B Hk G D : ℕ) (seqlen_q : Fin B → ℕ) (Ln Cap Ro R2 Nsplit : ℕ) (appends : Bool),
    let spec := flash_fwd_splitkv_kernel_spec (𝕜 := ℝ) B Hk G D seqlen_q Ln Cap Ro R2 Nsplit appends
    ∃ layout, spec.Layout = some layout ∧ SplitForwardLayout B Hk G D seqlen_q Ln Cap Ro R2 Nsplit appends layout

/-! ### `flash_fwd_splitkv_combine_kernel` -/

/-- The splits' outputs weighted by the softmax of their log-sum-exps. A split at `-∞` has no weight,
and a row with only such splits gets `0` and `-∞`. -/
def CombineExpected : Prop :=
  ∀ (Nsplit B H D Lq : ℕ) (input) (b : Fin B) (h : Fin H) (i : Fin Lq),
    let output := (flash_fwd_splitkv_combine_kernel_spec (𝕜 := ℝ) Nsplit B H D Lq).f_math () input
    let present := fun s => input.softmax_lseaccum s b h i ≠ ⊥
    let logSum := fun s => WithBot.unbotD 0 (input.softmax_lseaccum s b h i)
    (∀ d, output.o b i h d = ∑ s, attentionWeight present logSum s * input.oaccum s b h i d) ∧
    output.softmax_lse b h i = attentionLogSum present logSum

/-- Split outputs within six standard deviations, and log-sum-exps, where finite, within what scores
of such inputs give: `±256 * 36`, less an ALiBi bias of up to `0.3` a position, plus `log` of the
number of keys. -/
def CombinePreExpected : Prop :=
  ∀ (Nsplit B H D Lq : ℕ) (input),
    (flash_fwd_splitkv_combine_kernel_spec (𝕜 := ℝ) Nsplit B H D Lq).Pre () input ↔
      (∀ s b h i d, |input.oaccum s b h i d| ≤ 6) ∧
      ∀ s b h i (x : ℝ), input.softmax_lseaccum s b h i = x → -(242712 / 5) ≤ x ∧ x ≤ 9228

/-- Combine runs one block for each tile of the rows of all heads and problems, for several splits. -/
def CombineLaunchExpected : Prop :=
  ∀ (Nsplit B H D Lq : ℕ),
    ∃ layout, (flash_fwd_splitkv_combine_kernel_spec (𝕜 := ℝ) Nsplit B H D Lq).Layout = some layout ∧
      layout.inputs.length = 15 ∧
      ∀ (env : SourceEnv) (input), Launches layout env () input ↔
        env.value "params.b" = B ∧ env.value "params.h" = H ∧ env.value "params.d" = D ∧
        env.value "params.seqlen_q" = Lq ∧ env.value "params.num_splits" = Nsplit ∧
        HeadRounded env ∧ HeadHeld env ∧
        PointersAligned env ["params.o_ptr", "params.oaccum_ptr"] ∧ StridesAligned env ["params.o"] ∧
        AtMostOne env ["params.unpadded_lse", "params.seqlenq_ngroups_swapped"] ∧
        (1 < env.value "params.num_splits" ∧
          env.value "params.num_splits" ≤ 2 ^ (env.value "Log_max_splits").toNat) ∧
        GridIs env (tileCount (env.value "params.b" * env.value "params.h" * env.value "params.seqlen_q")
          (env.value "kBlockM")) 1 1 ∧
        BlockIs env (env.value "Kernel_traits.kNWarps" * 32)

/-- The shapes of the inputs of the layout in order, its scalars, its conditions and the grid and block
sizes included. -/
def combineInputs (Nsplit B H D Lq : ℕ) : List Spec.Shape :=
  [dims [Nsplit, B, H, Lq, D], dims [Nsplit, B, H, Lq]] ++ scalars 11 ++ [dims [3], dims [3]]

/-- The shapes of its outputs. -/
def combineOutputs (B H D Lq : ℕ) : List Spec.Shape :=
  [dims [B, Lq, H, D], dims [B, H, Lq]]

/-- Where combine reads the splits, as the split kernel writes them, and writes the output. -/
abbrev CombineLayout (Nsplit B H D Lq : ℕ)
    (layout : Shared.LayoutOf (flash_fwd_splitkv_combine_kernel_spec (𝕜 := ℝ) Nsplit B H D Lq)) : Prop :=
  let spec := flash_fwd_splitkv_combine_kernel_spec (𝕜 := ℝ) Nsplit B H D Lq
  Shaped layout (combineInputs Nsplit B H D Lq) (combineOutputs B H D Lq) ∧
    ∀ (env : SourceEnv) (input),
      let outcome : Outcome _ _ _ := ⟨(), input, (), spec.f_math () input⟩
      let rows := env.value "params.seqlen_q"
      let splitRow (s : Fin Nsplit) (b : Fin B) (h : Fin H) (i : Fin Lq) : ℤ :=
        ((s * env.value "params.b" + b) * env.value "params.h" + h) * rows + i
      Passes layout () input "params.num_splits" Nsplit ∧
      (∀ (s : Fin Nsplit) (b : Fin B) (h : Fin H) (i : Fin Lq) (d : Fin D),
        Reads layout env () input [s, b, h, i, d] (input.oaccum s b h i d)
          (env.value "params.oaccum_ptr") (splitRow s b h i * env.value "params.d_rounded" + d)) ∧
      (∀ (s : Fin Nsplit) (b : Fin B) (h : Fin H) (i : Fin Lq),
        Reads layout env () input [s, b, h, i] (input.softmax_lseaccum s b h i)
          (env.value "params.softmax_lseaccum_ptr") (splitRow s b h i)) ∧
      (∀ (b : Fin B) (h : Fin H) (i : Fin Lq) (d : Fin D),
        Writes layout env outcome [b, i, h, d] (outcome.output.o b i h d) (env.value "params.o_ptr")
          (b * env.value "params.o_batch_stride" + i * env.value "params.o_row_stride" +
            h * env.value "params.o_head_stride" + d) { tolerance := some (castTolerance (16 / 1000)) }
          (some (∑ s, attentionWeight (fun s => input.softmax_lseaccum s b h i ≠ ⊥)
            (fun s => WithBot.unbotD 0 (input.softmax_lseaccum s b h i)) s * |input.oaccum s b h i d|))) ∧
      (∀ (b : Fin B) (h : Fin H) (i : Fin Lq),
        Writes layout env outcome [b, h, i] (outcome.output.softmax_lse b h i)
          (env.value "params.softmax_lse_ptr")
          (if env.value "params.seqlenq_ngroups_swapped" ≠ 0 then
            (h * rows + i) * env.value "params.b" + b
          else if env.value "params.unpadded_lse" ≠ 0 then (h * env.value "params.b" + b) * rows + i
          else (b * env.value "params.h" + h) * rows + i)
          { tolerance := some (.allclose (1 / 100000) (13 / 10000000)) })

def CombineLayoutExpected : Prop :=
  ∀ (Nsplit B H D Lq : ℕ),
    let spec := flash_fwd_splitkv_combine_kernel_spec (𝕜 := ℝ) Nsplit B H D Lq
    ∃ layout, spec.Layout = some layout ∧ CombineLayout Nsplit B H D Lq layout

end AMDGPU.Shared.Flash2
