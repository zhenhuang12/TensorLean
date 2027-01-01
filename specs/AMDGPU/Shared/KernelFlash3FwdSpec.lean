import AMDGPU.Shared.KernelFlash3BwdSpec
import CUDA.flash_attention_3.src.hopper.flash_fwd_kernel_sm90
import CUDA.flash_attention_3.src.hopper.flash_fwd_combine_kernel

/-!
Expected behaviour of the FlashAttention-3 forward and of the kernel that combines its splits, with
their layouts, written without importing proofs.
-/

noncomputable section

namespace AMDGPU.Shared.Flash3

open Spec CUDA.flash_attention_3.src.hopper
open flash_fwd_kernel_sm90 flash_fwd_combine_kernel

/-! ### `FlashAttnFwdCombine` -/

/-- A problem of several splits gets the outputs of its splits, weighted by the softmax of their
log-sum-exps. A split at `-∞` has no weight, and a row with only such splits gets `0` and `-∞`. -/
def CombineExpected : Prop :=
  ∀ (B H Dv : ℕ) (seqlen_q numSplits : Fin B → ℕ) (state) (input) (b : Fin B) (h : Fin H)
    (i : Fin (seqlen_q b)),
    let after := (FlashAttnFwdCombine_spec (𝕜 := ℝ) B H Dv seqlen_q numSplits).f_machine state input
    let present := fun s => input.softmax_lseaccum b s h i ≠ ⊥
    let logSum := fun s => WithBot.unbotD 0 (input.softmax_lseaccum b s h i)
    1 < numSplits b →
    (∀ e, after.o b i h e = ∑ s, attentionWeight present logSum s * input.oaccum b s h i e) ∧
    after.softmax_lse b h i = attentionLogSum present logSum

/-- A problem of one split was written by the forward itself, and is kept. -/
def CombineKeepExpected : Prop :=
  ∀ (B H Dv : ℕ) (seqlen_q numSplits : Fin B → ℕ) (state) (input) (b : Fin B) (h : Fin H)
    (i : Fin (seqlen_q b)),
    let after := (FlashAttnFwdCombine_spec (𝕜 := ℝ) B H Dv seqlen_q numSplits).f_machine state input
    numSplits b ≤ 1 →
    (∀ e, after.o b i h e = state.o b i h e) ∧ after.softmax_lse b h i = state.softmax_lse b h i

open Classical in
/-- What the rounding errors of the combined output are relative to: the splits' outputs weighted by
their magnitudes. A problem of one split is not combined. -/
def combinedMagnitude {B H Dv : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    (input : FlashAttnFwdCombine_In ℝ B H Dv seqlen_q numSplits) (b : Fin B) (i : Fin (seqlen_q b))
    (h : Fin H) (e : Fin Dv) : ℝ :=
  if 1 < numSplits b then
    ∑ s, attentionWeight (fun s => input.softmax_lseaccum b s h i ≠ ⊥)
      (fun s => WithBot.unbotD 0 (input.softmax_lseaccum b s h i)) s * |input.oaccum b s h i e|
  else 0

def CombineMagnitudeExpected : Prop :=
  ∀ (B H Dv : ℕ) (seqlen_q numSplits : Fin B → ℕ)
    (input : FlashAttnFwdCombine_In ℝ B H Dv seqlen_q numSplits) (b : Fin B) (i : Fin (seqlen_q b))
    (h : Fin H) (e : Fin Dv), input.scale b i h e = combinedMagnitude input b i h e

/-- Split outputs within six standard deviations, finite log-sum-exps within what such queries and
keys give for a head of 256, and a batch whose search by 32 stays an `int`. -/
def CombinePreExpected : Prop :=
  ∀ (B H Dv : ℕ) (seqlen_q numSplits : Fin B → ℕ) (state) (input),
    (FlashAttnFwdCombine_spec (𝕜 := ℝ) B H Dv seqlen_q numSplits).Pre state input ↔
      B ≤ 2147483616 ∧ (∀ b s h i e, |input.oaccum b s h i e| ≤ 6) ∧
      ∀ b s h i (x : ℝ), input.softmax_lseaccum b s h i = x → -576 ≤ x ∧ x ≤ 585

/-- The rows of problem `b` in `cuSeqlens`, else `length`. -/
def problemLengthOf (env : SourceEnv) (cuSeqlens : String) (length : ℤ) (b : ℕ) : ℤ :=
  if env.value cuSeqlens ≠ 0 then env.array cuSeqlens (b + 1) - env.array cuSeqlens b else length

/-- The problem that entry `b` of the launch stands for. -/
def batchIndex (env : SourceEnv) (b : ℕ) : ℤ :=
  if env.value "params.varlen_batch_idx_ptr" ≠ 0 then env.array "params.varlen_batch_idx_ptr" b else b

/-- The first element of a problem: by its first row when varlen, else by the problem's stride. -/
def combineStart (env : SourceEnv) (b : ℕ) (rowStride problemStride : ℤ) : ℤ :=
  if env.value "Varlen" ≠ 0 then
    if env.value "params.cu_seqlens" ≠ 0 then
      env.array "params.cu_seqlens" (batchIndex env b) * rowStride
    else 0
  else batchIndex env b * problemStride

/-- `pointer` is aligned to 16 bytes and the strides at `dimensions` are whole copies. -/
def CopiesAligned (env : SourceEnv) (tensor : String) (dimensions : List ℤ) : Prop :=
  (env.value ("params.ptr_" ++ tensor)).tmod 16 = 0 ∧ ∀ k ∈ dimensions,
    (env.array ("params.stride_" ++ tensor) k).tmod (env.value "kGmemElemsPerLoad") = 0

/-- The variable-length scheduler gets the kernel's own arrays, heads and batch. -/
def CombineSchedule (env : SourceEnv) : Prop :=
  let heads := env.value "scheduler_params.num_heads"
  let keyHeads := env.value "scheduler_params.num_heads_kv"
  let order := env.value "scheduler_params.algo"
  env.value "Varlen" ≠ 0 →
    env.value "scheduler_params.b" = env.value "params.b" ∧
    heads = env.array "params.shape_LSE_partial" 2 ∧ 0 < keyHeads ∧ heads.tmod keyHeads = 0 ∧
    env.value "scheduler_params.pack_gqa" ≤ 1 ∧
    env.value "scheduler_params.cu_seqlens_q" = env.value "params.cu_seqlens" ∧
    env.value "scheduler_params.seqused_q" = env.value "params.seqused" ∧
    env.value "scheduler_params.prepare_seqlen_q_ptr" = 0 ∧
    env.value "scheduler_params.varlen_batch_idx_ptr" = env.value "params.varlen_batch_idx_ptr" ∧
    0 ≤ order ∧ order ≤ 1

/-- Combine runs one block for each tile of the rows of all heads, tile of columns, and problem. With
variable lengths the problems' tiles may follow each other in one dimension instead. -/
def CombineLaunchExpected : Prop :=
  ∀ (B H Dv : ℕ) (seqlen_q numSplits : Fin B → ℕ),
    ∃ layout, (FlashAttnFwdCombine_spec (𝕜 := ℝ) B H Dv seqlen_q numSplits).Layout = some layout ∧
      layout.inputs.length = 33 ∧
      ∀ (env : SourceEnv) (state) (input),
        let varlen := env.value "Varlen" ≠ 0
        let given (name : String) := env.value ("params." ++ name) ≠ 0
        let start := env.array "params.cu_seqlens"
        let used := env.array "params.seqused"
        let order := env.array "params.varlen_batch_idx_ptr"
        let splits := env.array "params.num_splits_dynamic_ptr"
        let partial_ := env.array "params.shape_LSE_partial"
        let columns := env.array "params.shape_O_partial" 1
        let rowTiles := tileCount (partial_ 0 * partial_ 2) (env.value "kBlockM")
        let standard := env.value "scheduler_params.algo" = 0
        Launches layout env state input ↔
          (∀ b : Fin B, (if varlen then
              if given "seqused" then used (batchIndex env b)
              else if given "cu_seqlens" then
                start (batchIndex env b + 1) - start (batchIndex env b)
              else partial_ 0
            else partial_ 0) = seqlen_q b) ∧
          (∀ b : Fin B, (if given "num_splits_dynamic_ptr" then splits b else partial_ 1) =
            numSplits b) ∧
          env.value "params.b" = B ∧ partial_ 2 = H ∧ columns = Dv ∧
          columns.tmod 4 = 0 ∧ CopiesAligned env "O_partial" [0, 2, 3, 4] ∧
          CopiesAligned env "O" [0, 2, 3] ∧ partial_ 1 ≤ env.value "kMaxSplits" ∧
          (∀ b : Fin B, given "num_splits_dynamic_ptr" → 1 ≤ splits b ∧ splits b ≤ partial_ 1) ∧
          (if varlen then env.value "params.cu_seqlens" = 0 → given "seqused"
            else Unused env ["params.cu_seqlens", "params.seqused"]) ∧
          (varlen → given "cu_seqlens") ∧
          IntArray env "params.cu_seqlens" (B + 1) ∧ IntArray env "params.seqused" B ∧
          IntArray env "params.num_splits_dynamic_ptr" B ∧
          IntArray env "params.varlen_batch_idx_ptr" B ∧
          (∀ b : Fin B, (given "cu_seqlens" → 0 ≤ start b ∧ start b ≤ start (b + 1)) ∧
            (given "seqused" → 0 ≤ used b)) ∧
          (∀ b : Fin B, given "cu_seqlens" → given "seqused" → used b ≤ start (b + 1) - start b) ∧
          (∀ b : Fin B, given "cu_seqlens" → start (b + 1) ≤ partial_ 0) ∧
          (∀ b : Fin B, given "varlen_batch_idx_ptr" → 0 ≤ order b ∧ order b < B) ∧
          (∀ b b' : Fin B, given "varlen_batch_idx_ptr" → order b = order b' → (b : ℤ) = b') ∧
          env.value "params.semaphore_to_reset" = 0 ∧
          env.value "params.seqlen_divmod.divisor" = partial_ 0 ∧
          FastDivisor env "params.seqlen_divmod" ∧ partial_ 0 * partial_ 2 < 2 ^ 31 ∧
          CombineSchedule env ∧
          (∀ b : Fin B, varlen → standard →
            (if given "seqused" then used (batchIndex env b)
              else start (batchIndex env b + 1) - start (batchIndex env b)) * partial_ 2 ≤
              env.value "gridDim.x" * env.value "kBlockM") ∧
          GridIs env
            (if varlen then
              if standard then env.value "gridDim.x" else rowTiles + env.value "params.b"
            else rowTiles)
            (tileCount columns (env.value "kBlockK"))
            (if varlen then if env.value "scheduler_params.algo" = 1 then 1 else env.value "params.b"
            else env.value "params.b") ∧
          BlockIs env (env.value "MaxThreadsPerBlock")

/-- The output is stored to its format's error of its magnitude. -/
def combineTolerance : Tolerance :=
  .byFormat [(.bf16, .scaled (16 / 1000) (1 / 100000)), (.fp16, .scaled (1 / 1000) (1 / 100000)),
    (.fp32, .scaled (24 / 1000000) (32 / 10000000000))]

/-- The shapes of the inputs of the layout in order, its scalars, its conditions and the grid and block
sizes included. -/
def combineInputs (B H Dv : ℕ) (seqlen_q numSplits : Fin B → ℕ) : List Spec.Shape :=
  [.dim B fun b => dims [numSplits b, H, seqlen_q b, Dv],
   .dim B fun b => dims [numSplits b, H, seqlen_q b], dims [B], dims [B]] ++ scalars 7 ++
  [dims [B]] ++ scalars 6 ++ [dims [B], dims [B], dims [B], dims [B], dims [B, B]] ++ scalars 5 ++
  [dims [B], dims [3], dims [3], .dim B fun b => dims [seqlen_q b, H, Dv],
   .dim B fun b => dims [H, seqlen_q b]]

/-- The shapes of its outputs. -/
def combineOutputs (B H Dv : ℕ) (seqlen_q : Fin B → ℕ) : List Spec.Shape :=
  [.dim B fun b => dims [seqlen_q b, H, Dv], .dim B fun b => dims [H, seqlen_q b]]

/-- Where combine reads the splits and writes the combined output. -/
abbrev CombineLayout (B H Dv : ℕ) (seqlen_q numSplits : Fin B → ℕ)
    (layout : Shared.LayoutOf (FlashAttnFwdCombine_spec (𝕜 := ℝ) B H Dv seqlen_q numSplits)) : Prop :=
  let spec := FlashAttnFwdCombine_spec (𝕜 := ℝ) B H Dv seqlen_q numSplits
  Shaped layout (combineInputs B H Dv seqlen_q numSplits) (combineOutputs B H Dv seqlen_q) ∧
    ∀ (env : SourceEnv) (state) (input),
      let outcome : Outcome _ _ _ := ⟨state, input, spec.f_machine state input, ()⟩
      let stride (tensor : String) (k : ℤ) := env.array ("params.stride_" ++ tensor) k
      let index (b : Fin B) := batchIndex env b
      let length := env.array "params.shape_LSE_partial" 0
      let output (b : Fin B) (h : Fin H) (i : Fin (seqlen_q b)) (e : Fin Dv) :=
        combineStart env b (stride "O" 0) (stride "O" 3) + i * stride "O" 0 +
        h * stride "O" 2 + e
      let logSum (b : Fin B) (h : Fin H) (i : Fin (seqlen_q b)) :=
        combineStart env b 1 (stride "LSE" 2) + i + h * stride "LSE" 1
      (∀ b : Fin B,
        Derives layout env state input [b] (numSplits b)
          (if env.value "params.num_splits_dynamic_ptr" ≠ 0 then
            env.array "params.num_splits_dynamic_ptr" b
          else env.array "params.shape_LSE_partial" 1)) ∧
      (∀ b : Fin B,
        Derives layout env state input [b] (seqlen_q b)
          (if env.value "Varlen" ≠ 0 then
            if env.value "params.seqused" ≠ 0 then env.array "params.seqused" (index b)
            else if env.value "params.cu_seqlens" ≠ 0 then
              env.array "params.cu_seqlens" (index b + 1) - env.array "params.cu_seqlens" (index b)
            else length
          else length)) ∧
      (∀ (b : Fin B) (s : Fin (numSplits b)) (h : Fin H) (i : Fin (seqlen_q b)) (e : Fin Dv),
        Reads layout env state input [b, s, h, i, e] (input.oaccum b s h i e)
          (env.value "params.ptr_O_partial")
          (s * stride "O_partial" 2 +
            combineStart env b (stride "O_partial" 0) (stride "O_partial" 4) +
            i * stride "O_partial" 0 + h * stride "O_partial" 3 + e)) ∧
      (∀ (b : Fin B) (s : Fin (numSplits b)) (h : Fin H) (i : Fin (seqlen_q b)),
        Reads layout env state input [b, s, h, i] (input.softmax_lseaccum b s h i)
          (env.value "params.ptr_LSE_partial")
          (s * stride "LSE_partial" 1 + h * stride "LSE_partial" 2 + i +
            combineStart env b 1 (stride "LSE_partial" 3))) ∧
      (∀ (b : Fin B) (h : Fin H) (i : Fin (seqlen_q b)) (e : Fin Dv),
        Reads layout env state input [b, i, h, e] (state.o b i h e) (env.value "params.ptr_O") (output b h i e)) ∧
      (∀ (b : Fin B) (h : Fin H) (i : Fin (seqlen_q b)),
        Reads layout env state input [b, h, i] (state.softmax_lse b h i) (env.value "params.ptr_LSE")
          (logSum b h i)) ∧
      (∀ (b : Fin B) (h : Fin H) (i : Fin (seqlen_q b)) (e : Fin Dv),
        Writes layout env outcome [b, i, h, e] (outcome.state.o b i h e) (env.value "params.ptr_O")
          (output b h i e) { tolerance := some combineTolerance } (some (combinedMagnitude input b i h e))) ∧
      (∀ (b : Fin B) (h : Fin H) (i : Fin (seqlen_q b)),
        Writes layout env outcome [b, h, i] (outcome.state.softmax_lse b h i)
          (env.value "params.ptr_LSE") (logSum b h i)
          { tolerance := some (.allclose (1 / 100000) (1 / 100000)) })

def CombineLayoutExpected : Prop :=
  ∀ (B H Dv : ℕ) (seqlen_q numSplits : Fin B → ℕ),
    let spec := FlashAttnFwdCombine_spec (𝕜 := ℝ) B H Dv seqlen_q numSplits
    ∃ layout, spec.Layout = some layout ∧ CombineLayout B H Dv seqlen_q numSplits layout

/-! ### `FlashAttnFwdSm90` -/

/-- The sm90 kernel updates its state as the shared forward does. -/
def ForwardStateExpected : Prop :=
  ∀ (B Hk G D Dv Ro R2 : ℕ) (seqlen_q seqlen_k seqlen_knew numSplits : Fin B → ℕ) (state) (input),
    (FlashAttnFwdSm90_spec (𝕜 := ℝ) B Hk G D Dv Ro R2 seqlen_q seqlen_k seqlen_knew
      numSplits).f_machine state input = flash.batchForward input state

section Layout

variable (env : SourceEnv)

/-- Element `(j, h, d)` of a cache tensor of problem `b`: through the page table when there is one,
else by the problem's first row or by the cache's batch index. Keys start after the left padding. -/
def cacheOffset (stride : String) (b j g d : ℕ) : ℤ :=
  let given (name : String) := env.value ("mainloop." ++ name) ≠ 0
  let entry := if given "kv_batch_idx" then env.array "mainloop.kv_batch_idx" b else b
  let padding := if given "leftpad_k" then env.array "mainloop.leftpad_k" b else 0
  let page := env.array "mainloop.shape_K" 0
  if given "ptr_pagetable" then
    env.array "mainloop.ptr_pagetable"
        (entry * env.array "mainloop.stride_pagetable" 0 + (j + padding).tdiv page) *
      env.array stride 3 + (j + padding).tmod page * env.array stride 0 + g * env.array stride 2 + d
  else
    (if given "cu_seqlens_k" then env.array "mainloop.cu_seqlens_k" b * env.array stride 0
      else entry * env.array stride 3) +
    (if given "leftpad_k" then env.array "mainloop.leftpad_k" b * env.array stride 0 else 0) +
    j * env.array stride 0 + g * env.array stride 2 + d

/-- What a stored fp8 value is multiplied by: the scale of its problem and head, `1` without. -/
def descale (tensor : String) (b g : ℤ) : ℤ :=
  if env.value ("mainloop.ptr_" ++ tensor ++ "_descale") ≠ 0 then
    env.array ("mainloop.ptr_" ++ tensor ++ "_descale")
      (b * env.array ("mainloop.stride_" ++ tensor ++ "_descale") 0 +
        g * env.array ("mainloop.stride_" ++ tensor ++ "_descale") 1)
  else 1

/-- Problem `b` runs several splits: those of its own when they are given, else those of the launch. -/
def splitCount (b : ℕ) : ℤ :=
  if env.value "scheduler.num_splits_dynamic_ptr" ≠ 0 then
    env.array "scheduler.num_splits_dynamic_ptr" b
  else env.value "mainloop.num_splits"

/-- The splits of problem `b` are stored apart, for combine to read. A varlen problem of one split
goes straight to the output. -/
def StoresPartial (b : ℕ) : Prop :=
  env.value "Split" ≠ 0 ∧ (env.value "Varlen" = 0 ∨ 1 < splitCount env b)

instance (b : ℕ) : Decidable (StoresPartial env b) := inferInstanceAs (Decidable (_ ∧ _))

end Layout

/-- The values that decide which key blocks a query block visits. -/
structure SplitBlocks where
  causal : Bool
  isLocal : Bool
  /-- a query block holds the rows of all query heads of a key-value head -/
  packed : Bool
  blockM : ℕ
  blockN : ℕ
  queriesPerKey : ℕ
  left : ℤ
  right : ℤ
  chunk : ℕ

namespace SplitBlocks

variable (blocks : SplitBlocks) (seqlenQ seqlenK h i : ℕ)

/-- The query block of row `i` of head `h`. -/
def queryBlock : ℕ :=
  (if blocks.packed then i * blocks.queriesPerKey + h % blocks.queriesPerKey else i) / blocks.blockM

/-- The first and the last-plus-one row of that block. -/
def firstRow : ℕ :=
  let start := blocks.queryBlock h i * blocks.blockM
  if blocks.packed then start / blocks.queriesPerKey else start

def endRow : ℤ :=
  let stop : ℤ := (blocks.queryBlock h i + 1) * blocks.blockM
  if blocks.packed then (stop - 1).tdiv blocks.queriesPerKey + 1 else stop

/-- The last-plus-one key that the block's rows see: up to the aligned key of its last row, the
window to the right of it, inside the chunk of that aligned key. -/
def endKey : ℤ :=
  let aligned : ℤ := blocks.endRow h i + seqlenK - seqlenQ
  if blocks.isLocal then
    if 0 < blocks.chunk then
      min (aligned + blocks.right) ((aligned - 1) / blocks.chunk * blocks.chunk + blocks.chunk)
    else aligned + blocks.right
  else aligned

/-- The first key that the block's rows see. -/
def firstKey : ℤ :=
  let aligned : ℤ := blocks.firstRow h i + seqlenK - seqlenQ
  if 0 < blocks.chunk then max (aligned - blocks.left) (aligned / blocks.chunk * blocks.chunk)
  else aligned - blocks.left

/-- One past the last key block visited. -/
def endBlock : ℤ :=
  let all := (seqlenK + blocks.blockN - 1 : ℤ).tdiv blocks.blockN
  if blocks.causal ∨ blocks.isLocal then
    min all ((blocks.endKey seqlenQ seqlenK h i + blocks.blockN - 1).tdiv blocks.blockN)
  else all

/-- The first key block visited. -/
def firstBlock : ℤ :=
  if blocks.isLocal then max 0 ((blocks.firstKey seqlenQ seqlenK h i).tdiv blocks.blockN) else 0

/-- The split of key `j`: the visited key blocks are cut into runs of equal length, the last one
possibly shorter. A key of any other block counts to split `0`. -/
def split (splits j : ℕ) : ℤ :=
  let first := blocks.firstBlock seqlenQ seqlenK h i
  let stop := blocks.endBlock seqlenQ seqlenK h i
  let run := (stop - first + splits - 1).tdiv splits
  let block : ℤ := (j / blocks.blockN : ℕ)
  if first < stop ∧ 0 < run ∧ first ≤ block ∧ block < stop then (block - first).tdiv run else 0

end SplitBlocks

/-- The visited blocks of a launch, read from its variables. -/
def splitBlocks (env : SourceEnv) (blockM blockN queriesPerKey chunk : ℕ) : SplitBlocks where
  causal := env.value "Is_causal" ≠ 0
  isLocal := env.value "Is_local" ≠ 0
  packed := env.value "PackGQA" ≠ 0
  blockM := blockM
  blockN := blockN
  queriesPerKey := queriesPerKey
  left := env.value "mainloop.window_size_left"
  right := env.value "mainloop.window_size_right"
  chunk := chunk

/-- Inputs and cache within six standard deviations, queries times a softcap of up to 15 over 4, a
rotary table that covers its positions with entries up to `1`, and at most `2 ^ 20` queries and keys. -/
def ForwardPreExpected : Prop :=
  ∀ (B Hk G D Dv Ro R2 : ℕ) (seqlen_q seqlen_k seqlen_knew numSplits : Fin B → ℕ) (state) (input),
    (FlashAttnFwdSm90_spec (𝕜 := ℝ) B Hk G D Dv Ro R2 seqlen_q seqlen_k seqlen_knew
      numSplits).Pre state input ↔
      (∀ b, (input.problem state b).Valid) ∧
      (∀ b i h d, |input.q b i h d| ≤ 45 / 2) ∧
      (∀ qv ∈ input.qv, ∀ b i h e, |qv b i h e| ≤ 6) ∧
      (∀ b r g d, |input.knew b r g d| ≤ 6) ∧ (∀ b r g e, |input.vnew b r g e| ≤ 6) ∧
      (∀ b j g d, |state.k b j g d| ≤ 6) ∧ (∀ b j g e, |state.v b j g e| ≤ 6) ∧
      (1 / 12 ≤ input.softmax_scale_log2 ∧ input.softmax_scale_log2 ≤ 22) ∧
      (input.softcap_val = 0 → 1 / 12 ≤ input.softmax_scale_log2 ∧ input.softmax_scale_log2 ≤ 1 / 5) ∧
      (0 ≤ input.softcap_val ∧ input.softcap_val ≤ 1 / 15) ∧
      (∀ table ∈ input.rotary, ∀ p c, |table.cos p c| ≤ 1) ∧
      (∀ table ∈ input.rotary, ∀ p c, |table.sin p c| ≤ 1) ∧
      (∀ b, seqlen_q b ≤ 2 ^ 20) ∧ ∀ b, seqlen_k b ≤ 2 ^ 20

section ForwardLaunch

variable (env : SourceEnv)

/-- A variable of the mainloop, and size `k` of one of its shapes. -/
def loop (name : String) : ℤ := env.value ("mainloop." ++ name)
def size (tensor : String) (k : ℤ) : ℤ := env.array ("mainloop.shape_" ++ tensor) k

/-- The problems of the launch. -/
def problemCount : ℤ :=
  if env.value "Varlen" ≠ 0 then env.value "scheduler.num_batch" else size env "Q" 3

/-- The keys the cache can hold: its rows, or the pages of a problem times the rows of a page. -/
def cacheRows : ℤ :=
  if loop env "ptr_pagetable" ≠ 0 then size env "K" 0 * size env "pagetable" 1 else size env "K" 0

/-- The query heads of a key-value head. -/
def headRatio : ℤ := tileCount (size env "Q" 2) (size env "K" 2)

/-- The rows of keys in a tile. -/
def keyTile : ℤ := env.array "CollectiveMainloop.TileShape_MNK" 1

/-- The heads the tiles run over: the key-value heads when a tile packs their query heads. -/
def tiledHeads : ℤ := if env.value "PackGQA" ≠ 0 then size env "K" 2 else size env "Q" 2

/-- The tiles of queries of a head, in whole clusters. -/
def queryTiles : ℤ :=
  roundUp (tileCount (size env "Q" 0 * if env.value "PackGQA" ≠ 0 then headRatio env else 1)
    (env.value "kBlockM")) (env.array "CollectiveMainloop.ClusterShape" 0)

/-- The sizes of the new keys, of the cache and of its page table fit the queries. -/
def CacheShapes : Prop :=
  size env "K" 1 = size env "Q" 1 ∧ size env "K_new" 1 = size env "Q" 1 ∧
    size env "K_new" 2 = size env "K" 2 ∧
    (size env "K_new" 3 = if loop env "cu_seqlens_k_new" ≠ 0 then 1 else problemCount env) ∧
    (if loop env "ptr_pagetable" ≠ 0 then 0 < size env "K" 3
      else if loop env "cu_seqlens_k" ≠ 0 then size env "K" 3 = 1
      else if loop env "kv_batch_idx" ≠ 0 then 0 < size env "K" 3
      else size env "K" 3 = problemCount env) ∧
    if loop env "kv_batch_idx" ≠ 0 then 0 < size env "pagetable" 0
    else size env "pagetable" 0 = problemCount env

/-- The page table is an array of 4-byte integers inside the address space. -/
def PageTablePlaced : Prop :=
  let stride := env.array "mainloop.stride_pagetable" 0
  loop env "ptr_pagetable" ≠ 0 →
    (loop env "ptr_pagetable").tmod 4 = 0 ∧ 0 ≤ stride ∧
    loop env "ptr_pagetable" + ((size env "pagetable" 0 - 1) * stride + size env "pagetable" 1) ≤
      addressEnd

/-- Without causal, local, variable-length or split runs there is some key, and the count of key tiles
is computed without overflow. -/
def SomeKeys : Prop :=
  let keys := cacheRows env + if env.value "AppendKV" ≠ 0 then size env "K_new" 0 else 0
  if env.value "Varlen" ≠ 0 then True else if env.value "Split" ≠ 0 then True
  else if env.value "Is_causal" ≠ 0 then True else if env.value "Is_local" ≠ 0 then True
  else 0 < keys ∧ keys + keyTile env - 1 < 2 ^ 31

/-- A map of the mainloop is the tensor's: its pointer, the strides of its rows, heads and problems,
and the sizes with `columns` in the contiguous dimension. -/
def LoopMap (map tensor sizes : String) (columns : ℤ) : Prop :=
  let stride := env.array ("mainloop.stride_" ++ tensor)
  loop env ("tma_load_" ++ map) = loop env ("ptr_" ++ tensor) ∧
    MapStrides env ("mainloop.tma_load_" ++ map) [stride 0, stride 2, stride 3] ∧
    MapSizes env ("mainloop.tma_load_" ++ map)
      [columns, size env sizes 0, size env sizes 2, size env sizes 3]

/-- The map of the output, where the epilogue stores through one. -/
def OutputMap : Prop :=
  let stride := env.array "epilogue.stride_O"
  let shape := env.array "epilogue.shape_O"
  if env.value "Varlen" ≠ 0 then True else if env.value "Split" ≠ 0 then True
  else if env.value "PackGQA" ≠ 0 then True
  else env.value "epilogue.tma_store_O" = env.value "epilogue.ptr_O" ∧
    MapStrides env "epilogue.tma_store_O" [stride 0, stride 2, stride 3, stride 4] ∧
    MapSizes env "epilogue.tma_store_O" [shape 1, shape 0, shape 2, shape 3, shape 4]

/-- Without packed heads the packed shapes and strides are the plain ones. -/
def PlainWhenUnpacked : Prop :=
  let q := size env "Q"
  let o := env.array "epilogue.shape_O"
  let strideO := env.array "epilogue.stride_O"
  let strideLSE := env.array "epilogue.stride_LSE"
  if env.value "PackGQA" ≠ 0 then True
  else ShapeIs env "mainloop.shape_Q_packed" [q 0, q 1, q 2, q 3] ∧
    ShapeIs env "mainloop.shape_Qv_packed" [q 0, loop env "headdim_v", q 2, q 3] ∧
    ShapeIs env "epilogue.shape_O_packed" [o 0, o 1, o 2, o 3, o 4] ∧
    ShapeIs env "epilogue.shape_LSE_packed" [o 0, o 2, o 3, o 4] ∧
    env.array "epilogue.stride_O_packed" 0 = strideO 0 ∧
    EntriesFrom env "epilogue.stride_O_packed" 2 [strideO 2, strideO 3, strideO 4] ∧
    EntriesFrom env "epilogue.stride_LSE_packed" 1 [strideLSE 1, strideLSE 2, strideLSE 3]

/-- The window a build without a local window gets: every key for no mask, the keys up to the aligned
one for a causal mask. -/
def WindowOfBuild : Prop :=
  if env.value "Varlen" ≠ 0 then True else if env.value "AppendKV" ≠ 0 then True
  else if env.value "Is_causal" ≠ 0 then
    loop env "window_size_left" = cacheRows env - 1 ∧ loop env "window_size_right" = 0 ∧
      loop env "attention_chunk_divmod.divisor" = 0
  else if env.value "Is_local" ≠ 0 then True
  else loop env "window_size_left" = cacheRows env - 1 ∧
    loop env "window_size_right" = size env "Q" 0 - 1 ∧
    loop env "attention_chunk_divmod.divisor" = 0

/-- The head size of the build: `d` rounded up to one the host compiles. -/
def buildHead (d : ℤ) : ℤ :=
  if d ≤ 64 then 64 else if d ≤ 96 then 96 else if d ≤ 128 then 128 else if d ≤ 192 then 192 else 256

/-- The order of a causal or local run: longest tiles first, the heads and problems in sections that
fit the L2 cache. -/
def LongestFirst : Prop :=
  let sections := env.value "scheduler.l2_minor_divmod.divisor"
  let all := tiledHeads env * size env "Q" 3
  env.value "scheduler.head_divmod.divisor" = tiledHeads env ∧ 1 ≤ sections ∧
    env.value "scheduler.l2_major_divmod.divisor" =
      sections * env.value "scheduler.m_block_divmod.divisor" * loop env "num_splits" ∧
    env.value "scheduler.num_hb_quotient" = all.tdiv sections ∧
    (env.value "scheduler.l2_minor_residual_divmod.divisor" =
      if all.tmod sections = 0 then 1 else all.tmod sections) ∧
    env.value "scheduler.total_blocks" = env.value "scheduler.m_block_divmod.divisor" *
      loop env "num_splits" * tiledHeads env * size env "Q" 3

/-- The scheduler's fields: the metadata of a variable-length run, one block for every tile, split,
head and problem of a split run, else a persistent order of the tiles. -/
def ForwardSchedule : Prop :=
  let field (name : String) := env.value ("scheduler." ++ name)
  if env.value "Varlen" ≠ 0 then
    field "num_head" = tiledHeads env ∧
    field "qhead_per_khead" = (size env "Q" 2).tdiv (size env "K" 2) ∧
    field "seqlen" = size env "Q" 0 ∧ field "cu_seqlens" = loop env "cu_seqlens_q" ∧
    field "seqused" = loop env "seqused_q" ∧ field "num_m_blocks_ptr" ≠ 0 ∧
    (if env.value "Is_local" ≠ 0 then field "varlen_batch_idx_ptr" = 0
      else field "varlen_batch_idx_ptr" ≠ 0) ∧
    if env.value "Is_causal" ≠ 0 then field "num_nheads_in_l2_ptr" ≠ 0
    else if env.value "Is_local" ≠ 0 then field "num_nheads_in_l2_ptr" ≠ 0
    else field "num_nheads_in_l2_ptr" = 0
  else if env.value "Split" ≠ 0 then
    field "num_blocks" = queryTiles env ∧ field "num_head" = tiledHeads env ∧
    field "num_batch" = size env "Q" 3 ∧ field "num_splits" = loop env "num_splits" ∧
    field "qhead_per_khead" = (size env "Q" 2).tdiv (size env "K" 2) ∧
    field "seqlen" = size env "Q" 0 ∧
    field "nsplits_divmod.divisor" = loop env "num_splits" ∧
    Unused env ["scheduler.cu_seqlens", "scheduler.seqused", "scheduler.num_splits_dynamic_ptr"]
  else
    field "m_block_divmod.divisor" = queryTiles env ∧
    if env.value "Is_causal" ≠ 0 then LongestFirst env
    else if env.value "Is_local" ≠ 0 then LongestFirst env
    else field "head_divmod.divisor" = tiledHeads env * loop env "num_splits" ∧
      field "nsplits_divmod.divisor" = loop env "num_splits" ∧
      field "total_blocks" =
        field "m_block_divmod.divisor" * field "head_divmod.divisor" * size env "Q" 3

/-- The divisors of the scheduler that runs. -/
def ScheduleDivisors : Prop :=
  let sections := ["scheduler.l2_minor_divmod", "scheduler.l2_major_divmod",
    "scheduler.l2_minor_residual_divmod"]
  if env.value "Varlen" ≠ 0 then True
  else if env.value "Split" ≠ 0 then FastDivisor env "scheduler.nsplits_divmod"
  else FastDivisors env ["scheduler.m_block_divmod", "scheduler.head_divmod"] ∧
    if env.value "Is_causal" ≠ 0 then FastDivisors env sections
    else if env.value "Is_local" ≠ 0 then FastDivisors env sections
    else FastDivisor env "scheduler.nsplits_divmod"

/-- What a variable-length run finds at position `p` of the scheduler's metadata: a problem of the
batch, its tiles of queries, and how many of its heads fit the L2 cache. -/
def positionProblem (p : ℕ) : ℤ :=
  if env.value "scheduler.varlen_batch_idx_ptr" ≠ 0 then env.array "scheduler.varlen_batch_idx_ptr" p
  else p

def positionTiles (p : ℕ) : ℤ :=
  let problem := positionProblem env p
  let rows := if loop env "seqused_q" ≠ 0 then env.array "mainloop.seqused_q" problem
    else if loop env "cu_seqlens_q" ≠ 0 then
      env.array "mainloop.cu_seqlens_q" (problem + 1) - env.array "mainloop.cu_seqlens_q" problem
    else size env "Q" 0
  tileCount (if env.value "PackGQA" ≠ 0 then rows * (size env "Q" 2).tdiv (size env "K" 2) else rows)
    (env.value "kBlockM")

end ForwardLaunch

/-- The forward launches one block for each processor, which takes tiles in the scheduler's order, or
one block for each tile, split, head and problem of a split run. -/
def ForwardLaunchExpected : Prop :=
  ∀ (B Hk G D Dv Ro R2 : ℕ) (seqlen_q seqlen_k seqlen_knew numSplits : Fin B → ℕ),
    ∃ layout, (FlashAttnFwdSm90_spec (𝕜 := ℝ) B Hk G D Dv Ro R2 seqlen_q seqlen_k seqlen_knew
        numSplits).Layout = some layout ∧ layout.inputs.length = 75 ∧
      ∀ (env : SourceEnv) (blockM blockN queriesPerKey chunk : ℕ),
      env.value "kBlockM" = blockM → env.array "CollectiveMainloop.TileShape_MNK" 1 = blockN →
      env.value "mainloop.qhead_per_khead_divmod.divisor" = queriesPerKey →
      env.value "mainloop.attention_chunk_divmod.divisor" = chunk →
      ∀ (state) (input),
        let q := size env "Q"
        let k := size env "K"
        let given (name : String) := loop env name ≠ 0
        let varlen := env.value "Varlen" ≠ 0
        let splits := env.value "Split" ≠ 0
        let appends := env.value "AppendKV" ≠ 0
        let paged := given "ptr_pagetable"
        let columns := loop env "headdim_v"
        let shapeO := env.array "epilogue.shape_O"
        let strideLSE := env.array "epilogue.stride_LSE"
        let headTiles := env.array "CollectiveMainloop.TileShape_MNK" 2
        let field (name : String) := env.value ("scheduler." ++ name)
        let processors := env.value "hw_info.sm_count"
        Launches layout env state input ↔
          (∀ b : Fin B, usedLength env "mainloop.seqused_q" "mainloop.cu_seqlens_q" (q 0) b =
            seqlen_q b) ∧
          (∀ b : Fin B, usedLength env "mainloop.seqused_k" "mainloop.cu_seqlens_k" (cacheRows env) b -
            (if given "leftpad_k" then env.array "mainloop.leftpad_k" b else 0) = seqlen_k b) ∧
          (∀ b : Fin B, (if appends then
            problemLengthOf env "mainloop.cu_seqlens_k_new" (size env "K_new" 0) b else 0) =
              seqlen_knew b) ∧
          (∀ b : Fin B, splitCount env b = numSplits b) ∧
          Flag (env.value "Has_softcap") (decide (input.softcap_val ≠ 0)) ∧
          Flag (env.value "HasQv") input.qv.isSome ∧
          loop env "window_size_left" = input.window_size_left ∧
          loop env "window_size_right" = input.window_size_right ∧
          loop env "attention_chunk_divmod.divisor" = input.attention_chunk ∧
          (∀ (b : Fin B) (h : Fin (Hk * G)) (i : Fin (seqlen_q b))
            (j : Fin (seqlen_k b + seqlen_knew b)), (if splits then
              (splitBlocks env blockM blockN queriesPerKey chunk).split (seqlen_q b)
                (seqlen_k b + seqlen_knew b) h i (numSplits b) j else 0) = input.keySplit b h i j) ∧
          problemCount env = B ∧ q 2 = (Hk * G : ℕ) ∧ k 2 = Hk ∧ (q 2).tdiv (k 2) = G ∧ q 1 = D ∧
          columns = Dv ∧
          size env "rotary" 1 = ((if input.rotary.isSome then R2 else 0 : ℕ) : ℤ) ∧
          Flag (if appends then if given "ptr_rotary_cos" then 1 else 0 else 0) input.rotary.isSome ∧
          (q 2).tmod (k 2) = 0 ∧
          (varlen → q 3 = if given "cu_seqlens_q" then 1 else field "num_batch") ∧
          CacheShapes env ∧ PageTablePlaced env ∧
          (∀ b : Fin B, given "kv_batch_idx" → 0 ≤ env.array "mainloop.kv_batch_idx" b ∧
            env.array "mainloop.kv_batch_idx" b < if paged then size env "pagetable" 0 else k 3) ∧
          (if env.value "CollectiveMainloop.PagedKVNonTMA" ≠ 0 then True
            else paged → k 0 = loop env "blockN_per_page_size_divmod.divisor" * keyTile env) ∧
          0 ≤ size env "rotary" 0 ∧ (0 ≤ k 0 ∧ 0 ≤ size env "pagetable" 1) ∧ SomeKeys env ∧
          (q 1 ≤ headTiles ∧ columns ≤ env.value "CollectiveMainloop.kHeadDimV") ∧
          ShapeIs env "epilogue.shape_O" [q 0, columns, q 2, q 3, loop env "num_splits"] ∧
          LoopMap env "Q" "Q" "Q" (q 1) ∧ LoopMap env "K" "K" "K" (k 1) ∧
          LoopMap env "V" "V" "K" columns ∧
          (if appends then LoopMap env "K_new" "K_new" "K_new" (size env "K_new" 1) ∧
              LoopMap env "V_new" "V_new" "K_new" columns
            else LoopMap env "K_new" "K" "K" (k 1) ∧ LoopMap env "V_new" "V" "K" columns) ∧
          OutputMap env ∧
          (strideLSE 1 = shapeO 0 ∧
            (strideLSE 2 = if given "cu_seqlens_q" then 0 else shapeO 2 * shapeO 0) ∧
            strideLSE 3 = 0) ∧
          PlainWhenUnpacked env ∧
          (loop env "qhead_per_khead_divmod.divisor" = headRatio env ∧
            (env.value "epilogue.qhead_per_khead_divmod.divisor" =
              if env.value "PackGQA" ≠ 0 then headRatio env else 1) ∧
            (loop env "page_size_divmod.divisor" = if paged then k 0 else 1) ∧
            loop env "blockN_per_page_size_divmod.divisor" =
              if paged then tileCount (k 0) (keyTile env) else 1) ∧
          FastDivisors env ["mainloop.qhead_per_khead_divmod", "epilogue.qhead_per_khead_divmod",
            "mainloop.page_size_divmod", "mainloop.blockN_per_page_size_divmod",
            "mainloop.attention_chunk_divmod"] ∧
          (env.value "epilogue.cu_seqlens" = loop env "cu_seqlens_q" ∧
            env.value "epilogue.seqused" = loop env "seqused_q") ∧
          (if varlen then True else Unused env ["mainloop.cu_seqlens_q", "mainloop.cu_seqlens_k",
            "mainloop.seqused_q", "mainloop.seqused_k", "mainloop.leftpad_k"]) ∧
          (if appends then True else Unused env ["mainloop.ptr_K_new", "mainloop.ptr_V_new",
              "mainloop.cu_seqlens_k_new"] ∧ size env "K_new" 0 = 0 ∧
            Unused env ["mainloop.ptr_rotary_cos", "mainloop.ptr_rotary_sin"] ∧
            size env "rotary" 1 = 0 ∧ loop env "seqlens_rotary" = 0) ∧
          WindowOfBuild env ∧
          (if splits then 1 < loop env "num_splits" else loop env "num_splits" = 1) ∧
          headTiles = buildHead (q 1) ∧
          (if env.value "Is_FP8" ≠ 0 then env.value "AppendKV" = 0
            else Unused env ["mainloop.ptr_q_descale", "mainloop.ptr_k_descale",
              "mainloop.ptr_v_descale"]) ∧
          HardwareIs env ∧ ForwardSchedule env ∧
          (∀ p : Fin B, varlen → field "varlen_batch_idx_ptr" ≠ 0 →
            0 ≤ env.array "scheduler.varlen_batch_idx_ptr" p ∧
            env.array "scheduler.varlen_batch_idx_ptr" p < field "num_batch") ∧
          (∀ p : Fin B, varlen → env.array "scheduler.num_m_blocks_ptr" p = positionTiles env p) ∧
          (∀ p : Fin B, varlen → field "num_nheads_in_l2_ptr" ≠ 0 →
            1 ≤ env.array "scheduler.num_nheads_in_l2_ptr" p ∧
            env.array "scheduler.num_nheads_in_l2_ptr" p ≤ field "num_head") ∧
          ScheduleDivisors env ∧
          (if varlen then True else if splits then True
            else field "total_blocks" + processors ≤ 2 ^ 31) ∧
          (field "tile_count_semaphore" ≠ 0 → env.array "scheduler.tile_count_semaphore" 0 = 0) ∧
          GridIs env (if varlen then processors else if splits then field "num_blocks" else processors)
            (if varlen then 1 else if splits then field "num_splits" * field "num_head" else 1)
            (if varlen then 1 else if splits then field "num_batch" else 1) ∧
          BlockIs env (env.value "MaxThreadsPerBlock")

/-- The output is stored to its format's error of its magnitude, the log-sum-exp to `0.03`. -/
def outputTolerance : Tolerance :=
  .byFormat [(.bf16, .scaled (9 / 100) (1 / 100000)), (.fp16, .scaled (1 / 1000) (1 / 100000))]

/-- The kernel's own cell `0` at `pointer`, without a value at exit. -/
def ScratchCell {State In Out : Type} (layout : Spec.Layout State In Out) (env : SourceEnv)
    (pointer : String) : Prop :=
  ∃ view ∈ layout.outputs, storageOf env view = { workspace := true } ∧
    baseAt env view [] = some (env.value pointer) ∧ offsetAt env view [] = some 0

/-- The shapes of the inputs of the layout in order, its scalars, its conditions and the grid and block
sizes included. -/
def forwardInputs (B Hk G D Dv Ro R2 : ℕ) (seqlen_q seqlen_k seqlen_knew numSplits : Fin B → ℕ) :
    List Spec.Shape :=
  [.dim B fun b => dims [seqlen_q b, Hk * G, D], .dim B fun b => dims [seqlen_q b, Hk * G, Dv],
   dims [B], dims [B], dims [B], dims [B]] ++ scalars 7 ++
  [.dim B fun b => dims [seqlen_knew b, Hk, D], .dim B fun b => dims [seqlen_knew b, Hk, Dv],
   dims [Ro, R2], dims [Ro, R2]] ++ scalars 1 ++
  [dims [B], .dim B fun b => dims [seqlen_k b + seqlen_knew b, Hk, D],
   .dim B fun b => dims [seqlen_k b + seqlen_knew b, Hk, Dv],
   .dim B fun b => dims [numSplits b, Hk * G, seqlen_q b, Dv],
   .dim B fun b => dims [numSplits b, Hk * G, seqlen_q b],
   .dim B fun b => dims [Hk * G, seqlen_q b, seqlen_k b + seqlen_knew b]] ++ scalars 14 ++
  [dims [B]] ++ scalars 28 ++ [dims [B], dims [B], dims [B]] ++ scalars 3 ++ [dims [3], dims [3]]

/-- The shapes of its outputs. -/
def forwardOutputs (B Hk G D Dv : ℕ) (seqlen_q seqlen_k seqlen_knew numSplits : Fin B → ℕ) :
    List Spec.Shape :=
  scalars 1 ++ [.dim B fun b => dims [seqlen_k b + seqlen_knew b, Hk, D],
   .dim B fun b => dims [seqlen_k b + seqlen_knew b, Hk, Dv],
   .dim B fun b => dims [numSplits b, Hk * G, seqlen_q b, Dv],
   .dim B fun b => dims [numSplits b, Hk * G, seqlen_q b]]

/-- Where the forward reads its inputs and keeps the cache, the outputs and the log-sum-exps. The
queries and the cache are given as values, a stored code times its scale. -/
abbrev ForwardLayout (B Hk G D Dv Ro R2 : ℕ) (seqlen_q seqlen_k seqlen_knew numSplits : Fin B → ℕ)
    (layout : Shared.LayoutOf (FlashAttnFwdSm90_spec (𝕜 := ℝ) B Hk G D Dv Ro R2 seqlen_q seqlen_k seqlen_knew
      numSplits)) : Prop :=
  let spec := FlashAttnFwdSm90_spec (𝕜 := ℝ) B Hk G D Dv Ro R2 seqlen_q seqlen_k seqlen_knew
      numSplits
  Shaped layout (forwardInputs B Hk G D Dv Ro R2 seqlen_q seqlen_k seqlen_knew numSplits)
      (forwardOutputs B Hk G D Dv seqlen_q seqlen_k seqlen_knew numSplits) ∧
    ∀ (env : SourceEnv) (blockM blockN queriesPerKey chunk : ℕ),
    env.value "kBlockM" = blockM → env.array "CollectiveMainloop.TileShape_MNK" 1 = blockN →
    env.value "mainloop.qhead_per_khead_divmod.divisor" = queriesPerKey →
    env.value "mainloop.attention_chunk_divmod.divisor" = chunk →
    ∀ (state) (input),
      let outcome : Outcome _ _ _ := ⟨state, input, spec.f_machine state input, ()⟩
      let given (name : String) := env.value ("mainloop." ++ name) ≠ 0
      let cu := "mainloop.cu_seqlens_q"
      let cuNew := "mainloop.cu_seqlens_k_new"
      let partialO (k : ℤ) := env.array "epilogue.stride_O_partial" k
      let partialLSE (k : ℤ) := env.array "epilogue.stride_LSE_partial" k
      let cacheLength (b : Fin B) := usedLength env "mainloop.seqused_k" "mainloop.cu_seqlens_k"
        (if given "ptr_pagetable" then
          env.array "mainloop.shape_K" 0 * env.array "mainloop.shape_pagetable" 1
        else env.array "mainloop.shape_K" 0) b
      let keyOffset (b : Fin B) (g : Fin Hk) (j : Fin (seqlen_k b + seqlen_knew b)) (d : Fin D) :=
        cacheOffset env "mainloop.stride_K" b j g d
      let valueOffset (b : Fin B) (g : Fin Hk) (j : Fin (seqlen_k b + seqlen_knew b)) (e : Fin Dv) :=
        cacheOffset env "mainloop.stride_V" b j g e
      let keyNumber (b : Fin B) (g : Fin Hk) (j : Fin (seqlen_k b + seqlen_knew b)) (d : Fin D) :=
        env.array "mainloop.ptr_K" (keyOffset b g j d) * descale env "k" b g
      let valueNumber (b : Fin B) (g : Fin Hk) (j : Fin (seqlen_k b + seqlen_knew b)) (e : Fin Dv) :=
        env.array "mainloop.ptr_V" (valueOffset b g j e) * descale env "v" b g
      let outputBase (b : Fin B) := env.value (if StoresPartial env b then "epilogue.ptr_O_partial"
        else "epilogue.ptr_O")
      let outputOffset (b : Fin B) (s : Fin (numSplits b)) (h : Fin (Hk * G)) (i : Fin (seqlen_q b))
          (e : Fin Dv) :=
        if StoresPartial env b then
          s * partialO 4 + (if env.value cu ≠ 0 then env.array cu b * partialO 0 else b * partialO 3) +
            i * partialO 0 + h * partialO 2 + e
        else denseOffset env "epilogue.stride_O" cu b i h + e
      let logSumBase (b : Fin B) := env.value (if StoresPartial env b then "epilogue.ptr_LSE_partial"
        else "epilogue.ptr_LSE")
      let logSumOffset (b : Fin B) (s : Fin (numSplits b)) (h : Fin (Hk * G)) (i : Fin (seqlen_q b)) :=
        if StoresPartial env b then
          s * partialLSE 3 + h * partialLSE 1 + i +
            (if env.value cu ≠ 0 then env.array cu b else b * partialLSE 2)
        else (if env.value cu ≠ 0 then env.array cu b + i else (i : ℤ)) +
          h * env.array "epilogue.stride_LSE" 1 + b * env.array "epilogue.stride_LSE" 2
      (∀ b : Fin B,
        Derives layout env state input [b] (seqlen_q b)
          (usedLength env "mainloop.seqused_q" cu (env.array "mainloop.shape_Q" 0) b)) ∧
      (∀ b : Fin B,
        Derives layout env state input [b] (seqlen_k b)
          (cacheLength b - if given "leftpad_k" then env.array "mainloop.leftpad_k" b else 0)) ∧
      (∀ b : Fin B,
        Derives layout env state input [b] (seqlen_knew b)
          (if env.value "AppendKV" ≠ 0 then
            problemLengthOf env cuNew (env.array "mainloop.shape_K_new" 0) b else 0)) ∧
      (∀ b : Fin B,
        Derives layout env state input [b] (numSplits b) (splitCount env b)) ∧
      Passes layout state input "mainloop.softmax_scale_log2" input.softmax_scale_log2 ∧
      Passes layout state input "mainloop.softcap_val" input.softcap_val ∧
      Passes layout state input "HasQv" input.qv.isSome ∧
      Passes layout state input "mainloop.window_size_left" input.window_size_left ∧
      Passes layout state input "mainloop.window_size_right" input.window_size_right ∧
      Passes layout state input "mainloop.attention_chunk_divmod.divisor" input.attention_chunk ∧
      (∀ (b : Fin B) (h : Fin (Hk * G)) (i : Fin (seqlen_q b)) (d : Fin D),
        Derives layout env state input [b, i, h, d] (input.q b i h d)
          (env.array "mainloop.ptr_Q" (denseOffset env "mainloop.stride_Q" cu b i h + d) *
            descale env "q" b ((h : ℤ).tdiv
              ((env.array "mainloop.shape_Q" 2).tdiv (env.array "mainloop.shape_K" 2))))) ∧
      (∀ (b : Fin B) (h : Fin (Hk * G)) (i : Fin (seqlen_q b)) (e : Fin Dv),
        Reads layout env state input [b, i, h, e] (input.qv.map fun qv => qv b i h e)
          (env.value "mainloop.ptr_Qv") (denseOffset env "mainloop.stride_Qv" cu b i h + e)) ∧
      (∀ (b : Fin B) (g : Fin Hk) (r : Fin (seqlen_knew b)) (d : Fin D),
        Reads layout env state input [b, r, g, d] (input.knew b r g d) (env.value "mainloop.ptr_K_new")
          (denseOffset env "mainloop.stride_K_new" cuNew b r g + d)) ∧
      (∀ (b : Fin B) (g : Fin Hk) (r : Fin (seqlen_knew b)) (e : Fin Dv),
        Reads layout env state input [b, r, g, e] (input.vnew b r g e) (env.value "mainloop.ptr_V_new")
          (denseOffset env "mainloop.stride_V_new" cuNew b r g + e)) ∧
      (∀ (p : Fin Ro) (c : Fin R2),
        Reads layout env state input [p, c] (input.rotary.map fun table => table.cos p c)
          (env.value "mainloop.ptr_rotary_cos") (p * env.array "mainloop.stride_rotary_cos" 0 + c)) ∧
      (∀ (p : Fin Ro) (c : Fin R2),
        Reads layout env state input [p, c] (input.rotary.map fun table => table.sin p c)
          (env.value "mainloop.ptr_rotary_sin") (p * env.array "mainloop.stride_rotary_sin" 0 + c)) ∧
      Passes layout state input "mainloop.is_rotary_interleaved"
        (input.rotary.map fun table => table.interleaved) ∧
      (∀ b : Fin B,
        Derives layout env state input [b] (input.rotary.map fun table => table.pos b)
          (if given "seqlens_rotary" then env.array "mainloop.seqlens_rotary" b else cacheLength b)) ∧
      (∀ (b : Fin B) (g : Fin Hk) (j : Fin (seqlen_k b + seqlen_knew b)) (d : Fin D),
        Derives layout env state input [b, j, g, d] (state.k b j g d) (keyNumber b g j d)) ∧
      (∀ (b : Fin B) (g : Fin Hk) (j : Fin (seqlen_k b + seqlen_knew b)) (e : Fin Dv),
        Derives layout env state input [b, j, g, e] (state.v b j g e) (valueNumber b g j e)) ∧
      (∀ (b : Fin B) (g : Fin Hk) (j : Fin (seqlen_k b + seqlen_knew b)) (d : Fin D),
        Stores layout env outcome [b, j, g, d] (outcome.state.k b j g d) (keyNumber b g j d)) ∧
      (∀ (b : Fin B) (g : Fin Hk) (j : Fin (seqlen_k b + seqlen_knew b)) (e : Fin Dv),
        Stores layout env outcome [b, j, g, e] (outcome.state.v b j g e) (valueNumber b g j e)) ∧
      (∀ (b : Fin B) (s : Fin (numSplits b)) (h : Fin (Hk * G)) (i : Fin (seqlen_q b)) (e : Fin Dv),
        Reads layout env state input [b, s, h, i, e] (state.oaccum b s h i e) (outputBase b)
          (outputOffset b s h i e)) ∧
      (∀ (b : Fin B) (s : Fin (numSplits b)) (h : Fin (Hk * G)) (i : Fin (seqlen_q b)),
        Reads layout env state input [b, s, h, i] (state.softmax_lseaccum b s h i) (logSumBase b)
          (logSumOffset b s h i)) ∧
      (∀ (b : Fin B) (s : Fin (numSplits b)) (h : Fin (Hk * G)) (i : Fin (seqlen_q b)) (e : Fin Dv),
        Writes layout env outcome [b, s, h, i, e] (outcome.state.oaccum b s h i e) (outputBase b)
          (outputOffset b s h i e) { tolerance := some outputTolerance }
          (some (outputMagnitude (forwardProblem input state b) s h i e))) ∧
      (∀ (b : Fin B) (s : Fin (numSplits b)) (h : Fin (Hk * G)) (i : Fin (seqlen_q b)),
        Writes layout env outcome [b, s, h, i] (outcome.state.softmax_lseaccum b s h i) (logSumBase b)
          (logSumOffset b s h i) { tolerance := some (.allclose (3 / 100) (13 / 10000000)) }) ∧
      ScratchCell layout env "scheduler.tile_count_semaphore" ∧
      (∀ (b : Fin B) (h : Fin (Hk * G)) (i : Fin (seqlen_q b)) (j : Fin (seqlen_k b + seqlen_knew b)),
        Derives layout env state input [b, h, i, j] (input.keySplit b h i j)
          (if env.value "Split" ≠ 0 then
            (splitBlocks env blockM blockN queriesPerKey chunk).split (seqlen_q b)
              (seqlen_k b + seqlen_knew b) h i (numSplits b) j
          else 0))

def ForwardLayoutExpected : Prop :=
  ∀ (B Hk G D Dv Ro R2 : ℕ) (seqlen_q seqlen_k seqlen_knew numSplits : Fin B → ℕ),
    let spec := FlashAttnFwdSm90_spec (𝕜 := ℝ) B Hk G D Dv Ro R2 seqlen_q seqlen_k seqlen_knew
      numSplits
    ∃ layout, spec.Layout = some layout ∧ ForwardLayout B Hk G D Dv Ro R2 seqlen_q seqlen_k seqlen_knew numSplits layout

end AMDGPU.Shared.Flash3
