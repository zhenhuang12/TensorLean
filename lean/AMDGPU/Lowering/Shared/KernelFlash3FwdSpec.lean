import AMDGPU.Lowering.Shared.KernelFlash3BwdSpec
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

/-- Where combine reads the splits and writes the combined output. -/
def CombineLayoutExpected : Prop :=
  ∀ (B H Dv : ℕ) (seqlen_q numSplits : Fin B → ℕ),
    let spec := FlashAttnFwdCombine_spec (𝕜 := ℝ) B H Dv seqlen_q numSplits
    ∃ layout, spec.Layout = some layout ∧ layout.outputs.length = 2 ∧
      ∀ (env : SourceEnv) (state) (input) (b : Fin B) (s : Fin (numSplits b)) (h : Fin H)
        (i : Fin (seqlen_q b)) (e : Fin Dv),
        let outcome : Outcome _ _ _ := ⟨state, input, spec.f_machine state input, ()⟩
        let stride (tensor : String) (k : ℤ) := env.array ("params.stride_" ++ tensor) k
        let index := batchIndex env b
        let length := env.array "params.shape_LSE_partial" 0
        let output := combineStart env b (stride "O" 0) (stride "O" 3) + i * stride "O" 0 +
          h * stride "O" 2 + e
        let logSum := combineStart env b 1 (stride "LSE" 2) + i + h * stride "LSE" 1
        Derives layout env state input [b] (numSplits b)
          (if env.value "params.num_splits_dynamic_ptr" ≠ 0 then
            env.array "params.num_splits_dynamic_ptr" b
          else env.array "params.shape_LSE_partial" 1) ∧
        Derives layout env state input [b] (seqlen_q b)
          (if env.value "Varlen" ≠ 0 then
            if env.value "params.seqused" ≠ 0 then env.array "params.seqused" index
            else if env.value "params.cu_seqlens" ≠ 0 then
              env.array "params.cu_seqlens" (index + 1) - env.array "params.cu_seqlens" index
            else length
          else length) ∧
        Reads layout env state input [b, s, h, i, e] (input.oaccum b s h i e)
          (env.value "params.ptr_O_partial")
          (s * stride "O_partial" 2 +
            combineStart env b (stride "O_partial" 0) (stride "O_partial" 4) +
            i * stride "O_partial" 0 + h * stride "O_partial" 3 + e) ∧
        Reads layout env state input [b, s, h, i] (input.softmax_lseaccum b s h i)
          (env.value "params.ptr_LSE_partial")
          (s * stride "LSE_partial" 1 + h * stride "LSE_partial" 2 + i +
            combineStart env b 1 (stride "LSE_partial" 3)) ∧
        Reads layout env state input [b, i, h, e] (state.o b i h e) (env.value "params.ptr_O") output ∧
        Reads layout env state input [b, h, i] (state.softmax_lse b h i) (env.value "params.ptr_LSE")
          logSum ∧
        Writes layout env outcome [b, i, h, e] (outcome.state.o b i h e) (env.value "params.ptr_O")
          output ∧
        Writes layout env outcome [b, h, i] (outcome.state.softmax_lse b h i)
          (env.value "params.ptr_LSE") logSum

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

/-- Where the forward reads its inputs and keeps the cache, the outputs and the log-sum-exps. The
queries and the cache are given as values, a stored code times its scale. -/
def ForwardLayoutExpected : Prop :=
  ∀ (B Hk G D Dv Ro R2 : ℕ) (seqlen_q seqlen_k seqlen_knew numSplits : Fin B → ℕ),
    let spec := FlashAttnFwdSm90_spec (𝕜 := ℝ) B Hk G D Dv Ro R2 seqlen_q seqlen_k seqlen_knew
      numSplits
    ∃ layout, spec.Layout = some layout ∧ layout.outputs.length = 5 ∧
      ∀ (env : SourceEnv) (blockM blockN queriesPerKey chunk : ℕ),
      env.value "kBlockM" = blockM → env.array "CollectiveMainloop.TileShape_MNK" 1 = blockN →
      env.value "mainloop.qhead_per_khead_divmod.divisor" = queriesPerKey →
      env.value "mainloop.attention_chunk_divmod.divisor" = chunk →
      ∀ (state) (input) (b : Fin B) (s : Fin (numSplits b)) (h : Fin (Hk * G)) (g : Fin Hk)
        (i : Fin (seqlen_q b)) (j : Fin (seqlen_k b + seqlen_knew b)) (r : Fin (seqlen_knew b))
        (d : Fin D) (e : Fin Dv) (p : Fin Ro) (c : Fin R2),
        let outcome : Outcome _ _ _ := ⟨state, input, spec.f_machine state input, ()⟩
        let given (name : String) := env.value ("mainloop." ++ name) ≠ 0
        let cu := "mainloop.cu_seqlens_q"
        let cuNew := "mainloop.cu_seqlens_k_new"
        let partialO (k : ℤ) := env.array "epilogue.stride_O_partial" k
        let partialLSE (k : ℤ) := env.array "epilogue.stride_LSE_partial" k
        let cacheLength := usedLength env "mainloop.seqused_k" "mainloop.cu_seqlens_k"
          (if given "ptr_pagetable" then
            env.array "mainloop.shape_K" 0 * env.array "mainloop.shape_pagetable" 1
          else env.array "mainloop.shape_K" 0) b
        let keyOffset := cacheOffset env "mainloop.stride_K" b j g d
        let valueOffset := cacheOffset env "mainloop.stride_V" b j g e
        let keyNumber := env.array "mainloop.ptr_K" keyOffset * descale env "k" b g
        let valueNumber := env.array "mainloop.ptr_V" valueOffset * descale env "v" b g
        let outputBase := env.value (if StoresPartial env b then "epilogue.ptr_O_partial"
          else "epilogue.ptr_O")
        let outputOffset := if StoresPartial env b then
            s * partialO 4 + (if env.value cu ≠ 0 then env.array cu b * partialO 0 else b * partialO 3) +
              i * partialO 0 + h * partialO 2 + e
          else denseOffset env "epilogue.stride_O" cu b i h + e
        let logSumBase := env.value (if StoresPartial env b then "epilogue.ptr_LSE_partial"
          else "epilogue.ptr_LSE")
        let logSumOffset := if StoresPartial env b then
            s * partialLSE 3 + h * partialLSE 1 + i +
              (if env.value cu ≠ 0 then env.array cu b else b * partialLSE 2)
          else (if env.value cu ≠ 0 then env.array cu b + i else (i : ℤ)) +
            h * env.array "epilogue.stride_LSE" 1 + b * env.array "epilogue.stride_LSE" 2
        Derives layout env state input [b] (seqlen_q b)
          (usedLength env "mainloop.seqused_q" cu (env.array "mainloop.shape_Q" 0) b) ∧
        Derives layout env state input [b] (seqlen_k b)
          (cacheLength - if given "leftpad_k" then env.array "mainloop.leftpad_k" b else 0) ∧
        Derives layout env state input [b] (seqlen_knew b)
          (if env.value "AppendKV" ≠ 0 then
            problemLengthOf env cuNew (env.array "mainloop.shape_K_new" 0) b else 0) ∧
        Derives layout env state input [b] (numSplits b) (splitCount env b) ∧
        Passes layout state input "mainloop.softmax_scale_log2" input.softmax_scale_log2 ∧
        Passes layout state input "mainloop.softcap_val" input.softcap_val ∧
        Passes layout state input "HasQv" input.qv.isSome ∧
        Passes layout state input "mainloop.window_size_left" input.window_size_left ∧
        Passes layout state input "mainloop.window_size_right" input.window_size_right ∧
        Passes layout state input "mainloop.attention_chunk_divmod.divisor" input.attention_chunk ∧
        Derives layout env state input [b, i, h, d] (input.q b i h d)
          (env.array "mainloop.ptr_Q" (denseOffset env "mainloop.stride_Q" cu b i h + d) *
            descale env "q" b ((h : ℤ).tdiv
              ((env.array "mainloop.shape_Q" 2).tdiv (env.array "mainloop.shape_K" 2)))) ∧
        Reads layout env state input [b, i, h, e] (input.qv.map fun qv => qv b i h e)
          (env.value "mainloop.ptr_Qv") (denseOffset env "mainloop.stride_Qv" cu b i h + e) ∧
        Reads layout env state input [b, r, g, d] (input.knew b r g d) (env.value "mainloop.ptr_K_new")
          (denseOffset env "mainloop.stride_K_new" cuNew b r g + d) ∧
        Reads layout env state input [b, r, g, e] (input.vnew b r g e) (env.value "mainloop.ptr_V_new")
          (denseOffset env "mainloop.stride_V_new" cuNew b r g + e) ∧
        Reads layout env state input [p, c] (input.rotary.map fun table => table.cos p c)
          (env.value "mainloop.ptr_rotary_cos") (p * env.array "mainloop.stride_rotary_cos" 0 + c) ∧
        Reads layout env state input [p, c] (input.rotary.map fun table => table.sin p c)
          (env.value "mainloop.ptr_rotary_sin") (p * env.array "mainloop.stride_rotary_sin" 0 + c) ∧
        Passes layout state input "mainloop.is_rotary_interleaved"
          (input.rotary.map fun table => table.interleaved) ∧
        Derives layout env state input [b] (input.rotary.map fun table => table.pos b)
          (if given "seqlens_rotary" then env.array "mainloop.seqlens_rotary" b else cacheLength) ∧
        Derives layout env state input [b, j, g, d] (state.k b j g d) keyNumber ∧
        Derives layout env state input [b, j, g, e] (state.v b j g e) valueNumber ∧
        Stores layout env outcome [b, j, g, d] (outcome.state.k b j g d) keyNumber ∧
        Stores layout env outcome [b, j, g, e] (outcome.state.v b j g e) valueNumber ∧
        Reads layout env state input [b, s, h, i, e] (state.oaccum b s h i e) outputBase
          outputOffset ∧
        Reads layout env state input [b, s, h, i] (state.softmax_lseaccum b s h i) logSumBase
          logSumOffset ∧
        Writes layout env outcome [b, s, h, i, e] (outcome.state.oaccum b s h i e) outputBase
          outputOffset ∧
        Writes layout env outcome [b, s, h, i] (outcome.state.softmax_lseaccum b s h i) logSumBase
          logSumOffset ∧
        Derives layout env state input [b, h, i, j] (input.keySplit b h i j)
          (if env.value "Split" ≠ 0 then
            (splitBlocks env blockM blockN queriesPerKey chunk).split (seqlen_q b)
              (seqlen_k b + seqlen_knew b) h i (numSplits b) j
          else 0)

end AMDGPU.Shared.Flash3
