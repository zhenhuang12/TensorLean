import AMDGPU.Lowering.Shared.KernelGemmSpec
import CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm100_mqa_logits

/-!
Expected behaviour of the MQA logits kernels, from `ref_mqa_logits` and `ref_paged_mqa_logits` of
`tests/test_attention.py` and the kernels' documented handling of the columns outside a context.
-/

noncomputable section

namespace AMDGPU.Shared.Gemm

open Spec CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls
open sm90_fp8_mqa_logits sm90_fp8_paged_mqa_logits sm100_mqa_logits

/-! ### Quantized operands in a layout -/

/-- The rational value of a layout expression that multiplies a stored code by its scale. A power
takes any integer exponent. -/
def scaledValue (env : SourceEnv) : Layout.Expr → ℚ
  | .mul code scale => scaledValue env code * scaledValue env scale
  | .pow base exponent => (exprValue env base : ℚ) ^ exprValue env exponent
  | e => exprValue env e

/-- Entry `index` of one of the inputs is `value`, which the source stores as a code and its scale of
product `number`. -/
def Dequantizes {State In Out β : Type} (layout : Spec.Layout State In Out) (env : SourceEnv)
    (state : State) (input : In) (index : List ℕ) (value : β) (number : ℚ) : Prop :=
  ∃ view ∈ layout.inputs, view.f_layout.isNone ∧
    (entryAt? view.shape view.var index).map (scaledValue env) = some number ∧
    ∃ same : view.α = β,
      (entryAt? view.shape (view.tensor (state, input)) index).map (cast same) = some value

/-- The `ue8m0` scale of element `d` of a row whose word of four scales is element `word` of `map`:
one byte, low byte first, for 32 elements, with exponent bias 127. -/
def byteScale (env : SourceEnv) (map : String) (word : ℤ) (d : ℕ) : ℚ :=
  2 ^ (((env.array map word).tdiv (256 ^ (d / 32 % 4))).tmod 256 - 127)

/-! ### Values -/

section Values

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜]

/-- The score of a key: the rectified product with each head's query, weighted and summed. -/
def headScore {H D : ℕ} (query : Fin H → Fin D → 𝕜) (key : Fin D → 𝕜) (weight : Fin H → 𝕜) : 𝕜 :=
  ∑ h, max (∑ d, query h d * key d) 0 * weight h

end Values

/-- Column `c` of row `i` scores key `start + c` of the row's context. The columns past the context
keep their values. -/
def LogitsExpected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] (Sq H D Skv L : ℕ) (logits) (input) (i : Fin Sq) (c : Fin L),
    let after := (sm90_fp8_mqa_logits_spec (𝕜 := 𝕜) Sq H D Skv L).f_machine logits input
    (∀ j : Fin Skv, (j : ℕ) = input.cu_seq_len_k_start i + c → (j : ℕ) < input.cu_seq_len_k_end i →
      after i c = headScore (input.q i) (input.kv j) (input.weights i)) ∧
    (input.cu_seq_len_k_end i ≤ input.cu_seq_len_k_start i + c → after i c = logits i c)

/-- The kernel stores whole splits, as many as the last token of the request needs and at least one.
Within the pages of that token's context a column scores the key of its page. Past them, up to the
end of the splits, it scores the key at that place of page 0. The other columns keep their values. -/
def PagedLogitsExpected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] (B Nn H D NP BS MB L S SPLIT : ℕ) (logits) (input)
    (b : Fin B) (t last : Fin Nn) (p : Fin L), (last : ℕ) + 1 = Nn →
    let after := (sm90_fp8_paged_mqa_logits_spec (𝕜 := 𝕜) B Nn H D NP BS MB L S SPLIT).f_machine logits
      input
    let pagesEnd := blocksFor (input.context_lens b last) BS * BS
    let splitsEnd := max 1 (blocksFor (input.context_lens b last) SPLIT) * SPLIT
    (∀ (slot : Fin MB) (page : Fin NP) (row : Fin BS), (slot : ℕ) = p / BS → (row : ℕ) = p % BS →
      input.block_table b slot = page → (p : ℕ) < pagesEnd →
      after b t p = headScore (input.q b t) (input.kv_cache page row) (input.weights b t)) ∧
    (∀ (page : Fin NP) (row : Fin BS), (page : ℕ) = 0 → (row : ℕ) = p % BS →
      pagesEnd ≤ p → (p : ℕ) < splitsEnd →
      after b t p = headScore (input.q b t) (input.kv_cache page row) (input.weights b t)) ∧
    (pagesEnd ≤ p → splitsEnd ≤ p → after b t p = logits b t p)

/-- As on sm90, for whole blocks of rows. A row past the queries uses the context of the last query
and gets zeros there. -/
def Sm100LogitsExpected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] (Sq H D Skv L S NQB R SPLIT BQ : ℕ) (logits) (input)
    (r : Fin R) (c : Fin L) (row : Fin Sq), (row : ℕ) = min (r : ℕ) (Sq - 1) →
    let after := (sm100_mqa_logits_spec (𝕜 := 𝕜) Sq H D Skv L S NQB R SPLIT BQ).f_machine logits input
    (∀ j : Fin Skv, (j : ℕ) = input.cu_seq_len_k_start row + c →
      (j : ℕ) < input.cu_seq_len_k_end row →
      ((r : ℕ) < Sq → after r c = headScore (input.q row) (input.kv j) (input.weights row)) ∧
      (Sq ≤ r → after r c = 0)) ∧
    (input.cu_seq_len_k_end row ≤ input.cu_seq_len_k_start row + c → after r c = logits r c)

/-- Each token scores the keys of its own context and leaves the other columns. -/
def Sm100PagedLogitsExpected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] (Sq H D NP BS MB L S SPLIT : ℕ) (logits) (input)
    (t : Fin Sq) (n : Fin 1) (p : Fin L),
    let after := (sm100_paged_mqa_logits_spec (𝕜 := 𝕜) Sq H D NP BS MB L S SPLIT).f_machine logits input
    (∀ (slot : Fin MB) (page : Fin NP) (row : Fin BS), (slot : ℕ) = p / BS → (row : ℕ) = p % BS →
      input.block_table t slot = page → (p : ℕ) < input.context_lens t n →
      after t n p = headScore (input.q t n) (input.kv_cache page row) (input.weights t n)) ∧
    (input.context_lens t n ≤ p → after t n p = logits t n p)

/-! ### Layouts -/

/-- Queries head after head, keys as codes times one scale per key, the contexts by row and the logits
by `stride_logits`, read and written in place. -/
def LogitsLayoutExpected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] (Sq H D Skv L : ℕ),
    let spec := sm90_fp8_mqa_logits_spec (𝕜 := 𝕜) Sq H D Skv L
    ∃ layout, spec.Layout = some layout ∧ layout.outputs.length = 1 ∧
      ∀ (env : SourceEnv) (logits) (input) (i : Fin Sq) (h : Fin H) (d : Fin D) (j : Fin Skv) (c : Fin L),
        let outcome : Outcome _ _ _ := ⟨logits, input, spec.f_machine logits input, ()⟩
        let place : ℤ := i * env.value "stride_logits" + c
        Passes layout logits input "seq_len" Sq ∧ Passes layout logits input "seq_len_kv" Skv ∧
        Passes layout logits input "kNumHeads" H ∧ Passes layout logits input "kHeadDim" D ∧
        Reads layout env logits input [i, h, d] (input.q i h d) (env.value "tensor_map_q")
          ((i * H + h) * env.array "tensor_map_q.stride" 1 + d) ∧
        Dequantizes layout env logits input [j, d] (input.kv j d)
          (env.array "tensor_map_kv" (j * env.array "tensor_map_kv.stride" 1 + d) *
            env.array "tensor_map_kv_scales" j) ∧
        Reads layout env logits input [i, h] (input.weights i h) (env.value "tensor_map_weights")
          (i * env.array "tensor_map_weights.stride" 1 + h) ∧
        Reads layout env logits input [i] (input.cu_seq_len_k_start i) (env.value "cu_seq_len_k_start")
          i ∧
        Reads layout env logits input [i] (input.cu_seq_len_k_end i) (env.value "cu_seq_len_k_end") i ∧
        Reads layout env logits input [i, c] (logits i c) (env.value "logits") place ∧
        Writes layout env outcome [i, c] (outcome.state i c) (env.value "logits") place

/-- As above with pages of keys, and the schedule as pairs of a request and a split. -/
def PagedLogitsLayoutExpected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] (B Nn H D NP BS MB L S SPLIT : ℕ),
    let spec := sm90_fp8_paged_mqa_logits_spec (𝕜 := 𝕜) B Nn H D NP BS MB L S SPLIT
    ∃ layout, spec.Layout = some layout ∧ layout.outputs.length = 1 ∧
      ∀ (env : SourceEnv) (logits) (input) (b : Fin B) (t : Fin Nn) (h : Fin H) (d : Fin D)
        (page : Fin NP) (j : Fin BS) (slot : Fin MB) (worker : Fin (S + 1)) (part : Fin 2) (p : Fin L),
        let outcome : Outcome _ _ _ := ⟨logits, input, spec.f_machine logits input, ()⟩
        let place : ℤ := (b * Nn + t) * env.value "logits_stride" + p
        Passes layout logits input "batch_size" B ∧ Passes layout logits input "logits_stride" L ∧
        Passes layout logits input "SPLIT_KV" SPLIT ∧ Passes layout logits input "kNextN" Nn ∧
        Passes layout logits input "kNumHeads" H ∧ Passes layout logits input "kHeadDim" D ∧
        Passes layout logits input "BLOCK_KV" BS ∧
        Reads layout env logits input [b, t, h, d] (input.q b t h d) (env.value "tensor_map_q")
          (((b * Nn + t) * H + h) * env.array "tensor_map_q.stride" 1 + d) ∧
        Dequantizes layout env logits input [page, j, d] (input.kv_cache page j d)
          (env.array "tensor_map_kv" (page * env.array "tensor_map_kv.stride" 2 +
              j * env.array "tensor_map_kv.stride" 1 + d) *
            env.array "tensor_map_kv_scales" (page * env.array "tensor_map_kv_scales.stride" 1 + j)) ∧
        Reads layout env logits input [b, t, h] (input.weights b t h) (env.value "tensor_map_weights")
          ((b * Nn + t) * env.array "tensor_map_weights.stride" 1 + h) ∧
        Reads layout env logits input [b, t] (input.context_lens b t) (env.value "context_lens")
          (b * Nn + t) ∧
        Reads layout env logits input [b, slot] (input.block_table b slot) (env.value "block_table")
          (b * env.value "block_table_stride" + slot) ∧
        Reads layout env logits input [worker, part] (input.schedule_meta worker part)
          (env.value "schedule_meta") (worker * 2 + part) ∧
        Reads layout env logits input [b, t, p] (logits b t p) (env.value "logits") place ∧
        Writes layout env outcome [b, t, p] (outcome.state b t p) (env.value "logits") place

/-- The codes of the queries and keys have one byte of scale for 32 elements. The schedule is the
starts, then the counts, then from the next even word the spans of the blocks of rows. -/
def Sm100LogitsLayoutExpected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] (Sq H D Skv L S NQB R SPLIT BQ : ℕ),
    let spec := sm100_mqa_logits_spec (𝕜 := 𝕜) Sq H D Skv L S NQB R SPLIT BQ
    ∃ layout, spec.Layout = some layout ∧ layout.outputs.length = 1 ∧
      ∀ (env : SourceEnv) (logits) (input) (i : Fin Sq) (h : Fin H) (d : Fin D) (j : Fin Skv)
        (worker : Fin S) (part : Fin 2) (block : Fin NQB) (r : Fin R) (c : Fin L),
        let outcome : Outcome _ _ _ := ⟨logits, input, spec.f_machine logits input, ()⟩
        let place : ℤ := r * env.value "logits_stride" + c
        let blocks : ℤ :=
          (env.value "num_q_tokens" + env.value "BLOCK_Q" - 1).tdiv (env.value "BLOCK_Q")
        Passes layout logits input "num_q_tokens" Sq ∧ Passes layout logits input "num_kv_tokens" Skv ∧
        Passes layout logits input "kNumHeads" H ∧ Passes layout logits input "kHeadDim" D ∧
        Passes layout logits input "logits_stride" L ∧ Passes layout logits input "SPLIT_KV" SPLIT ∧
        Passes layout logits input "BLOCK_Q" BQ ∧ Passes layout logits input "kNumSMs" S ∧
        Derives layout env logits input [] NQB blocks ∧
        Derives layout env logits input [] R (blocks * env.value "BLOCK_Q") ∧
        Dequantizes layout env logits input [i, h, d] (input.q i h d)
          (env.array "tensor_map_q" ((i * H + h) * env.array "tensor_map_q.stride" 1 + d) *
            byteScale env "tensor_map_sf_q" (i * env.array "tensor_map_sf_q.stride" 1 + h) d) ∧
        Dequantizes layout env logits input [j, d] (input.kv j d)
          (env.array "tensor_map_kv" (j * env.array "tensor_map_kv.stride" 1 + d) *
            byteScale env "tensor_map_sf_kv" j d) ∧
        Reads layout env logits input [i, h] (input.weights i h) (env.value "tensor_map_weights")
          (i * env.array "tensor_map_weights.stride" 1 + h) ∧
        Reads layout env logits input [i] (input.cu_seq_len_k_start i) (env.value "cu_seq_len_k_start")
          i ∧
        Reads layout env logits input [i] (input.cu_seq_len_k_end i) (env.value "cu_seq_len_k_end") i ∧
        Reads layout env logits input [worker, part] (input.starts worker part)
          (env.value "schedule_meta") (worker * 2 + part) ∧
        Reads layout env logits input [worker] (input.counts worker) (env.value "schedule_meta")
          (2 * S + worker) ∧
        Reads layout env logits input [block, part] (input.spans block part) (env.value "schedule_meta")
          ((3 * S + 1 : ℤ).tdiv 2 * 2 + block * 2 + part) ∧
        Reads layout env logits input [r, c] (logits r c) (env.value "logits") place ∧
        Writes layout env outcome [r, c] (outcome.state r c) (env.value "logits") place

def Sm100PagedLogitsLayoutExpected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] (Sq H D NP BS MB L S SPLIT : ℕ),
    let spec := sm100_paged_mqa_logits_spec (𝕜 := 𝕜) Sq H D NP BS MB L S SPLIT
    ∃ layout, spec.Layout = some layout ∧ layout.outputs.length = 1 ∧
      ∀ (env : SourceEnv) (logits) (input) (t : Fin Sq) (n : Fin 1) (h : Fin H) (d : Fin D)
        (page : Fin NP) (j : Fin BS) (slot : Fin MB) (worker : Fin (S + 1)) (part : Fin 2) (p : Fin L),
        let outcome : Outcome _ _ _ := ⟨logits, input, spec.f_machine logits input, ()⟩
        let place : ℤ := t * env.value "logits_stride" + p
        Passes layout logits input "num_q_tokens_total" Sq ∧ Passes layout logits input "kNumHeads" H ∧
        Passes layout logits input "kHeadDim" D ∧ Passes layout logits input "PAGE_KV" BS ∧
        Passes layout logits input "SPLIT_KV" SPLIT ∧ Passes layout logits input "logits_stride" L ∧
        Dequantizes layout env logits input [t, n, h, d] (input.q t n h d)
          (env.array "tensor_map_q" ((t * H + h) * env.array "tensor_map_q.stride" 1 + d) *
            byteScale env "tensor_map_sf_q" (t * env.array "tensor_map_sf_q.stride" 1 + h) d) ∧
        Dequantizes layout env logits input [page, j, d] (input.kv_cache page j d)
          (env.array "tensor_map_kv" (page * env.array "tensor_map_kv.stride" 2 +
              j * env.array "tensor_map_kv.stride" 1 + d) *
            byteScale env "tensor_map_sf_kv" (page * env.array "tensor_map_sf_kv.stride" 1 + j) d) ∧
        Reads layout env logits input [t, n, h] (input.weights t n h) (env.value "tensor_map_weights")
          (t * env.array "tensor_map_weights.stride" 1 + h) ∧
        Reads layout env logits input [t, n] (input.context_lens t n) (env.value "context_lens") t ∧
        Reads layout env logits input [t, slot] (input.block_table t slot) (env.value "block_table")
          (t * env.value "block_table_stride" + slot) ∧
        Reads layout env logits input [t] (input.indices t) (env.value "indices") t ∧
        Reads layout env logits input [worker, part] (input.schedule_meta worker part)
          (env.value "schedule_meta") (worker * 2 + part) ∧
        Reads layout env logits input [t, n, p] (logits t n p) (env.value "logits") place ∧
        Writes layout env outcome [t, n, p] (outcome.state t n p) (env.value "logits") place

end AMDGPU.Shared.Gemm
