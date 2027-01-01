import AMDGPU.Shared.KernelGemmImplSpec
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
end of the splits, it scores the key at that place of page 0, a zero vector when the cache has no page.
The other columns keep their values. -/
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
    (pagesEnd ≤ p → (p : ℕ) < splitsEnd →
      after b t p =
        headScore (input.q b t) (fun d => entry₃ input.kv_cache 0 (p % BS) d) (input.weights b t)) ∧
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

/-! ### Accepted inputs -/

section Inputs

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] {Sq H D Skv B Nn NP BS MB S NQB L : ℕ}

/-- Entry `i`, `0` outside the tensor. -/
def entry₁ {α : Type} [Zero α] {n : ℕ} (x : Tensor α [n]) (i : ℕ) : α :=
  if inside : i < n then x ⟨i, inside⟩ else 0

/-- The keys of each query lie in the cache and fit into the columns of the logits. -/
def ContextsFit (L : ℕ) (input : MqaLogitsIn 𝕜 Sq H D Skv) : Prop :=
  ∀ i, input.cu_seq_len_k_start i ≤ input.cu_seq_len_k_end i ∧ input.cu_seq_len_k_end i ≤ Skv ∧
    input.cu_seq_len_k_end i - input.cu_seq_len_k_start i ≤ L

/-- Each context fits into the logits and the request's block table, and its pages are in the cache. -/
def PagesFit (L : ℕ) (input : PagedMqaLogitsIn 𝕜 B Nn H D NP BS MB) : Prop :=
  0 < BS ∧ ∀ b t, input.context_lens b t ≤ L ∧ input.context_lens b t ≤ MB * BS ∧
    ∀ slot : Fin MB, (slot : ℕ) * BS < input.context_lens b t →
      0 ≤ input.block_table b slot ∧ input.block_table b slot < NP

/-- The context of the last token of a request, on which sm90 decides how much of its rows it stores. -/
def lastContext (input : PagedMqaLogitsIn 𝕜 B Nn H D NP BS MB) (b : Fin B) : ℕ :=
  entry₁ (input.context_lens b) (Nn - 1)

/-- The schedule gives worker `s` the splits from its pair of a request and a split up to the next
worker's pair. The pairs begin at the first split of request 0, end after the last request and do not
decrease. Each worker begins at a split of a request, at the end when no request has any keys. -/
def ScheduleCovers (SPLIT : ℕ) (input : PagedMqaLogitsIn 𝕜 B Nn H D NP BS MB)
    (schedule : Tensor ℕ [S + 1, 2]) : Prop :=
  let start (s : Fin (S + 1)) : ℕ × ℕ := (schedule s 0, schedule s 1)
  start 0 = (0, 0) ∧ start (Fin.last S) = (B, 0) ∧
  (∀ s : Fin S,
    ((∀ b, blocksFor (lastContext input b) SPLIT = 0) ∧ start s.castSucc = (B, 0)) ∨
      ∃ b : Fin B, (b : ℕ) = (start s.castSucc).1 ∧
        (start s.castSucc).2 < max 1 (blocksFor (lastContext input b) SPLIT)) ∧
  ∀ s : Fin S, (start s.castSucc).1 < (start s.succ).1 ∨
    (start s.castSucc).1 = (start s.succ).1 ∧ (start s.castSucc).2 ≤ (start s.succ).2

/-- The splits of the blocks of rows before block `b`. -/
def splitsBefore (input : Sm100MqaLogitsIn 𝕜 Sq H D Skv S NQB) (b : ℕ) : ℕ :=
  ∑ q : Fin NQB, if (q : ℕ) < b then input.spans q 1 else 0

/-- Block `q` scores `spans q 1` splits of keys from key `spans q 0` on. They lie in the cache but for
the last split, and hold the contexts of the block's rows, a row past the queries having the last
query's. Worker `s` runs `counts s` splits from the split `starts s 1` of block `starts s 0`, or from the
end, and the workers follow each other from the first split to the last. -/
def Sm100ScheduleCovers (SPLIT BQ : ℕ) (input : Sm100MqaLogitsIn 𝕜 Sq H D Skv S NQB) : Prop :=
  let place (s : Fin S) : ℕ := splitsBefore input (input.starts s 0) + input.starts s 1
  (∀ q : Fin NQB, input.spans q 0 ≤ Skv ∧ input.spans q 0 + input.spans q 1 * SPLIT < Skv + SPLIT ∧
    ∀ t : Fin BQ, let row := min ((q : ℕ) * BQ + t) (Sq - 1)
      input.spans q 0 ≤ entry₁ input.cu_seq_len_k_start row ∧
        entry₁ input.cu_seq_len_k_end row ≤ input.spans q 0 + input.spans q 1 * SPLIT) ∧
  (∀ s, (input.starts s 0 = NQB ∧ input.starts s 1 = 0) ∨
    ∃ q : Fin NQB, (q : ℕ) = input.starts s 0 ∧ input.starts s 1 ≤ input.spans q 1) ∧
  (∀ s : Fin S, (s : ℕ) = 0 → place s = 0) ∧
  ∀ s : Fin S, place s + input.counts s =
    if next : (s : ℕ) + 1 < S then place ⟨s + 1, next⟩ else splitsBefore input NQB

/-- The tokens of a request follow each other, share a row of the block table, and have contexts that do
not shrink. -/
def TokensOrdered (input : sm100_paged_mqa_logits_In 𝕜 Sq H D NP BS MB S) : Prop :=
  ∀ t t' : Fin Sq, t ≤ t' → input.indices t = input.indices t' →
    (∀ u : Fin Sq, t ≤ u → u ≤ t' → input.indices u = input.indices t) ∧
    input.block_table t = input.block_table t' ∧ input.context_lens t 0 ≤ input.context_lens t' 0

/-- As `ScheduleCovers`, with a request named by its first token. A worker begins at most at the end of
the longest context of the request's tokens. -/
def TokenScheduleCovers (SPLIT : ℕ) (input : sm100_paged_mqa_logits_In 𝕜 Sq H D NP BS MB S) : Prop :=
  let start (s : Fin (S + 1)) : ℕ × ℕ := (input.schedule_meta s 0, input.schedule_meta s 1)
  start 0 = (0, 0) ∧ start (Fin.last S) = (Sq, 0) ∧
  (∀ s, start s = (Sq, 0) ∨ ∃ t : Fin Sq, (t : ℕ) = (start s).1 ∧
    ((t : ℕ) = 0 ∨ entry₁ input.indices ((t : ℕ) - 1) ≠ input.indices t) ∧
    ((start s).2 = 0 ∨ ∃ u : Fin Sq, t ≤ u ∧ input.indices u = input.indices t ∧
      (start s).2 ≤ blocksFor (input.context_lens u 0) SPLIT)) ∧
  ∀ s : Fin S, (start s.castSucc).1 < (start s.succ).1 ∨
    (start s.castSucc).1 = (start s.succ).1 ∧ (start s.castSucc).2 ≤ (start s.succ).2

end Inputs

/-- The queries, keys and weights are within six standard deviations. -/
def LogitsPreExpected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] (Sq H D Skv L : ℕ) (logits) (input),
    (sm90_fp8_mqa_logits_spec (𝕜 := 𝕜) Sq H D Skv L).Pre logits input ↔
      (ContextsFit L input ∧ (H = 32 ∨ H = 64) ∧ (D = 64 ∨ D = 128)) ∧
      (∀ i h d, |input.q i h d| ≤ 6) ∧ (∀ j d, |input.kv j d| ≤ 6) ∧ ∀ i h, |input.weights i h| ≤ 6

def PagedLogitsPreExpected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] (B Nn H D NP BS MB L S SPLIT : ℕ) (logits) (input),
    (sm90_fp8_paged_mqa_logits_spec (𝕜 := 𝕜) B Nn H D NP BS MB L S SPLIT).Pre logits input ↔
      (PagesFit L input.toPagedMqaLogitsIn ∧ 0 < B ∧ 1 ≤ Nn ∧ Nn ≤ 2 ∧ (H = 32 ∨ H = 64) ∧
        (D = 64 ∨ D = 128) ∧ BS = 64 ∧ 0 < L ∧ L % SPLIT = 0) ∧
      ScheduleCovers SPLIT input.toPagedMqaLogitsIn input.schedule_meta ∧
      (∀ b t h d, |input.q b t h d| ≤ 6) ∧ (∀ page j d, |input.kv_cache page j d| ≤ 6) ∧
      ∀ b t h, |input.weights b t h| ≤ 6

/-- The logits have the rows of whole blocks. -/
def Sm100LogitsPreExpected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] (Sq H D Skv L S NQB R SPLIT BQ : ℕ) (logits) (input),
    (sm100_mqa_logits_spec (𝕜 := 𝕜) Sq H D Skv L S NQB R SPLIT BQ).Pre logits input ↔
      (ContextsFit L input.toMqaLogitsIn ∧ (D = 32 ∨ D = 64 ∨ D = 128) ∧ 0 < Sq ∧ 0 < BQ ∧
        NQB = blocksFor Sq BQ ∧ R = NQB * BQ) ∧
      Sm100ScheduleCovers SPLIT BQ input ∧
      (∀ i h d, |input.q i h d| ≤ 6) ∧ (∀ j d, |input.kv j d| ≤ 6) ∧ ∀ i h, |input.weights i h| ≤ 6

def Sm100PagedLogitsPreExpected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] (Sq H D NP BS MB L S SPLIT : ℕ) (logits) (input),
    (sm100_paged_mqa_logits_spec (𝕜 := 𝕜) Sq H D NP BS MB L S SPLIT).Pre logits input ↔
      (PagesFit L input.toPagedMqaLogitsIn ∧ (BS = 32 ∨ BS = 64 ∨ BS = 128) ∧
        (D = 32 ∨ D = 64 ∨ D = 128) ∧ 0 < SPLIT ∧ TokensOrdered input) ∧
      TokenScheduleCovers SPLIT input ∧
      (∀ t n h d, |input.q t n h d| ≤ 6) ∧ (∀ page j d, |input.kv_cache page j d| ≤ 6) ∧
      ∀ t n h, |input.weights t n h| ≤ 6

/-! ### Launches -/

/-- One block for each worker, of the threads that move data and those that multiply. -/
def WorkersAre (env : SourceEnv) (workers : ℤ) (movers : String) : Prop :=
  GridIs env workers 1 1 ∧ BlockIs env (env.value movers + env.value "kNumMathThreads")

/-- The kernel multiplies by the scale of a key after the rectifier, so the scales are not negative. It
counts the blocks of keys a worker scores in 32 bits. -/
def LogitsLaunchExpected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] (Sq H D Skv L : ℕ),
    ∃ layout, (sm90_fp8_mqa_logits_spec (𝕜 := 𝕜) Sq H D Skv L).Layout = some layout ∧
      ∀ (env : SourceEnv) (logits) (input), Launches layout env logits input ↔
        env.value "seq_len" = Sq ∧ env.value "seq_len_kv" = Skv ∧ env.value "kNumHeads" = H ∧
        env.value "kHeadDim" = D ∧ (∀ j : Fin Skv, 0 ≤ env.array "tensor_map_kv_scales" j) ∧
        L ≤ env.value "stride_logits" ∧
        tileCount (tileCount (env.value "seq_len") (env.value "BLOCK_Q")) (env.value "kNumSMs") *
          tileCount (env.value "seq_len_kv") (env.value "BLOCK_KV") < 2 ^ 32 ∧
        WorkersAre env (env.value "kNumSMs") "kNumTMAThreads"

def PagedLogitsLaunchExpected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] (B Nn H D NP BS MB L S SPLIT : ℕ),
    ∃ layout, (sm90_fp8_paged_mqa_logits_spec (𝕜 := 𝕜) B Nn H D NP BS MB L S SPLIT).Layout = some layout ∧
      ∀ (env : SourceEnv) (logits) (input), Launches layout env logits input ↔
        env.value "batch_size" = B ∧ env.value "logits_stride" = L ∧ env.value "SPLIT_KV" = SPLIT ∧
        env.value "kNextN" = Nn ∧ env.value "kNumHeads" = H ∧ env.value "kHeadDim" = D ∧
        env.value "BLOCK_KV" = BS ∧ WorkersAre env S "kNumTMAThreads"

/-- The numbers of tokens and the stride are positive `int`s, but there may be no query. -/
def Sm100LogitsLaunchExpected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] (Sq H D Skv L S NQB R SPLIT BQ : ℕ),
    ∃ layout, (sm100_mqa_logits_spec (𝕜 := 𝕜) Sq H D Skv L S NQB R SPLIT BQ).Layout = some layout ∧
      ∀ (env : SourceEnv) (logits) (input), Launches layout env logits input ↔
        env.value "num_q_tokens" = Sq ∧ env.value "num_kv_tokens" = Skv ∧ env.value "kNumHeads" = H ∧
        env.value "kHeadDim" = D ∧ env.value "logits_stride" = L ∧ env.value "SPLIT_KV" = SPLIT ∧
        env.value "BLOCK_Q" = BQ ∧ tileCount (env.value "num_q_tokens") (env.value "BLOCK_Q") = NQB ∧
        Shared.roundUp (env.value "num_q_tokens") (env.value "BLOCK_Q") = R ∧ env.value "kNumSMs" = S ∧
        WorkersAre env S "kNumSpecializedThreads" ∧
        0 < env.value "num_kv_tokens" ∧ env.value "num_q_tokens" < 2 ^ 31 ∧
        env.value "num_kv_tokens" < 2 ^ 31 ∧ 0 < env.value "logits_stride" ∧
        env.value "logits_stride" < 2 ^ 31

def Sm100PagedLogitsLaunchExpected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] (Sq H D NP BS MB L S SPLIT : ℕ),
    ∃ layout, (sm100_paged_mqa_logits_spec (𝕜 := 𝕜) Sq H D NP BS MB L S SPLIT).Layout = some layout ∧
      ∀ (env : SourceEnv) (logits) (input), Launches layout env logits input ↔
        env.value "num_q_tokens_total" = Sq ∧ env.value "kNumHeads" = H ∧ env.value "kHeadDim" = D ∧
        env.value "PAGE_KV" = BS ∧ env.value "SPLIT_KV" = SPLIT ∧ env.value "logits_stride" = L ∧
        WorkersAre env S "kNumSpecializedThreads"

/-! ### Magnitudes and storage -/

section Magnitudes

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜]

/-- The score of the magnitudes, `0` for a key outside the cache. -/
def scoreMagnitude {H D : ℕ} (query : Fin H → Fin D → 𝕜) (key : Fin D → 𝕜) (weight : Fin H → 𝕜) : 𝕜 :=
  headScore (fun h d => |query h d|) key fun h => |weight h|

/-- What the error of a column is relative to: the score of the magnitudes in the row's context, the
old value by magnitude past it. -/
def logitsMagnitude {Sq H D Skv L : ℕ} (input : MqaLogitsIn 𝕜 Sq H D Skv) (logits : Fin Sq → Fin L → 𝕜)
    (i : Fin Sq) (c : Fin L) : 𝕜 :=
  let key := input.cu_seq_len_k_start i + (c : ℕ)
  if key < input.cu_seq_len_k_end i then
    scoreMagnitude (input.q i) (fun d => entry₂ (fun j d => |input.kv j d|) key d) (input.weights i)
  else |logits i c|

/-- As above with the pages of the request, then the rows of page 0 up to the end of the splits. -/
def pagedLogitsMagnitude {B Nn H D NP BS MB L : ℕ} (SPLIT : ℕ) (input : PagedMqaLogitsIn 𝕜 B Nn H D NP BS MB)
    (logits : Fin B → Fin Nn → Fin L → 𝕜) (b : Fin B) (t : Fin Nn) (p : Fin L) : 𝕜 :=
  let score (page : ℕ) := scoreMagnitude (input.q b t)
    (fun d => entry₃ (fun page j d => |input.kv_cache page j d|) page (p % BS) d) (input.weights b t)
  if (p : ℕ) < blocksFor (lastContext input b) BS * BS then
    score (entry₁ (input.block_table b) (p / BS)).toNat
  else if (p : ℕ) < max 1 (blocksFor (lastContext input b) SPLIT) * SPLIT then score 0
  else |logits b t p|

end Magnitudes

/-- The error of the FP8 products, their rectified and weighted sum: 2 percent of the magnitude, and
`6 / 10` for the products too small for the accumulator. -/
def logitsTolerance : Tolerance := .scaled (2 / 100) (6 / 10)

/-- A tensor map over `sizes` in boxes of `box`. -/
def boxMap (swizzle : ℤ) (box sizes : List ℤ) : Storage where
  box := some box
  swizzle := some swizzle
  extent := some sizes

/-- The rows of keys in a box of sm100: 128 where a split is no multiple of 256. -/
def keyRows (SPLIT : ℕ) : ℤ := if (SPLIT : ℤ).tmod 256 ≠ 0 then 128 else 256

/-! ### Layouts -/

/-- Queries head after head, keys as codes times one scale per key, the contexts by row and the logits
by `stride_logits`, read and written in place. -/
abbrev LogitsLayout (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] (Sq H D Skv L : ℕ)
    (layout : Shared.LayoutOf (sm90_fp8_mqa_logits_spec (𝕜 := 𝕜) Sq H D Skv L)) : Prop :=
  let spec := sm90_fp8_mqa_logits_spec (𝕜 := 𝕜) Sq H D Skv L
  Shaped layout
      ([dims [Sq, H, D], dims [Skv, D]] ++ scalars 2 ++
        [dims [Sq, H], dims [Sq], dims [Sq], dims [Sq, L]] ++ scalars 4 ++ [dims [Skv]] ++ scalars 2 ++
        [dims [3], dims [3]])
      [dims [Sq, L]] ∧
    ∀ (env : SourceEnv) (logits) (input),
      let outcome : Outcome _ _ _ := ⟨logits, input, spec.f_machine logits input, ()⟩
      let place (i : Fin Sq) (c : Fin L) : ℤ := i * env.value "stride_logits" + c
      Passes layout logits input "seq_len" Sq ∧ Passes layout logits input "seq_len_kv" Skv ∧
      Passes layout logits input "kNumHeads" H ∧ Passes layout logits input "kHeadDim" D ∧
      (∀ (i : Fin Sq) (h : Fin H) (d : Fin D),
        Reads layout env logits input [i, h, d] (input.q i h d) (env.value "tensor_map_q")
          ((i * H + h) * env.array "tensor_map_q.stride" 1 + d)
          (boxMap (env.value "kHeadDim") [env.value "kHeadDim", env.value "BLOCK_Q" * env.value "kNumHeads"]
            [env.value "kHeadDim", env.value "seq_len" * env.value "kNumHeads"])) ∧
      (∀ (d : Fin D) (j : Fin Skv),
        Dequantizes layout env logits input [j, d] (input.kv j d)
          (env.array "tensor_map_kv" (j * env.array "tensor_map_kv.stride" 1 + d) *
            env.array "tensor_map_kv_scales" j)) ∧
      Maps layout env (env.value "tensor_map_kv")
        (boxMap (env.value "kHeadDim") [env.value "kHeadDim", env.value "BLOCK_KV"]
          [env.value "kHeadDim", env.value "seq_len_kv"]) ∧
      Maps layout env (env.value "tensor_map_kv_scales")
        (boxMap 0 [env.value "BLOCK_KV", 1] [Shared.roundUp (env.value "seq_len_kv") 4, 1]) ∧
      (∀ (i : Fin Sq) (h : Fin H),
        Reads layout env logits input [i, h] (input.weights i h) (env.value "tensor_map_weights")
          (i * env.array "tensor_map_weights.stride" 1 + h)
          (boxMap 0 [env.value "kNumHeads", env.value "BLOCK_Q"]
            [env.value "kNumHeads", env.value "seq_len"])) ∧
      (∀ i : Fin Sq,
        Reads layout env logits input [i] (input.cu_seq_len_k_start i) (env.value "cu_seq_len_k_start")
          i) ∧
      (∀ i : Fin Sq,
        Reads layout env logits input [i] (input.cu_seq_len_k_end i) (env.value "cu_seq_len_k_end") i) ∧
      (∀ (i : Fin Sq) (c : Fin L),
        Reads layout env logits input [i, c] (logits i c) (env.value "logits") (place i c)) ∧
      (∀ (i : Fin Sq) (c : Fin L),
        Writes layout env outcome [i, c] (outcome.state i c) (env.value "logits") (place i c)
          { tolerance := some logitsTolerance,
            allocated := some (env.value "logits",
              Shared.roundUp (env.value "seq_len") (env.value "BLOCK_Q") * env.value "stride_logits") }
          (some (logitsMagnitude input logits i c)))

def LogitsLayoutExpected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] (Sq H D Skv L : ℕ),
    let spec := sm90_fp8_mqa_logits_spec (𝕜 := 𝕜) Sq H D Skv L
    ∃ layout, spec.Layout = some layout ∧ LogitsLayout 𝕜 Sq H D Skv L layout

/-- As above with pages of keys, and the schedule as pairs of a request and a split. A box has the queries
of one token, or of two where the kernel takes them together. -/
abbrev PagedLogitsLayout (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] (B Nn H D NP BS MB L S SPLIT : ℕ)
    (layout : Shared.LayoutOf (sm90_fp8_paged_mqa_logits_spec (𝕜 := 𝕜) B Nn H D NP BS MB L S SPLIT)) : Prop :=
  let spec := sm90_fp8_paged_mqa_logits_spec (𝕜 := 𝕜) B Nn H D NP BS MB L S SPLIT
  Shaped layout
      ([dims [B, Nn, H, D], dims [NP, BS, D]] ++ scalars 2 ++
        [dims [B, Nn, H], dims [B, Nn], dims [B, MB], dims [S + 1, 2], dims [B, Nn, L]] ++ scalars 7 ++
        [dims [3], dims [3]])
      [dims [B, Nn, L]] ∧
    ∀ (env : SourceEnv) (logits) (input),
      let outcome : Outcome _ _ _ := ⟨logits, input, spec.f_machine logits input, ()⟩
      let place (b : Fin B) (t : Fin Nn) (p : Fin L) : ℤ := (b * Nn + t) * env.value "logits_stride" + p
      let tokens : ℤ := if env.value "kIsVarlen" = 1 ∨ 2 ≤ env.value "kNextN" then 2 else 1
      Passes layout logits input "batch_size" B ∧ Passes layout logits input "logits_stride" L ∧
      Passes layout logits input "SPLIT_KV" SPLIT ∧ Passes layout logits input "kNextN" Nn ∧
      Passes layout logits input "kNumHeads" H ∧ Passes layout logits input "kHeadDim" D ∧
      Passes layout logits input "BLOCK_KV" BS ∧
      (∀ (b : Fin B) (t : Fin Nn) (h : Fin H) (d : Fin D),
        Reads layout env logits input [b, t, h, d] (input.q b t h d) (env.value "tensor_map_q")
          (((b * Nn + t) * H + h) * env.array "tensor_map_q.stride" 1 + d)
          (boxMap (env.value "kHeadDim") [env.value "kHeadDim", tokens * env.value "kNumHeads"]
            [env.value "kHeadDim", env.value "batch_size" * env.value "kNextN" * env.value "kNumHeads"])) ∧
      (∀ (d : Fin D) (page : Fin NP) (j : Fin BS),
        Dequantizes layout env logits input [page, j, d] (input.kv_cache page j d)
          (env.array "tensor_map_kv" (page * env.array "tensor_map_kv.stride" 2 +
              j * env.array "tensor_map_kv.stride" 1 + d) *
            env.array "tensor_map_kv_scales" (page * env.array "tensor_map_kv_scales.stride" 1 + j))) ∧
      Maps layout env (env.value "tensor_map_kv")
        { box := some [env.value "kHeadDim", env.value "BLOCK_KV", 1],
          swizzle := some (env.value "kHeadDim") } ∧
      Maps layout env (env.value "tensor_map_kv_scales")
        { box := some [env.value "BLOCK_KV", 1], swizzle := some 0 } ∧
      (∀ (b : Fin B) (t : Fin Nn) (h : Fin H),
        Reads layout env logits input [b, t, h] (input.weights b t h) (env.value "tensor_map_weights")
          ((b * Nn + t) * env.array "tensor_map_weights.stride" 1 + h)
          (boxMap 0 [env.value "kNumHeads", tokens]
            [env.value "kNumHeads", env.value "batch_size" * env.value "kNextN"])) ∧
      (∀ (b : Fin B) (t : Fin Nn),
        Reads layout env logits input [b, t] (input.context_lens b t) (env.value "context_lens")
          (b * Nn + t)) ∧
      (∀ (b : Fin B) (slot : Fin MB),
        Reads layout env logits input [b, slot] (input.block_table b slot) (env.value "block_table")
          (b * env.value "block_table_stride" + slot)) ∧
      (∀ (worker : Fin (S + 1)) (part : Fin 2),
        Reads layout env logits input [worker, part] (input.schedule_meta worker part)
          (env.value "schedule_meta") (worker * 2 + part)) ∧
      (∀ (b : Fin B) (t : Fin Nn) (p : Fin L),
        Reads layout env logits input [b, t, p] (logits b t p) (env.value "logits") (place b t p)) ∧
      (∀ (b : Fin B) (t : Fin Nn) (p : Fin L),
        Writes layout env outcome [b, t, p] (outcome.state b t p) (env.value "logits") (place b t p)
          { tolerance := some logitsTolerance }
          (some (pagedLogitsMagnitude SPLIT input.toPagedMqaLogitsIn logits b t p)))

def PagedLogitsLayoutExpected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] (B Nn H D NP BS MB L S SPLIT : ℕ),
    let spec := sm90_fp8_paged_mqa_logits_spec (𝕜 := 𝕜) B Nn H D NP BS MB L S SPLIT
    ∃ layout, spec.Layout = some layout ∧ PagedLogitsLayout 𝕜 B Nn H D NP BS MB L S SPLIT layout

/-- The codes of the queries and keys have one byte of scale for 32 elements. The schedule is the
starts, then the counts, then from the next even word the spans of the blocks of rows. The kernel has no
tolerance: the logits are exact. -/
abbrev Sm100LogitsLayout (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] (Sq H D Skv L S NQB R SPLIT BQ : ℕ)
    (layout : Shared.LayoutOf (sm100_mqa_logits_spec (𝕜 := 𝕜) Sq H D Skv L S NQB R SPLIT BQ)) : Prop :=
  let spec := sm100_mqa_logits_spec (𝕜 := 𝕜) Sq H D Skv L S NQB R SPLIT BQ
  Shaped layout
      ([dims [Sq, H, D], dims [Skv, D], dims [Sq, H]] ++ scalars 4 ++
        [dims [Sq], dims [Sq], dims [S, 2], dims [S], dims [NQB, 2], dims [R, L]] ++ scalars 10 ++
        [dims [3], dims [3]] ++ scalars 1)
      [dims [R, L]] ∧
    ∀ (env : SourceEnv) (logits) (input),
      let outcome : Outcome _ _ _ := ⟨logits, input, spec.f_machine logits input, ()⟩
      let place (r : Fin R) (c : Fin L) : ℤ := r * env.value "logits_stride" + c
      let blocks : ℤ :=
        (env.value "num_q_tokens" + env.value "BLOCK_Q" - 1).tdiv (env.value "BLOCK_Q")
      Passes layout logits input "num_q_tokens" Sq ∧ Passes layout logits input "num_kv_tokens" Skv ∧
      Passes layout logits input "kNumHeads" H ∧ Passes layout logits input "kHeadDim" D ∧
      Passes layout logits input "logits_stride" L ∧ Passes layout logits input "SPLIT_KV" SPLIT ∧
      Passes layout logits input "BLOCK_Q" BQ ∧ Passes layout logits input "kNumSMs" S ∧
      Derives layout env logits input [] NQB blocks ∧
      Derives layout env logits input [] R (blocks * env.value "BLOCK_Q") ∧
      (∀ (i : Fin Sq) (h : Fin H) (d : Fin D),
        Dequantizes layout env logits input [i, h, d] (input.q i h d)
          (env.array "tensor_map_q" ((i * H + h) * env.array "tensor_map_q.stride" 1 + d) *
            byteScale env "tensor_map_sf_q" (i * env.array "tensor_map_sf_q.stride" 1 + h) d)) ∧
      (∀ (d : Fin D) (j : Fin Skv),
        Dequantizes layout env logits input [j, d] (input.kv j d)
          (env.array "tensor_map_kv" (j * env.array "tensor_map_kv.stride" 1 + d) *
            byteScale env "tensor_map_sf_kv" j d)) ∧
      Maps layout env (env.value "tensor_map_q") (boxMap D [D, BQ * H] [D, Sq * H]) ∧
      Maps layout env (env.value "tensor_map_sf_q") (boxMap 0 [H, BQ] [H, Sq]) ∧
      Maps layout env (env.value "tensor_map_kv") (boxMap D [D, keyRows SPLIT] [D, Skv]) ∧
      Maps layout env (env.value "tensor_map_sf_kv")
        (boxMap 0 [keyRows SPLIT, 1] [Shared.roundUp Skv 4, 1]) ∧
      (∀ (i : Fin Sq) (h : Fin H),
        Reads layout env logits input [i, h] (input.weights i h) (env.value "tensor_map_weights")
          (i * env.array "tensor_map_weights.stride" 1 + h) (boxMap 0 [Shared.roundUp H 8, BQ] [H, Sq])) ∧
      (∀ i : Fin Sq,
        Reads layout env logits input [i] (input.cu_seq_len_k_start i) (env.value "cu_seq_len_k_start")
          i) ∧
      (∀ i : Fin Sq,
        Reads layout env logits input [i] (input.cu_seq_len_k_end i) (env.value "cu_seq_len_k_end") i) ∧
      (∀ (worker : Fin S) (part : Fin 2),
        Reads layout env logits input [worker, part] (input.starts worker part)
          (env.value "schedule_meta") (worker * 2 + part)) ∧
      (∀ worker : Fin S,
        Reads layout env logits input [worker] (input.counts worker) (env.value "schedule_meta")
          (2 * S + worker)) ∧
      (∀ (part : Fin 2) (block : Fin NQB),
        Reads layout env logits input [block, part] (input.spans block part) (env.value "schedule_meta")
          ((3 * S + 1 : ℤ).tdiv 2 * 2 + block * 2 + part)) ∧
      (∀ (r : Fin R) (c : Fin L),
        Reads layout env logits input [r, c] (logits r c) (env.value "logits") (place r c)) ∧
      (∀ (r : Fin R) (c : Fin L),
        Writes layout env outcome [r, c] (outcome.state r c) (env.value "logits") (place r c))

def Sm100LogitsLayoutExpected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] (Sq H D Skv L S NQB R SPLIT BQ : ℕ),
    let spec := sm100_mqa_logits_spec (𝕜 := 𝕜) Sq H D Skv L S NQB R SPLIT BQ
    ∃ layout, spec.Layout = some layout ∧ Sm100LogitsLayout 𝕜 Sq H D Skv L S NQB R SPLIT BQ layout

abbrev Sm100PagedLogitsLayout (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] (Sq H D NP BS MB L S SPLIT : ℕ)
    (layout : Shared.LayoutOf (sm100_paged_mqa_logits_spec (𝕜 := 𝕜) Sq H D NP BS MB L S SPLIT)) : Prop :=
  let spec := sm100_paged_mqa_logits_spec (𝕜 := 𝕜) Sq H D NP BS MB L S SPLIT
  Shaped layout
      ([dims [Sq, 1, H, D], dims [NP, BS, D], dims [Sq, 1, H]] ++ scalars 4 ++
        [dims [Sq, 1], dims [Sq, MB], dims [Sq], dims [S + 1, 2], dims [Sq, 1, L]] ++ scalars 6 ++
        [dims [3], dims [3]])
      [dims [Sq, 1, L]] ∧
    ∀ (env : SourceEnv) (logits) (input),
      let outcome : Outcome _ _ _ := ⟨logits, input, spec.f_machine logits input, ()⟩
      let place (t : Fin Sq) (p : Fin L) : ℤ := t * env.value "logits_stride" + p
      Passes layout logits input "num_q_tokens_total" Sq ∧ Passes layout logits input "kNumHeads" H ∧
      Passes layout logits input "kHeadDim" D ∧ Passes layout logits input "PAGE_KV" BS ∧
      Passes layout logits input "SPLIT_KV" SPLIT ∧ Passes layout logits input "logits_stride" L ∧
      (∀ (t : Fin Sq) (n : Fin 1) (h : Fin H) (d : Fin D),
        Dequantizes layout env logits input [t, n, h, d] (input.q t n h d)
          (env.array "tensor_map_q" ((t * H + h) * env.array "tensor_map_q.stride" 1 + d) *
            byteScale env "tensor_map_sf_q" (t * env.array "tensor_map_sf_q.stride" 1 + h) d)) ∧
      (∀ (d : Fin D) (page : Fin NP) (j : Fin BS),
        Dequantizes layout env logits input [page, j, d] (input.kv_cache page j d)
          (env.array "tensor_map_kv" (page * env.array "tensor_map_kv.stride" 2 +
              j * env.array "tensor_map_kv.stride" 1 + d) *
            byteScale env "tensor_map_sf_kv" (page * env.array "tensor_map_sf_kv.stride" 1 + j) d)) ∧
      Maps layout env (env.value "tensor_map_q")
        (boxMap D [D, env.value "BLOCK_Q" * H] [D, Sq * H]) ∧
      Maps layout env (env.value "tensor_map_sf_q") (boxMap 0 [H, env.value "BLOCK_Q"] [H, Sq]) ∧
      Maps layout env (env.value "tensor_map_kv") (boxMap D [D, BS, 1] [D, BS, NP]) ∧
      Maps layout env (env.value "tensor_map_sf_kv") (boxMap 0 [BS, 1] [BS, NP]) ∧
      (∀ (t : Fin Sq) (n : Fin 1) (h : Fin H),
        Reads layout env logits input [t, n, h] (input.weights t n h) (env.value "tensor_map_weights")
          (t * env.array "tensor_map_weights.stride" 1 + h)
          (boxMap 0 [Shared.roundUp H 8, env.value "BLOCK_Q"] [H, Sq])) ∧
      (∀ (t : Fin Sq) (n : Fin 1),
        Reads layout env logits input [t, n] (input.context_lens t n) (env.value "context_lens") t) ∧
      (∀ (t : Fin Sq) (slot : Fin MB),
        Reads layout env logits input [t, slot] (input.block_table t slot) (env.value "block_table")
          (t * env.value "block_table_stride" + slot)) ∧
      (∀ t : Fin Sq,
        Reads layout env logits input [t] (input.indices t) (env.value "indices") t) ∧
      (∀ (worker : Fin (S + 1)) (part : Fin 2),
        Reads layout env logits input [worker, part] (input.schedule_meta worker part)
          (env.value "schedule_meta") (worker * 2 + part)) ∧
      (∀ (t : Fin Sq) (n : Fin 1) (p : Fin L),
        Reads layout env logits input [t, n, p] (logits t n p) (env.value "logits") (place t p)) ∧
      (∀ (t : Fin Sq) (n : Fin 1) (p : Fin L),
        Writes layout env outcome [t, n, p] (outcome.state t n p) (env.value "logits") (place t p))

def Sm100PagedLogitsLayoutExpected : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] (Sq H D NP BS MB L S SPLIT : ℕ),
    let spec := sm100_paged_mqa_logits_spec (𝕜 := 𝕜) Sq H D NP BS MB L S SPLIT
    ∃ layout, spec.Layout = some layout ∧ Sm100PagedLogitsLayout 𝕜 Sq H D NP BS MB L S SPLIT layout

end AMDGPU.Shared.Gemm
