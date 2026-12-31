import AMDGPU.Lowering.Shared.KernelFlash2Spec
import AMDGPU.Lowering.Shared.KernelLayout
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

/-- Where `dot_do_o` reads `O`, `dO` and `dq_accum`, and writes `dsoftmax_sum`. `dq_accum` is an
output exactly in the clearing build. -/
def DotDoOLayoutExpected : Prop :=
  ∀ (B H D : ℕ) (seqlen_q : Fin B → ℕ) (clear : Bool),
    let spec := flash_bwd_dot_do_o_kernel_spec (𝕜 := ℝ) B H D seqlen_q clear
    ∃ layout, spec.Layout = some layout ∧
      layout.outputs.length = (if clear then 2 else 1) ∧
      ∀ (env : SourceEnv) (tiles : ℕ), HasTile env tiles →
      ∀ (state) (input) (b : Fin B) (i : Fin (seqlen_q b)) (h : Fin H) (d : Fin D),
        let outcome : Outcome _ _ _ :=
          ⟨state, input, spec.f_machine state input, spec.f_math state input⟩
        let accum := env.value "params.dq_accum_ptr"
        Derives layout env state input [b] (seqlen_q b)
          (problemLength env "params.cu_seqlens_q" "params.seqlen_q" b) ∧
        Passes layout state input "Clear_dQaccum" input.Clear_dQaccum ∧
        Passes layout state input "Clear_dQaccum" clear ∧
        Reads layout env state input [b, i, h, d] (input.o b i h d) (env.value "params.o_ptr")
          (rowOffset env "params.o" "params.cu_seqlens_q" b i h + d) ∧
        Reads layout env state input [b, i, h, d] (input.dout b i h d) (env.value "params.do_ptr")
          (rowOffset env "params.do" "params.cu_seqlens_q" b i h + d) ∧
        Reads layout env state input [b, i, h, d] (state b i h d) accum
          (accumOffset env tiles b i h d) ∧
        Writes layout env outcome [b, h, i] (outcome.output.dsoftmax_sum b h i)
          (env.value "params.dsoftmax_sum")
          (dsoftmaxOffset env b h i) ∧
        (clear = true → Writes layout env outcome [b, i, h, d] (outcome.state b i h d) accum
          (accumOffset env tiles b i h d))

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

end Gradients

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

/-- Where the gradient kernel reads its inputs and writes `dq_accum`, `dk` and `dv`. A deterministic
launch deals the key blocks to the splits in turn. Any other launch has one split. -/
def DqDkDvLayoutExpected : Prop :=
  ∀ (B Hk G D Lk Nsplit : ℕ) (seqlen_q seqlen_k : Fin B → ℕ),
    let spec := flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel_spec (𝕜 := ℝ) B Hk G D Lk Nsplit
      seqlen_q seqlen_k
    ∃ layout, spec.Layout = some layout ∧ layout.outputs.length = 3 ∧
      ∀ (env : SourceEnv) (tiles : ℕ), HasTile env tiles →
      ∀ (state) (input) (s : Fin Nsplit) (b : Fin B) (i : Fin (seqlen_q b)) (j : Fin (seqlen_k b))
        (h : Fin (Hk * G)) (g : Fin Hk) (d : Fin D),
        let outcome : Outcome _ _ _ :=
          ⟨state, input, spec.f_machine state input, spec.f_math state input⟩
        let read {β : Type} (index : List ℕ) (value : β) (name seqlens : String) :=
          Reads layout env state input (index ++ [d.val]) value (env.value (name ++ "_ptr"))
            (rowOffset env name seqlens (index.getD 0 0) (index.getD 1 0) (index.getD 2 0) + d)
        let write (value : ℝ) (name : String) :=
          Writes layout env outcome [b, j, h, d] value (env.value (name ++ "_ptr"))
            (rowOffset env name "params.cu_seqlens_k" b j h + d)
        let accum := env.value "params.dq_accum_ptr"
        let split := s * env.value "params.dq_accum_split_stride"
        Derives layout env state input [b] (seqlen_q b)
          (problemLength env "params.cu_seqlens_q" "params.seqlen_q" b) ∧
        Derives layout env state input [b] (seqlen_k b)
          (problemLength env "params.cu_seqlens_k" "params.seqlen_k" b) ∧
        Derives layout env state input [] Nsplit
          (if env.value "params.deterministic" ≠ 0 then env.value "gridDim.x" else 1) ∧
        (∀ key : Fin Lk, Derives layout env state input [key] (input.keySplit key)
          (if env.value "params.deterministic" ≠ 0 then
            ((key : ℤ).tdiv (env.value "Kernel_traits.kBlockN")).tmod (env.value "gridDim.x")
          else 0)) ∧
        read [b, i, h] (input.q b i h d) "params.q" "params.cu_seqlens_q" ∧
        read [b, j, g] (input.k b j g d) "params.k" "params.cu_seqlens_k" ∧
        read [b, j, g] (input.v b j g d) "params.v" "params.cu_seqlens_k" ∧
        read [b, i, h] (input.dout b i h d) "params.do" "params.cu_seqlens_q" ∧
        Passes layout state input "params.scale_softmax" input.scale_softmax ∧
        Passes layout state input "params.softcap" input.softcap ∧
        Passes layout state input "params.window_size_left" input.window_size_left ∧
        Passes layout state input "params.window_size_right" input.window_size_right ∧
        Reads layout env state input [b, h] (input.alibi_slopes.map fun slopes => slopes b h)
          (env.value "params.alibi_slopes_ptr")
          (b * env.value "params.alibi_slopes_batch_stride" + h) ∧
        Reads layout env state input [b, h, i] (input.softmax_lse b h i)
          (env.value "params.softmax_lse_ptr")
          (if env.value "params.unpadded_lse" ≠ 0 then
            h * env.value "params.total_q" + i +
              (if env.value "params.cu_seqlens_q" ≠ 0 then env.array "params.cu_seqlens_q" b
                else b * env.value "params.seqlen_q")
          else (b * env.value "params.h" + h) * env.value "params.seqlen_q" + i) ∧
        Reads layout env state input [b, h, i] (input.dsoftmax_sum b h i)
          (env.value "params.dsoftmax_sum")
          (dsoftmaxOffset env b h i) ∧
        Reads layout env state input [s, b, i, h, d] (state s b i h d) accum
          (split + accumOffset env tiles b i h d) ∧
        Writes layout env outcome [s, b, i, h, d] (outcome.state s b i h d) accum
          (split + accumOffset env tiles b i h d) ∧
        write (outcome.output.dk b j h d) "params.dk" ∧
        write (outcome.output.dv b j h d) "params.dv"

/-! ### `flash_bwd_convert_dq_kernel` -/

/-- `dq` sums the splits and applies the scale left out of `dq_accum`. -/
def ConvertDqExpected : Prop :=
  ∀ (Nsplit B H D : ℕ) (seqlen_q : Fin B → ℕ) (input) (b : Fin B) (i : Fin (seqlen_q b)) (h : Fin H)
    (d : Fin D),
    ((flash_bwd_convert_dq_kernel_spec (𝕜 := ℝ) Nsplit B H D seqlen_q).f_math () input).dq b i h d =
      ∑ s, input.scale_softmax_rp_dropout * input.dq_accum s b i h d

/-- Where `convert_dq` reads `dq_accum` and writes `dq`. -/
def ConvertDqLayoutExpected : Prop :=
  ∀ (Nsplit B H D : ℕ) (seqlen_q : Fin B → ℕ),
    let spec := flash_bwd_convert_dq_kernel_spec (𝕜 := ℝ) Nsplit B H D seqlen_q
    ∃ layout, spec.Layout = some layout ∧ layout.outputs.length = 1 ∧
      ∀ (env : SourceEnv) (tiles : ℕ), HasTile env tiles →
      ∀ (input) (s : Fin Nsplit) (b : Fin B) (i : Fin (seqlen_q b)) (h : Fin H) (d : Fin D),
        let outcome : Outcome _ _ _ := ⟨(), input, (), spec.f_math () input⟩
        Derives layout env () input [b] (seqlen_q b)
          (problemLength env "params.cu_seqlens_q" "params.seqlen_q" b) ∧
        Passes layout () input "nsplits" Nsplit ∧
        Passes layout () input "params.scale_softmax_rp_dropout" input.scale_softmax_rp_dropout ∧
        Reads layout env () input [s, b, i, h, d] (input.dq_accum s b i h d)
          (env.value "params.dq_accum_ptr")
          (s * env.value "params.dq_accum_split_stride" + accumOffset env tiles b i h d) ∧
        Writes layout env outcome [b, i, h, d] (outcome.output.dq b i h d)
          (env.value "params.dq_ptr") (rowOffset env "params.dq" "params.cu_seqlens_q" b i h + d)

end AMDGPU.Shared.Flash2
