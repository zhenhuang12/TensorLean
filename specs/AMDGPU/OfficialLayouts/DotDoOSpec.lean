import AMDGPU.Lowering.LoweredSimp
import CUDA.flash_attention_2.src.csrc.flash_attn.src.flash_bwd_launch_template
import Mathlib.Basic.Real.Basic

/-!
The arithmetic `amd_lowered_simp` must reach on the official FlashAttention-2 specification of
`flash_bwd_dot_do_o_kernel`, written in the layout notation. No AMD kernel is claimed here. The
binding is an example that puts the fields of `params` in kernel arguments.
-/

namespace AMDGPU.OfficialLayouts

open AMDGPU.Lowering Spec Spec.Numerics
open CUDA.flash_attention_2.src.csrc.flash_attn.src.flash_bwd_launch_template

/-- The `bytes` bytes at `address` are the code of the real `x`. -/
def StoredReal (format : FloatFormat) (bytes : ℕ) (memory : Memory) (address : ℤ) (x : ℝ) : Prop :=
  0 ≤ address ∧ ∃ q : ℚ, (q : ℝ) = x ∧
    floatValue format (loadNat memory address.toNat bytes) = some (.ofReal q)

namespace DotDoO

/-- The arguments that both ways to give the batch have, and the template's constants. -/
def shared : List (String × SrcVar) :=
  [("params.o_ptr", .kernarg 0 (.pointer (.float .bf16))),
   ("params.do_ptr", .kernarg 8 (.pointer (.float .bf16))),
   ("params.dsoftmax_sum", .kernarg 16 (.pointer (.float .fp32))),
   ("params.dq_accum_ptr", .kernarg 24 (.pointer (.float .fp32))),
   ("params.seqlen_q_rounded", .kernarg 32 (.int .w32 true)),
   ("params.b", .kernarg 36 (.int .w32 true)), ("params.h", .kernarg 40 (.int .w32 true)),
   ("params.d", .kernarg 44 (.int .w32 true)), ("params.d_rounded", .kernarg 48 (.int .w32 true)),
   ("params.seqlen_q", .kernarg 52 (.int .w32 true)),
   ("params.o_batch_stride", .kernarg 56 (.int .w64 true)),
   ("params.o_row_stride", .kernarg 64 (.int .w64 true)),
   ("params.o_head_stride", .kernarg 72 (.int .w64 true)),
   ("params.do_batch_stride", .kernarg 80 (.int .w64 true)),
   ("params.do_row_stride", .kernarg 88 (.int .w64 true)),
   ("params.do_head_stride", .kernarg 96 (.int .w64 true)),
   ("params.p_dropout", .kernarg 104 (.float .fp32)),
   ("Kernel_traits.kBlockM", .compileTime 64), ("Kernel_traits.kHeadDim", .compileTime 128),
   ("Kernel_traits.AtomLayoutMdQ", .compileTime 2), ("Kernel_traits.kNWarps", .compileTime 8),
   ("Clear_dQaccum", .compileTime 1)]

/-- Sequences of one length: `cu_seqlens_q` is not given. -/
def batched : Binding := Binding.ofVars (("params.unpadded_lse", .compileTime 0) :: shared)

/-- Sequences of different lengths, whose first rows `cu_seqlens_q` lists. -/
def varlen : Binding := Binding.ofVars (("params.unpadded_lse", .compileTime 1) ::
  ("params.cu_seqlens_q", .kernarg 112 (.pointer (.int .w32 true))) ::
  ("params.total_q", .kernarg 120 (.int .w32 true)) :: shared)

/-- The row and column of query row `i` and channel `d` within `dq_accum`'s tiles of 64 rows. -/
def tileRow (i d : ℕ) : ℕ :=
  i / 64 * 64 + i % 64 / 16 % 2 + 2 * (d / 8 % 4) + 8 * (d % 2) + 16 * (i % 64 / 8 % 2) +
    32 * (i % 64 / 32)
def tileColumn (i d : ℕ) : ℕ := 4 * (i % 64 % 8) + d / 2 % 4 + 32 * (d / 32)

section
variable (L : Dispatch) (memory : Memory)

def pointer (offset : ℕ) : ℤ := loadNat L.kernarg offset 8
def arg32 (offset : ℕ) : ℤ := loadInt L.kernarg offset .w32 true
def arg64 (offset : ℕ) : ℤ := loadInt L.kernarg offset .w64 true

/-- Entry `b` of `cu_seqlens_q`. -/
def firstRow (b : ℕ) : ℤ := loadInt memory (loadNat L.kernarg 112 8 + 4 * b) .w32 true

end

/-- At exit each sum and each cleared accumulator is a binary32 number at its place. -/
def BatchedExitExpected : Prop :=
  ∀ (B H D : ℕ) (rows : Fin B → ℕ) (L : Dispatch) (memory : Memory)
    (state : (b : Fin B) → Tensor ℝ [rows b, H, D])
    (input : flash_bwd_dot_do_o_kernel_In ℝ B H D rows),
    let padded := arg32 L 32
    let heads := arg32 L 40
    let width := arg32 L 48
    ExitHolds ℝ (flash_bwd_dot_do_o_kernel_spec B H D rows true) batched L state input memory ↔
      (∀ (b : Fin B) (h : Fin H) (i : Fin (rows b)),
        StoredReal .fp32 4 memory (pointer L 16 + 4 * ((b * heads + h) * padded + i))
          (∑ d, input.dout b i h d * input.o b i h d)) ∧
      ∀ (b : Fin B) (i : Fin (rows b)) (h : Fin H) (d : Fin D),
        StoredReal .fp32 4 memory (pointer L 24 +
          4 * ((b * padded + tileRow i d) * (heads * width) + h * width + tileColumn i d))
          (if input.Clear_dQaccum then 0 else state b i h d)

/-- With `cu_seqlens_q` a sequence's rows start at the entry read from memory. -/
def VarlenExitExpected : Prop :=
  ∀ (B H D : ℕ) (rows : Fin B → ℕ) (L : Dispatch) (memory : Memory)
    (state : (b : Fin B) → Tensor ℝ [rows b, H, D])
    (input : flash_bwd_dot_do_o_kernel_In ℝ B H D rows),
    let heads := arg32 L 40
    let width := arg32 L 48
    let padded := arg32 L 120 + 128 * arg32 L 36
    pointer L 112 ≠ 0 →
    (ExitHolds ℝ (flash_bwd_dot_do_o_kernel_spec B H D rows true) varlen L state input memory ↔
      (∀ (b : Fin B) (h : Fin H) (i : Fin (rows b)),
        StoredReal .fp32 4 memory
          (pointer L 16 + 4 * (h * padded + 128 * b + i + firstRow L memory b))
          (∑ d, input.dout b i h d * input.o b i h d)) ∧
      ∀ (b : Fin B) (i : Fin (rows b)) (h : Fin H) (d : Fin D),
        StoredReal .fp32 4 memory (pointer L 24 +
          4 * ((firstRow L memory b + 128 * b + tileRow i d) * (heads * width) + h * width +
            tileColumn i d)) (if input.Clear_dQaccum then 0 else state b i h d))

/-- At launch the tensors are BF16 at strides given as arguments, the sizes and the dispatch fit
them, and every condition of the layout is one on arguments. -/
def BatchedLaunchExpected : Prop :=
  ∀ (B H D : ℕ) (rows : Fin B → ℕ) (L : Dispatch) (memory : Memory)
    (state : (b : Fin B) → Tensor ℝ [rows b, H, D])
    (input : flash_bwd_dot_do_o_kernel_In ℝ B H D rows),
    let padded := arg32 L 32
    let heads := arg32 L 40
    let channels := arg32 L 44
    let width := arg32 L 48
    let length := arg32 L 52
    let strides := [56, 64, 72, 80, 88, 96].map (arg64 L)
    LaunchHolds ℝ (flash_bwd_dot_do_o_kernel_spec B H D rows true) batched L state input memory ↔
      ((∀ b i h d, |input.o b i h d| ≤ sigmaRange) ∧ ∀ b i h d, |input.dout b i h d| ≤ sigmaRange) ∧
      (∀ (b : Fin B) (i : Fin (rows b)) (h : Fin H) (d : Fin D), StoredReal .bf16 2 memory
        (pointer L 0 + 2 * (b * arg64 L 56 + i * arg64 L 64 + h * arg64 L 72 + d))
        (input.o b i h d)) ∧
      (∀ (b : Fin B) (i : Fin (rows b)) (h : Fin H) (d : Fin D), StoredReal .bf16 2 memory
        (pointer L 8 + 2 * (b * arg64 L 80 + i * arg64 L 88 + h * arg64 L 96 + d))
        (input.dout b i h d)) ∧
      (∀ b, length = rows b) ∧ input.Clear_dQaccum = true ∧
      arg32 L 36 = B ∧ heads = H ∧ channels = D ∧
      width = (if channels ≤ 128 then (channels + 31).tdiv 32 * 32
        else (channels + 63).tdiv 64 * 64) ∧
      padded = (length + 127).tdiv 128 * 128 ∧
      (16 ∣ pointer L 0 ∧ 16 ∣ pointer L 8 ∧ 16 ∣ pointer L 24) ∧
      pointer L 24 + 4 * (arg32 L 36 * padded * heads * width) ≤ 2 ^ 64 ∧
      (∀ stride ∈ strides, 8 ∣ stride) ∧ (∀ stride ∈ strides, 0 ≤ stride) ∧
      (∃ q : ℚ, (q : ℝ) = 1 ∧ floatValue .fp32 (loadNat L.kernarg 104 4) = some (.ofReal q)) ∧
      ((L.groups.x : ℤ) = (length + 63).tdiv 64 ∧ (L.groups.y : ℤ) = arg32 L 36 ∧
        (L.groups.z : ℤ) = heads) ∧
      (channels ≤ 128 ∧ 8 ∣ channels ∧ 96 < channels) ∧
      (L.groupSize.x = 256 ∧ L.groupSize.y = 1 ∧ L.groupSize.z = 1) ∧
      ∀ (b : Fin B) (i : Fin (rows b)) (h : Fin H) (d : Fin D),
        StoredReal .fp32 4 memory (pointer L 24 +
          4 * ((b * padded + tileRow i d) * (heads * width) + h * width + tileColumn i d))
          (state b i h d)

/-- With `cu_seqlens_q` a sequence's rows start at the entry read from memory, for each tensor. The
entries' differences are the lengths, and they increase from 0 to at most `total_q`. -/
def VarlenLaunchExpected : Prop :=
  ∀ (B H D : ℕ) (rows : Fin B → ℕ) (L : Dispatch) (memory : Memory)
    (state : (b : Fin B) → Tensor ℝ [rows b, H, D])
    (input : flash_bwd_dot_do_o_kernel_In ℝ B H D rows),
    let first := firstRow L memory
    let batch := arg32 L 36
    let heads := arg32 L 40
    let channels := arg32 L 44
    let width := arg32 L 48
    let length := arg32 L 52
    let total := arg32 L 120
    let last := pointer L 112 + 4 * batch
    let strides := [56, 64, 72, 80, 88, 96].map (arg64 L)
    pointer L 112 ≠ 0 →
    (LaunchHolds ℝ (flash_bwd_dot_do_o_kernel_spec B H D rows true) varlen L state input memory ↔
      ((∀ b i h d, |input.o b i h d| ≤ sigmaRange) ∧ ∀ b i h d, |input.dout b i h d| ≤ sigmaRange) ∧
      (∀ (b : Fin B) (i : Fin (rows b)) (h : Fin H) (d : Fin D), StoredReal .bf16 2 memory
        (pointer L 0 + 2 * ((first b + i) * arg64 L 64 + h * arg64 L 72 + d)) (input.o b i h d)) ∧
      (∀ (b : Fin B) (i : Fin (rows b)) (h : Fin H) (d : Fin D), StoredReal .bf16 2 memory
        (pointer L 8 + 2 * ((first b + i) * arg64 L 88 + h * arg64 L 96 + d)) (input.dout b i h d)) ∧
      (∀ b : Fin B, first (b + 1) - first b = rows b) ∧ input.Clear_dQaccum = true ∧
      batch = B ∧ heads = H ∧ channels = D ∧
      (∀ b : Fin B, 0 ≤ first b ∧ first b ≤ first (b + 1) ∧ first (b + 1) ≤ total ∧
        first (b + 1) - first b ≤ length) ∧
      width = (if channels ≤ 128 then (channels + 31).tdiv 32 * 32
        else (channels + 63).tdiv 64 * 64) ∧
      arg32 L 32 = (length + 127).tdiv 128 * 128 ∧
      (0 ≤ last ∧ loadInt memory last.toNat .w32 true ≤ total) ∧ last + 4 ≤ 2 ^ 64 ∧
      (16 ∣ pointer L 0 ∧ 16 ∣ pointer L 8 ∧ 16 ∣ pointer L 24) ∧
      pointer L 24 + 4 * ((total + 128 * batch) * heads * width) ≤ 2 ^ 64 ∧
      (∀ stride ∈ strides, 8 ∣ stride) ∧ (∀ stride ∈ strides, 0 ≤ stride) ∧
      (∃ q : ℚ, (q : ℝ) = 1 ∧ floatValue .fp32 (loadNat L.kernarg 104 4) = some (.ofReal q)) ∧
      ((L.groups.x : ℤ) = (length + 63).tdiv 64 ∧ (L.groups.y : ℤ) = batch ∧
        (L.groups.z : ℤ) = heads) ∧
      (channels ≤ 128 ∧ 8 ∣ channels ∧ 96 < channels) ∧
      (L.groupSize.x = 256 ∧ L.groupSize.y = 1 ∧ L.groupSize.z = 1) ∧
      ∀ (b : Fin B) (i : Fin (rows b)) (h : Fin H) (d : Fin D),
        StoredReal .fp32 4 memory (pointer L 24 +
          4 * ((first b + 128 * b + tileRow i d) * (heads * width) + h * width + tileColumn i d))
          (state b i h d))

end DotDoO
end AMDGPU.OfficialLayouts
