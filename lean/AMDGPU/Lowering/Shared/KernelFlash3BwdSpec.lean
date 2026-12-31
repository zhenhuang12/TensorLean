import AMDGPU.Lowering.Shared.KernelFlash3Spec
import AMDGPU.Lowering.Shared.KernelLayout
import CUDA.flash_attention_3.src.hopper.flash_bwd_preprocess_kernel
import CUDA.flash_attention_3.src.hopper.flash_bwd_kernel_sm90
import CUDA.flash_attention_3.src.hopper.flash_bwd_postprocess_kernel

/-!
Expected behaviour of the FlashAttention-3 backward pass: preprocess, gradients, postprocess. The
values are written from the PyTorch gradients, the state updates and layouts from the documented
behaviour of the kernels, without importing proofs.
-/

noncomputable section

namespace AMDGPU.Shared.Flash3

open Spec CUDA.flash_attention_3.src.hopper
open flash_bwd_preprocess_kernel flash_bwd_kernel_sm90 flash_bwd_postprocess_kernel

/-! ### Memory layout -/

/-- The offset of row `i` and head `h` of problem `b`, for a tensor with strides `stride` for rows,
heads and problems at dimensions 0, 2 and 3. Problems follow each other by `cu_seqlens` when given. -/
def denseOffset (env : SourceEnv) (stride cuSeqlens : String) (b i h : ℕ) : ℤ :=
  (if env.value cuSeqlens ≠ 0 then env.array cuSeqlens b * env.array stride 0
    else b * env.array stride 3) + i * env.array stride 0 + h * env.array stride 2

/-- The rows of problem `b`: its used length, else its length in `cu_seqlens`, else `length`. -/
def usedLength (env : SourceEnv) (seqused cuSeqlens : String) (length : ℤ) (b : ℕ) : ℤ :=
  if env.value seqused ≠ 0 then env.array seqused b
  else if env.value cuSeqlens ≠ 0 then env.array cuSeqlens (b + 1) - env.array cuSeqlens b
  else length

/-- The first row of problem `b` when each problem starts at a whole block of rows. -/
def blockStart (env : SourceEnv) (cuSeqlens : String) (b : ℕ) : ℤ :=
  (env.array cuSeqlens b + b * env.value "kBlockM").tdiv (env.value "kBlockM") * env.value "kBlockM"

/-- The place of element `(m, n)` among the accumulators of one warpgroup, 64 rows of `m`. Thread
`32 * warp + lane` holds it in one of its registers, and the threads store four registers at a
time. -/
def warpgroupPlace (m n : ℕ) : ℕ :=
  let lane := 4 * (m % 8) + n / 2 % 4
  let warp := m / 16 % 4
  let register := n % 2 + 2 * (m / 8 % 2) + 4 * (n / 8)
  register % 4 + 4 * (32 * warp + lane) + 512 * (register / 4)

/-- How a tile of an accumulator is split over the warpgroups that write it. -/
structure AccumTile where
  /-- rows of a tile -/
  rows : ℕ
  /-- columns of a tile -/
  columns : ℕ
  /-- the gradient is computed transposed -/
  transposed : Bool
  /-- columns of one warpgroup's product -/
  width : ℕ
  warpgroups : ℕ

/-- The offset of row `i`, column `d` in one head's accumulator: tile after tile, in a tile warpgroup
after warpgroup, 64 rows of the product each and then the next `width` columns. -/
def AccumTile.offset (tile : AccumTile) (i d : ℕ) : ℕ :=
  let m := if tile.transposed then d else i % tile.rows
  let n := if tile.transposed then i % tile.rows else d
  let depth := if tile.transposed then tile.columns else tile.rows
  let warpgroup := m / 64 + depth / 64 * (n / tile.width)
  i / tile.rows * (tile.rows * tile.columns) + warpgroupPlace m (n % tile.width) +
    warpgroup * (tile.rows * tile.columns / tile.warpgroups)

/-- Within a warpgroup, different elements have different places. -/
def WarpgroupPlaceExpected : Prop :=
  ∀ m n m' n' : ℕ, warpgroupPlace m n = warpgroupPlace m' n' ↔ m % 64 = m' % 64 ∧ n = n'

/-! ### `FlashAttnBwdPreprocess` -/

/-- Rows of a problem get `sum(dO * O)` and the log-sum-exp in base 2, `0` for `-∞`. -/
def PreprocessRowsExpected : Prop :=
  ∀ (B H D Dv Lq R NM : ℕ) (state) (input) (b : Fin B) (h : Fin H) (i : Fin R) (row : Fin Lq),
    let after := (FlashAttnBwdPreprocess_spec (𝕜 := ℝ) B H D Dv Lq R NM).f_machine state input
    (i : ℕ) = row → (i : ℕ) < input.seqlen_q b →
    after.dsoftmax_sum b h i = ∑ e, input.dout b row h e * input.o b row h e ∧
    (input.softmax_lse b h row = ⊥ → after.softmax_lse_log2 b h i = ((0 : ℝ) : WithTop ℝ)) ∧
    ∀ lse : ℝ, input.softmax_lse b h row = lse →
      after.softmax_lse_log2 b h i = ((lse / Real.log 2 : ℝ) : WithTop ℝ)

/-- Rows past the problem get `0` and `+∞`, which give them no attention in the backward. -/
def PreprocessPaddingExpected : Prop :=
  ∀ (B H D Dv Lq R NM : ℕ) (state) (input) (b : Fin B) (h : Fin H) (i : Fin R),
    let after := (FlashAttnBwdPreprocess_spec (𝕜 := ℝ) B H D Dv Lq R NM).f_machine state input
    input.seqlen_q b ≤ i ∨ Lq ≤ i → after.dsoftmax_sum b h i = 0 ∧ after.softmax_lse_log2 b h i = ⊤

/-- `dq_accum` is cleared with `Clear_dQaccum` and kept without. Semaphores become `0` where given. -/
def PreprocessStateExpected : Prop :=
  ∀ (B H D Dv Lq R NM : ℕ) (state) (input),
    let after := (FlashAttnBwdPreprocess_spec (𝕜 := ℝ) B H D Dv Lq R NM).f_machine state input
    (∀ b h i d, (input.Clear_dQaccum = true → after.dq_accum b h i d = 0) ∧
      (input.Clear_dQaccum = false → after.dq_accum b h i d = state.dq_accum b h i d)) ∧
    (state.dq_semaphore = none → after.dq_semaphore = none) ∧
    ∀ old, state.dq_semaphore = some old → ∃ new, after.dq_semaphore = some new ∧
      ∀ m b h, new m b h = 0

/-- Where preprocess reads and writes. -/
def PreprocessLayoutExpected : Prop :=
  ∀ (B H D Dv Lq R NM : ℕ),
    let spec := FlashAttnBwdPreprocess_spec (𝕜 := ℝ) B H D Dv Lq R NM
    ∃ layout, spec.Layout = some layout ∧ layout.outputs.length = 4 ∧
      ∀ (env : SourceEnv) (state) (input) (b : Fin B) (h : Fin H) (i : Fin Lq) (row : Fin R)
        (e : Fin Dv) (d : Fin D) (m : Fin NM),
        let outcome : Outcome _ _ _ := ⟨state, input, spec.f_machine state input, ()⟩
        let cu := "cu_seqlens"
        let padded := if env.value cu ≠ 0 then blockStart env cu b + row else (row : ℤ)
        let sumOffset := padded + h * env.array "stride_dPsum" 1 + b * env.array "stride_dPsum" 2
        let lseOffset := padded + h * env.array "stride_LSE_log2" 1 + b * env.array "stride_LSE_log2" 2
        let accumOffset := h * env.array "stride_dQaccum" 1 + b * env.array "stride_dQaccum" 2 +
          row * env.value "kHeadDim" + d
        let semaphoreOffset : ℤ :=
          h + b * env.array "shape_O" 2 + m * env.array "shape_O" 2 * env.value "num_batch"
        Passes layout state input "Clear_dQaccum" input.Clear_dQaccum ∧
        Derives layout env state input [b] (input.seqlen_q b)
          (usedLength env "seqused" cu (env.array "shape_O" 0) b) ∧
        Derives layout env state input [] state.dq_semaphore.isSome
          (if env.value "dq_semaphore" ≠ 0 then 1 else 0) ∧
        Reads layout env state input [b, i, h, e] (input.o b i h e) (env.value "ptr_O")
          (denseOffset env "stride_O" cu b i h + e) ∧
        Reads layout env state input [b, i, h, e] (input.dout b i h e) (env.value "ptr_dO")
          (denseOffset env "stride_dO" cu b i h + e) ∧
        Reads layout env state input [b, h, i] (input.softmax_lse b h i) (env.value "ptr_LSE")
          ((if env.value cu ≠ 0 then env.array cu b + i else (i : ℤ)) +
            h * env.array "stride_LSE" 1 + b * env.array "stride_LSE" 2) ∧
        Writes layout env outcome [b, h, row] (outcome.state.dsoftmax_sum b h row)
          (env.value "ptr_dPsum") sumOffset ∧
        Writes layout env outcome [b, h, row] (outcome.state.softmax_lse_log2 b h row)
          (env.value "ptr_LSE_log2") lseOffset ∧
        Reads layout env state input [b, h, row, d] (state.dq_accum b h row d)
          (env.value "ptr_dQaccum") accumOffset ∧
        Writes layout env outcome [b, h, row, d] (outcome.state.dq_accum b h row d)
          (env.value "ptr_dQaccum") accumOffset ∧
        Writes layout env outcome [m, b, h] (outcome.state.dq_semaphore.map fun held => held m b h)
          (env.value "dq_semaphore") semaphoreOffset

/-! ### `FlashAttnBwdSm90` -/

/-- The sm90 kernel updates its state as the shared backward does. -/
def GradientsStateExpected : Prop :=
  ∀ (B Hk G D Dv NM NN : ℕ) (seqlen_q seqlen_k : Fin B → ℕ) (state) (input),
    (FlashAttnBwdSm90_spec (𝕜 := ℝ) B Hk G D Dv NM NN seqlen_q seqlen_k).f_machine state input =
      (flash.backward B Hk G D Dv seqlen_q seqlen_k).f_machine state input

/-- The tile of `dq_accum` for the products of `NumMmaWarpGroups` warpgroups, `atomsM` along the
rows. -/
def dqTile (rows columns warpgroups atomsM : ℕ) (transposed : Bool) : AccumTile :=
  ⟨rows, columns, transposed, if transposed then rows / atomsM else columns / (warpgroups / atomsM),
    warpgroups⟩

/-- The tile of `dk_accum` and `dv_accum`, `atomsN` warpgroups along the rows. -/
def dkvTile (rows columns warpgroups atomsN : ℕ) : AccumTile :=
  ⟨rows, columns, false, columns / (warpgroups / atomsN), warpgroups⟩

/-- Where the gradient kernel reads its tensors and leaves the accumulators, `dk` and `dv`. -/
def GradientsLayoutExpected : Prop :=
  ∀ (B Hk G D Dv NM NN : ℕ) (seqlen_q seqlen_k : Fin B → ℕ),
    let spec := FlashAttnBwdSm90_spec (𝕜 := ℝ) B Hk G D Dv NM NN seqlen_q seqlen_k
    ∃ layout, spec.Layout = some layout ∧ layout.outputs.length = 8 ∧
      ∀ (env : SourceEnv) (blockM blockN headDim warpgroups atomsM atomsN : ℕ),
      env.value "kBlockM" = blockM → env.value "kBlockN" = blockN →
      env.array "CollectiveMainloop.TileShape_MNK" 2 = headDim →
      env.value "CollectiveMainloop.NumMmaWarpGroups" = warpgroups →
      env.value "CollectiveMainloop.AtomLayoutMdQ" = atomsM →
      env.value "CollectiveMainloop.AtomLayoutNdKV" = atomsN →
      ∀ (state) (input) (b : Fin B) (h : Fin (Hk * G)) (g : Fin Hk) (i : Fin (seqlen_q b))
        (j : Fin (seqlen_k b)) (d : Fin D) (e : Fin Dv),
        let outcome : Outcome _ _ _ := ⟨state, input, spec.f_machine state input, ()⟩
        let tensorMap (map : String) (row head column : ℕ) : ℤ :=
          b * env.array (map ++ ".stride") 3 + row * env.array (map ++ ".stride") 1 +
            head * env.array (map ++ ".stride") 2 + column
        let rowSum (stride : String) : ℤ := i + h * env.array stride 1 + b * env.array stride 2
        let dq := h * env.array "mainloop.stride_dQaccum" 1 + b * env.array "mainloop.stride_dQaccum" 2 +
          (dqTile blockM headDim warpgroups atomsM
            (env.value "CollectiveMainloop.dQ_swapAB" ≠ 0)).offset i d
        let dkv (stride : String) (column : ℕ) : ℤ := g * env.array stride 1 + b * env.array stride 2 +
          (dkvTile blockN headDim warpgroups atomsN).offset j column
        Derives layout env state input [b] (seqlen_q b) (env.array "mainloop.shape_Q" 0) ∧
        Derives layout env state input [b] (seqlen_k b) (env.array "mainloop.shape_K" 0) ∧
        Passes layout state input "mainloop.softmax_scale" input.softmax_scale ∧
        Passes layout state input "mainloop.softmax_scale_log2" input.softmax_scale_log2 ∧
        Passes layout state input "mainloop.softcap_val" input.softcap_val ∧
        Passes layout state input "mainloop.window_size_left" input.window_size_left ∧
        Passes layout state input "mainloop.window_size_right" input.window_size_right ∧
        Reads layout env state input [b, i, h, d] (input.q b i h d) (env.value "mainloop.tma_load_Q")
          (tensorMap "mainloop.tma_load_Q" i h d) ∧
        Reads layout env state input [b, j, g, d] (input.k b j g d) (env.value "mainloop.tma_load_K")
          (tensorMap "mainloop.tma_load_K" j g d) ∧
        Reads layout env state input [b, j, g, e] (input.v b j g e) (env.value "mainloop.tma_load_V")
          (tensorMap "mainloop.tma_load_V" j g e) ∧
        Reads layout env state input [b, i, h, e] (input.dout b i h e) (env.value "mainloop.tma_load_dO")
          (tensorMap "mainloop.tma_load_dO" i h e) ∧
        Reads layout env state input [b, h, i] (input.softmax_lse_log2 b h i) (env.value "mainloop.mLSE")
          (rowSum "mainloop.stride_LSE_log2") ∧
        Reads layout env state input [b, h, i] (input.dsoftmax_sum b h i) (env.value "mainloop.mdPsum")
          (rowSum "mainloop.stride_dPsum") ∧
        Reads layout env state input [b, h, i, d] (state.dq_accum b h i d)
          (env.value "mainloop.mdQaccum") dq ∧
        Writes layout env outcome [b, h, i, d] (outcome.state.dq_accum b h i d)
          (env.value "mainloop.mdQaccum") dq ∧
        Reads layout env state input [b, g, j, d] (state.dk_accum.map fun held => held b g j d)
          (env.value "epilogue.mdKaccum") (dkv "epilogue.stride_dKaccum" d) ∧
        Writes layout env outcome [b, g, j, d] (outcome.state.dk_accum.map fun held => held b g j d)
          (env.value "epilogue.mdKaccum") (dkv "epilogue.stride_dKaccum" d) ∧
        Reads layout env state input [b, g, j, e] (state.dv_accum.map fun held => held b g j e)
          (env.value "epilogue.mdVaccum") (dkv "epilogue.stride_dVaccum" e) ∧
        Writes layout env outcome [b, g, j, e] (outcome.state.dv_accum.map fun held => held b g j e)
          (env.value "epilogue.mdVaccum") (dkv "epilogue.stride_dVaccum" e) ∧
        Writes layout env outcome [b, j, g, d] (outcome.state.dk.map fun held => held b j g d)
          (env.value "epilogue.tma_store_dK") (tensorMap "epilogue.tma_store_dK" j g d) ∧
        Writes layout env outcome [b, j, g, e] (outcome.state.dv.map fun held => held b j g e)
          (env.value "epilogue.tma_store_dV") (tensorMap "epilogue.tma_store_dV" j g e)

/-! ### `FlashAttnBwdPostprocessConvertdQ` -/

/-- `dq` is the scale times the accumulator, whatever `dq` held. -/
def PostprocessExpected : Prop :=
  ∀ (B H L D : ℕ) (seqlen_q : Fin B → ℕ) (state) (input) (b : Fin B) (i : Fin (seqlen_q b))
    (h : Fin H) (d : Fin D),
    ((FlashAttnBwdPostprocessConvertdQ_spec (𝕜 := ℝ) B H L D seqlen_q).f_machine state input).dq
      b i h d = input.softmax_scale * input.dQaccum b h i d

/-- Where postprocess reads the accumulator and writes `dq`. -/
def PostprocessLayoutExpected : Prop :=
  ∀ (B H L D : ℕ) (seqlen_q : Fin B → ℕ),
    let spec := FlashAttnBwdPostprocessConvertdQ_spec (𝕜 := ℝ) B H L D seqlen_q
    ∃ layout, spec.Layout = some layout ∧ layout.outputs.length = 1 ∧
      ∀ (env : SourceEnv) (tile : AccumTile), env.value "kBlockM" = tile.rows →
      env.value "kHeadDim" = tile.columns → env.value "MmaShapeN" = tile.width →
      env.value "NumdQWarpGgroups" = tile.warpgroups →
      (env.value "dQ_swapAB" ≠ 0 ↔ tile.transposed = true) →
      ∀ (state) (input) (b : Fin B) (h : Fin H) (i : Fin (seqlen_q b)) (d : Fin D),
        let outcome : Outcome _ _ _ := ⟨state, input, spec.f_machine state input, ()⟩
        Passes layout state input "softmax_scale" input.softmax_scale ∧
        Derives layout env state input [b] (seqlen_q b)
          (usedLength env "seqused" "cu_seqlens" (env.array "shape_dQ" 0) b) ∧
        Reads layout env state input [b, h, i, d] (input.dQaccum b h i d) (env.value "mdQaccum")
          (h * env.array "stride_dQaccum" 1 +
            (if env.value "cu_seqlens" ≠ 0 then blockStart env "cu_seqlens" b * tile.columns
              else b * env.array "stride_dQaccum" 2) + tile.offset i d) ∧
        Writes layout env outcome [b, i, h, d] (outcome.state.dq b i h d) (env.value "ptr_dQ")
          (denseOffset env "stride_dQ" "cu_seqlens" b i h + d)

end AMDGPU.Shared.Flash3
