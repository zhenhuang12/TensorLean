import AMDGPU.Shared.KernelFlash3Spec
import AMDGPU.Shared.KernelLayout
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
  ∀ {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [Transcendental 𝕜]
    (B H D Dv Lq R NM : ℕ) (state) (input) (b : Fin B) (h : Fin H) (i : Fin R) (row : Fin Lq),
    let after := (FlashAttnBwdPreprocess_spec (𝕜 := 𝕜) B H D Dv Lq R NM).f_machine state input
    (i : ℕ) = row → (i : ℕ) < input.seqlen_q b →
    after.dsoftmax_sum b h i = ∑ e, input.dout b row h e * input.o b row h e ∧
    (input.softmax_lse b h row = ⊥ → after.softmax_lse_log2 b h i = ((0 : 𝕜) : WithTop 𝕜)) ∧
    ∀ lse : 𝕜, input.softmax_lse b h row = lse →
      after.softmax_lse_log2 b h i = ((lse / log 2 : 𝕜) : WithTop 𝕜)

/-- Rows past the problem get `0` and `+∞`, which give them no attention in the backward. -/
def PreprocessPaddingExpected : Prop :=
  ∀ {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [Transcendental 𝕜]
    (B H D Dv Lq R NM : ℕ) (state) (input) (b : Fin B) (h : Fin H) (i : Fin R),
    let after := (FlashAttnBwdPreprocess_spec (𝕜 := 𝕜) B H D Dv Lq R NM).f_machine state input
    input.seqlen_q b ≤ i ∨ Lq ≤ i → after.dsoftmax_sum b h i = 0 ∧ after.softmax_lse_log2 b h i = ⊤

/-- `dq_accum` is cleared with `Clear_dQaccum` and kept without. Semaphores become `0` where given. -/
def PreprocessStateExpected : Prop :=
  ∀ {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [Transcendental 𝕜]
    (B H D Dv Lq R NM : ℕ) (state) (input),
    let after := (FlashAttnBwdPreprocess_spec (𝕜 := 𝕜) B H D Dv Lq R NM).f_machine state input
    (∀ b h i d, (input.Clear_dQaccum = true → after.dq_accum b h i d = 0) ∧
      (input.Clear_dQaccum = false → after.dq_accum b h i d = state.dq_accum b h i d)) ∧
    (state.dq_semaphore = none → after.dq_semaphore = none) ∧
    ∀ old, state.dq_semaphore = some old → ∃ new, after.dq_semaphore = some new ∧
      ∀ m b h, new m b h = 0

/-- Outputs and their gradients are within six standard deviations, and a finite log-sum-exp within
what such queries and keys give for a head of 256. -/
def PreprocessPreExpected : Prop :=
  ∀ {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [Transcendental 𝕜]
    (B H D Dv Lq R NM : ℕ) (state) (input),
    (FlashAttnBwdPreprocess_spec (𝕜 := 𝕜) B H D Dv Lq R NM).Pre state input ↔
      (∀ b i h e, |input.o b i h e| ≤ 6) ∧ (∀ b i h e, |input.dout b i h e| ≤ 6) ∧
      ∀ b h i (x : 𝕜), input.softmax_lse b h i = x → -576 ≤ x ∧ x ≤ 585

/-- Strides of whole copies of 8 elements, for rows, heads and problems. -/
def StridesOfCopies (env : SourceEnv) (strides : List String) : Prop :=
  ∀ stride ∈ strides, (env.array stride 0).tmod 8 = 0 ∧ (env.array stride 2).tmod 8 = 0 ∧
    (env.array stride 3).tmod 8 = 0

/-- Preprocess runs one block for each tile of rows, head and problem, without sequence lengths. Its
arrays are aligned for copies of 16 bytes, and `dq_accum` holds whole tiles of `kHeadDim` columns. -/
def PreprocessLaunchExpected : Prop :=
  ∀ {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [Transcendental 𝕜]
    (B H D Dv Lq R NM : ℕ),
    ∃ layout, (FlashAttnBwdPreprocess_spec (𝕜 := 𝕜) B H D Dv Lq R NM).Layout = some layout ∧
      layout.inputs.length = 27 ∧
      ∀ (env : SourceEnv) (state) (input),
        let rows := env.array "shape_O" 0
        let tiles := tileCount rows (env.value "kBlockM")
        Launches layout env state input ↔
          (∀ b : Fin B, usedLength env "seqused" "cu_seqlens" rows b = input.seqlen_q b) ∧
          (env.value "dq_semaphore" ≠ 0 → ((NM * B * H : ℕ) : ℤ) < 2 ^ 31) ∧
          Flag (if env.value "dq_semaphore" ≠ 0 then 1 else 0) state.dq_semaphore.isSome ∧
          Flag (env.value "Clear_dQaccum") input.Clear_dQaccum ∧
          Unused env ["Varlen", "cu_seqlens", "seqused"] ∧
          PointersAligned env ["ptr_O", "ptr_dO"] ∧ (env.array "shape_O" 1).tmod 8 = 0 ∧
          0 < env.array "shape_O" 1 ∧ env.array "shape_O" 1 ≤ env.value "kHeadDim" ∧
          StridesOfCopies env ["stride_O", "stride_dO"] ∧
          PointersAligned env ["ptr_dQaccum"] ∧
          env.array "stride_dQaccum" 1 = env.array "shape_dQaccum" 0 ∧
          env.array "stride_dQaccum" 2 = env.array "shape_dQaccum" 0 * env.array "shape_dQaccum" 1 ∧
          env.value "num_batch" = B ∧ env.array "shape_O" 2 = H ∧ env.array "shape_O" 1 = Dv ∧
          env.value "kHeadDim" = D ∧ rows = Lq ∧
          (env.array "shape_dQaccum" 0).tdiv (env.value "kHeadDim") = R ∧ tiles = NM ∧
          ShapeIs env "shape_dQaccum" [roundUp rows (env.value "kBlockM") * env.value "kHeadDim",
            env.array "shape_O" 2, env.value "num_batch"] ∧
          env.array "shape_O" 3 = env.value "num_batch" ∧
          GridIs env tiles (env.array "shape_O" 2) (env.value "num_batch") ∧
          BlockIs env (env.value "MaxThreadsPerBlock")

/-- The shapes of the inputs of the layout in order, its scalars, its conditions and the grid and block
sizes included. -/
def preprocessInputs (B H D Dv Lq R NM : ℕ) : List Spec.Shape :=
  [dims [B, Lq, H, Dv], dims [B, Lq, H, Dv], dims [B, H, Lq], dims [B], dims [B, H, R],
   dims [B, H, R], dims [B, H, R, D], dims [NM, B, H]] ++ scalars 17 ++ [dims [3], dims [3]]

/-- The shapes of its outputs. -/
def preprocessOutputs (B H D R NM : ℕ) : List Spec.Shape :=
  [dims [B, H, R], dims [B, H, R], dims [B, H, R, D], dims [NM, B, H]]

/-- Where preprocess reads and writes. -/
abbrev PreprocessLayout {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [Transcendental 𝕜]
    (B H D Dv Lq R NM : ℕ)
    (layout : Shared.LayoutOf (FlashAttnBwdPreprocess_spec (𝕜 := 𝕜) B H D Dv Lq R NM)) : Prop :=
  let spec := FlashAttnBwdPreprocess_spec (𝕜 := 𝕜) B H D Dv Lq R NM
  Shaped layout (preprocessInputs B H D Dv Lq R NM) (preprocessOutputs B H D R NM) ∧
    ∀ (env : SourceEnv) (state) (input),
      let outcome : Outcome _ _ _ := ⟨state, input, spec.f_machine state input, ()⟩
      let cu := "cu_seqlens"
      let padded (b : Fin B) (row : Fin R) :=
        if env.value cu ≠ 0 then blockStart env cu b + row else (row : ℤ)
      let sumOffset (b : Fin B) (h : Fin H) (row : Fin R) :=
        padded b row + h * env.array "stride_dPsum" 1 + b * env.array "stride_dPsum" 2
      let lseOffset (b : Fin B) (h : Fin H) (row : Fin R) :=
        padded b row + h * env.array "stride_LSE_log2" 1 + b * env.array "stride_LSE_log2" 2
      let accumOffset (b : Fin B) (h : Fin H) (row : Fin R) (d : Fin D) :=
        h * env.array "stride_dQaccum" 1 + b * env.array "stride_dQaccum" 2 +
        row * env.value "kHeadDim" + d
      let semaphoreOffset (b : Fin B) (h : Fin H) (m : Fin NM) : ℤ :=
        h + b * env.array "shape_O" 2 + m * env.array "shape_O" 2 * env.value "num_batch"
      Passes layout state input "Clear_dQaccum" input.Clear_dQaccum ∧
      (∀ b : Fin B,
        Derives layout env state input [b] (input.seqlen_q b)
          (usedLength env "seqused" cu (env.array "shape_O" 0) b)) ∧
      Derives layout env state input [] state.dq_semaphore.isSome
        (if env.value "dq_semaphore" ≠ 0 then 1 else 0) ∧
      (∀ (b : Fin B) (h : Fin H) (i : Fin Lq) (e : Fin Dv),
        Reads layout env state input [b, i, h, e] (input.o b i h e) (env.value "ptr_O")
          (denseOffset env "stride_O" cu b i h + e)) ∧
      (∀ (b : Fin B) (h : Fin H) (i : Fin Lq) (e : Fin Dv),
        Reads layout env state input [b, i, h, e] (input.dout b i h e) (env.value "ptr_dO")
          (denseOffset env "stride_dO" cu b i h + e)) ∧
      (∀ (b : Fin B) (h : Fin H) (i : Fin Lq),
        Reads layout env state input [b, h, i] (input.softmax_lse b h i) (env.value "ptr_LSE")
          ((if env.value cu ≠ 0 then env.array cu b + i else (i : ℤ)) +
            h * env.array "stride_LSE" 1 + b * env.array "stride_LSE" 2)) ∧
      (∀ (b : Fin B) (h : Fin H) (row : Fin R),
        Reads layout env state input [b, h, row] (state.dsoftmax_sum b h row)
          (env.value "ptr_dPsum") (sumOffset b h row)) ∧
      (∀ (b : Fin B) (h : Fin H) (row : Fin R),
        Reads layout env state input [b, h, row] (state.softmax_lse_log2 b h row)
          (env.value "ptr_LSE_log2") (lseOffset b h row)) ∧
      (∀ (b : Fin B) (h : Fin H) (m : Fin NM),
        Reads layout env state input [m, b, h] (state.dq_semaphore.map fun held => held m b h)
          (env.value "dq_semaphore") (semaphoreOffset b h m)) ∧
      (∀ (b : Fin B) (h : Fin H) (row : Fin R),
        Writes layout env outcome [b, h, row] (outcome.state.dsoftmax_sum b h row)
          (env.value "ptr_dPsum") (sumOffset b h row) { tolerance := some .intermediate }) ∧
      (∀ (b : Fin B) (h : Fin H) (row : Fin R),
        Writes layout env outcome [b, h, row] (outcome.state.softmax_lse_log2 b h row)
          (env.value "ptr_LSE_log2") (lseOffset b h row) { tolerance := some .intermediate }) ∧
      (∀ (b : Fin B) (h : Fin H) (row : Fin R) (d : Fin D),
        Reads layout env state input [b, h, row, d] (state.dq_accum b h row d)
          (env.value "ptr_dQaccum") (accumOffset b h row d)) ∧
      (∀ (b : Fin B) (h : Fin H) (row : Fin R) (d : Fin D),
        Writes layout env outcome [b, h, row, d] (outcome.state.dq_accum b h row d)
          (env.value "ptr_dQaccum") (accumOffset b h row d)) ∧
      (∀ (b : Fin B) (h : Fin H) (m : Fin NM),
        Writes layout env outcome [m, b, h] (outcome.state.dq_semaphore.map fun held => held m b h)
          (env.value "dq_semaphore") (semaphoreOffset b h m))

def PreprocessLayoutExpected : Prop :=
  ∀ {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [Transcendental 𝕜]
    (B H D Dv Lq R NM : ℕ),
    let spec := FlashAttnBwdPreprocess_spec (𝕜 := 𝕜) B H D Dv Lq R NM
    ∃ layout, spec.Layout = some layout ∧ PreprocessLayout B H D Dv Lq R NM layout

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

/-- Inputs within six standard deviations, queries times a softcap of up to 15 over 4, the forward's
results within what such inputs give, cleared accumulators, and at most `2 ^ 20` queries and keys.
Head sizes are whole copies of 8 elements, and the semaphores have `int` indices. -/
def GradientsPreExpected : Prop :=
  ∀ (B Hk G D Dv NM NN : ℕ) (seqlen_q seqlen_k : Fin B → ℕ) (state) (input),
    (FlashAttnBwdSm90_spec (𝕜 := ℝ) B Hk G D Dv NM NN seqlen_q seqlen_k).Pre state input ↔
      (flash.backward B Hk G D Dv seqlen_q seqlen_k).Pre state input ∧
      D % 8 = 0 ∧ Dv % 8 = 0 ∧ NM * B * (Hk * G) ≤ 2 ^ 31 ∧ NN * B * Hk ≤ 2 ^ 31 ∧
      (∀ b i h d, |input.q b i h d| ≤ 45 / 2) ∧ (∀ b j g d, |input.k b j g d| ≤ 6) ∧
      (∀ b j g e, |input.v b j g e| ≤ 6) ∧
      (1 / 16 ≤ input.softmax_scale ∧ input.softmax_scale ≤ 1) ∧
      (1 / 12 ≤ input.softmax_scale_log2 ∧ input.softmax_scale_log2 ≤ 22) ∧
      (input.softcap_val = 0 → 1 / 12 ≤ input.softmax_scale_log2 ∧ input.softmax_scale_log2 ≤ 1 / 5) ∧
      (0 ≤ input.softcap_val ∧ input.softcap_val ≤ 1 / 15) ∧
      (∀ b i h e, |input.dout b i h e| ≤ 6) ∧
      (∀ b h i, -864 ≤ input.softmax_lse_log2 b h i ∧ input.softmax_lse_log2 b h i ≤ 1755 / 2) ∧
      (∀ b h i, |input.dsoftmax_sum b h i| ≤ 9216) ∧
      (∀ b h i d, state.dq_accum b h i d = 0) ∧
      (∀ held ∈ state.dk_accum, ∀ b g j d, held b g j d = 0) ∧
      (∀ held ∈ state.dv_accum, ∀ b g j e, held b g j e = 0) ∧
      (∀ b, seqlen_q b ≤ 2 ^ 20) ∧ ∀ b, seqlen_k b ≤ 2 ^ 20

section GradientsLaunch

variable (env : SourceEnv)

/-- The head dimension of the kernel's tiles. -/
def headTile : ℤ := env.array "CollectiveMainloop.TileShape_MNK" 2

/-- The columns of one warpgroup's product when `atoms` warpgroups share the rows. -/
def productColumns (atoms : String) : ℤ :=
  (headTile env).tdiv ((env.value "CollectiveMainloop.NumMmaWarpGroups").tdiv
    (env.value ("CollectiveMainloop." ++ atoms)))

/-- The tiles of keys. -/
def keyTiles : ℤ := tileCount (env.array "mainloop.shape_K" 0) (env.value "kBlockN")

/-- The shapes of the queries' and the keys' tensors: `shape_Q` as `(rows, head dimension, heads,
problems)`, those of `k`, `v` and `dO` with the same rows, heads and problems. -/
def GradientShapes : Prop :=
  let q := env.array "mainloop.shape_Q"
  let k := env.array "mainloop.shape_K"
  let batch := env.value "mainloop.num_batch"
  let ratio := env.value "mainloop.qhead_per_khead_divmod.divisor"
  q 2 = k 2 * ratio ∧ q 3 = batch ∧ k 1 = q 1 ∧ k 3 = batch ∧
    env.array "mainloop.shape_V" 0 = k 0 ∧ env.array "mainloop.shape_V" 2 = k 2 ∧
    env.array "mainloop.shape_V" 3 = batch ∧
    ShapeIs env "mainloop.shape_dO" [q 0, env.array "mainloop.shape_V" 1, q 2, batch] ∧
    ShapeIs env "mainloop.shape_LSE" [roundUp (q 0) (env.value "kBlockM"), q 2, batch] ∧
    ShapeIs env "mainloop.shape_dQaccum" [env.array "mainloop.shape_LSE" 0 * headTile env, q 2, batch] ∧
    ratio = tileCount (q 2) (k 2) ∧ env.value "mainloop.attention_chunk_divmod.divisor" = 0

/-- With grouped heads, `dk_accum` and `dv_accum` hold whole tiles of keys. -/
def GroupedShapes : Prop :=
  let heads := env.array "mainloop.shape_K" 2
  let batch := env.value "mainloop.num_batch"
  env.value "epilogue.ptr_dKaccum" ≠ 0 →
    ShapeIs env "epilogue.shape_dKaccum"
      [roundUp (env.array "mainloop.shape_K" 0) (env.value "kBlockN") * headTile env, heads, batch] ∧
    ShapeIs env "epilogue.shape_dVaccum" [env.array "epilogue.shape_dKaccum" 0, heads, batch] ∧
    env.value "epilogue.qhead_per_khead_divmod.divisor" =
      env.value "mainloop.qhead_per_khead_divmod.divisor" ∧
    env.value "epilogue.num_batch" = batch

/-- Without grouped heads, `dk` and `dv` have the shapes of `k` and `v`. -/
def UngroupedShapes : Prop :=
  let q := env.array "mainloop.shape_Q"
  let batch := env.value "mainloop.num_batch"
  env.value "epilogue.ptr_dK" ≠ 0 →
    q 2 = env.array "mainloop.shape_K" 2 ∧
    ShapeIs env "epilogue.shape_dK" [env.array "mainloop.shape_K" 0, q 1, q 2, batch] ∧
    ShapeIs env "epilogue.shape_dV"
      [env.array "mainloop.shape_K" 0, env.array "mainloop.shape_V" 1, q 2, batch]

/-- `dk` and `dv` are aligned for stores of 16 bytes. -/
def GradientsAligned : Prop :=
  env.value "epilogue.ptr_dK" ≠ 0 →
    PointersAligned env ["epilogue.ptr_dK"] ∧ StridesOfCopies env ["epilogue.stride_dK"] ∧
    PointersAligned env ["epilogue.ptr_dV"] ∧ StridesOfCopies env ["epilogue.stride_dV"]

/-- The map of a tensor that is stored as `(rows, head dimension, heads, problems)`. -/
def MapPlace (map tensor : String) : Prop :=
  let stride := env.array ("epilogue.stride_" ++ tensor)
  env.value map = env.value ("epilogue.ptr_" ++ tensor) ∧ MapStrides env map [stride 0, stride 2, stride 3]

def MapShape (map shape : String) : Prop :=
  MapSizes env map [env.array shape 1, env.array shape 0, env.array shape 2, env.array shape 3]

/-- The scheduler's order of the key tiles: for a causal mask the longest first, the heads and problems
in sections that fit the L2 cache, else each key tile, head and problem as a block. -/
def GradientSchedule : Prop :=
  let heads := env.array "mainloop.shape_Q" 2
  let batch := env.value "mainloop.num_batch"
  let section_ := env.value "scheduler.l2_minor_divmod.divisor"
  env.value "scheduler.seqlen" = env.array "mainloop.shape_K" 0 ∧
    if env.value "Is_causal" ≠ 0 then
      env.value "scheduler.total_blocks" = keyTiles env * heads * batch ∧
      env.value "scheduler.block_divmod.divisor" = keyTiles env ∧
      env.value "scheduler.head_divmod.divisor" = heads ∧ 1 ≤ section_ ∧
      env.value "scheduler.l2_major_divmod.divisor" =
        section_ * env.value "scheduler.block_divmod.divisor" ∧
      env.value "scheduler.num_hb_quotient" = (heads * batch).tdiv section_ ∧
      env.value "scheduler.l2_minor_residual_divmod.divisor" =
        if (heads * batch).tmod section_ = 0 then 1 else (heads * batch).tmod section_
    else
      env.value "scheduler.num_blocks" = keyTiles env ∧ env.value "scheduler.num_head" = heads ∧
      env.value "scheduler.num_batch" = batch ∧ env.value "scheduler.num_splits" = 1 ∧
      env.value "scheduler.qhead_per_khead" = env.value "mainloop.qhead_per_khead_divmod.divisor" ∧
      env.value "scheduler.nsplits_divmod.divisor" = 1 ∧
      env.value "scheduler.num_splits_dynamic_ptr" = 0

end GradientsLaunch

/-- The gradient kernel runs one block for each tile of keys, head and problem, in one dimension when
causal. Its semaphores start at `0`, and there is some row, key, head and problem. -/
def GradientsLaunchExpected : Prop :=
  ∀ (B Hk G D Dv NM NN : ℕ) (seqlen_q seqlen_k : Fin B → ℕ),
    ∃ layout, (FlashAttnBwdSm90_spec (𝕜 := ℝ) B Hk G D Dv NM NN seqlen_q seqlen_k).Layout =
        some layout ∧ layout.inputs.length = 48 ∧
      ∀ (env : SourceEnv) (state) (input),
        let q := env.array "mainloop.shape_Q"
        let k := env.array "mainloop.shape_K"
        let batch := env.value "mainloop.num_batch"
        let causal := env.value "Is_causal" ≠ 0
        Launches layout env state input ↔
          (∀ b : Fin B, q 0 = seqlen_q b) ∧ (∀ b : Fin B, k 0 = seqlen_k b) ∧
          env.value "mainloop.window_size_left" = input.window_size_left ∧
          env.value "mainloop.window_size_right" = input.window_size_right ∧
          (∀ cell : Fin (NM * B * (Hk * G)), env.value "CollectiveMainloop.Deterministic" ≠ 0 →
            env.array "mainloop.dq_semaphore" cell = 0) ∧
          (∀ cell : Fin (NN * B * Hk), env.value "epilogue.dk_semaphore" ≠ 0 →
            env.array "epilogue.dk_semaphore" cell = 0 ∧ env.array "epilogue.dv_semaphore" cell = 0) ∧
          (0 < q 0 ∧ 0 < q 3 ∧ 0 < k 0 ∧ 0 < k 2) ∧
          headTile env < 256 ∧ env.value "CollectiveMainloop.dKV_swapAB" = 0 ∧
          Unused env ["Varlen", "mainloop.cu_seqlens_q", "mainloop.cu_seqlens_k", "mainloop.seqused_q",
            "mainloop.seqused_k", "epilogue.cu_seqlens", "epilogue.seqused", "scheduler.cu_seqlens",
            "scheduler.seqused"] ∧
          (if causal then env.value "mainloop.window_size_left" < 0 ∧
              env.value "mainloop.window_size_right" = 0
            else if env.value "Is_local" ≠ 0 then True
            else env.value "mainloop.window_size_left" < 0 ∧
              env.value "mainloop.window_size_right" < 0) ∧
          batch = B ∧ k 2 = Hk ∧ env.value "mainloop.qhead_per_khead_divmod.divisor" = G ∧ q 1 = D ∧
          env.array "mainloop.shape_V" 1 = Dv ∧ tileCount (q 0) (env.value "kBlockM") = NM ∧
          keyTiles env = NN ∧
          GradientShapes env ∧ GroupedShapes env ∧ UngroupedShapes env ∧
          (env.value "epilogue.ptr_dK" = 0 → env.value "epilogue.ptr_dKaccum" ≠ 0) ∧
          (env.value "epilogue.ptr_dV" = 0 → env.value "epilogue.ptr_dVaccum" ≠ 0) ∧
          GradientsAligned env ∧
          (env.value "epilogue.ptr_dK" ≠ 0 → env.value "Varlen" = 0 →
            MapPlace env "epilogue.tma_store_dK" "dK" ∧ MapPlace env "epilogue.tma_store_dV" "dV" ∧
            MapShape env "epilogue.tma_store_dK" "epilogue.shape_dK" ∧
            MapShape env "epilogue.tma_store_dV" "epilogue.shape_dV") ∧
          MapShape env "mainloop.tma_load_Q" "mainloop.shape_Q" ∧
          MapShape env "mainloop.tma_load_dO" "mainloop.shape_dO" ∧
          MapShape env "mainloop.tma_load_K" "mainloop.shape_K" ∧
          MapShape env "mainloop.tma_load_V" "mainloop.shape_V" ∧
          q 1 ≤ headTile env ∧ env.array "mainloop.shape_V" 1 ≤ headTile env ∧
          FastDivisors env ["mainloop.qhead_per_khead_divmod", "mainloop.attention_chunk_divmod"] ∧
          (env.value "epilogue.ptr_dKaccum" ≠ 0 →
            FastDivisor env "epilogue.qhead_per_khead_divmod") ∧
          HardwareIs env ∧ GradientSchedule env ∧
          (if causal then FastDivisors env ["scheduler.block_divmod", "scheduler.head_divmod",
              "scheduler.l2_minor_divmod", "scheduler.l2_major_divmod",
              "scheduler.l2_minor_residual_divmod"]
            else FastDivisor env "scheduler.nsplits_divmod") ∧
          Flag (env.value "CollectiveMainloop.Has_softcap") (decide (input.softcap_val ≠ 0)) ∧
          GridIs env (if causal then env.value "scheduler.total_blocks" else keyTiles env)
            (if causal then 1 else q 2) (if causal then 1 else batch) ∧
          BlockIs env (env.value "MaxThreadsPerBlock")

/-- Gradients are stored to 7% of their magnitude, plus `1e-5`. -/
def gradientTolerance : Tolerance := .scaled (7 / 100) (1 / 100000)

/-- The kernel uses the first `length` cells at `pointer` for itself, without a value at exit. -/
def Scratch {State In Out : Type} (layout : Spec.Layout State In Out) (env : SourceEnv)
    (pointer : String) (length : ℕ) : Prop :=
  ∃ view ∈ layout.outputs, storageOf env view = { workspace := true } ∧
    ∀ cell : ℕ, cell < length → baseAt env view [cell] = some (env.value pointer) ∧
      offsetAt env view [cell] = some (cell : ℤ)

/-- The shapes of the inputs of the layout in order, its scalars, its conditions and the grid and block
sizes included. -/
def gradientsInputs (B Hk G D Dv NM NN : ℕ) (seqlen_q seqlen_k : Fin B → ℕ) : List Spec.Shape :=
  [.dim B fun b => dims [seqlen_q b, Hk * G, D], .dim B fun b => dims [seqlen_k b, Hk, D],
   .dim B fun b => dims [seqlen_k b, Hk, Dv], dims [B], dims [B]] ++ scalars 5 ++
  [.dim B fun b => dims [seqlen_q b, Hk * G, Dv], .dim B fun b => dims [Hk * G, seqlen_q b],
   .dim B fun b => dims [Hk * G, seqlen_q b], .dim B fun b => dims [Hk * G, seqlen_q b, D],
   .dim B fun b => dims [Hk, seqlen_k b, D], .dim B fun b => dims [Hk, seqlen_k b, Dv],
   .dim B fun b => dims [seqlen_k b, Hk, D], .dim B fun b => dims [seqlen_k b, Hk, Dv],
   dims [NM * B * (Hk * G)], dims [NN * B * Hk]] ++ scalars 26 ++ [dims [3], dims [3]]

/-- The shapes of its outputs. -/
def gradientsOutputs (B Hk G D Dv NM NN : ℕ) (seqlen_q seqlen_k : Fin B → ℕ) : List Spec.Shape :=
  [.dim B fun b => dims [Hk * G, seqlen_q b, D], .dim B fun b => dims [Hk, seqlen_k b, D],
   .dim B fun b => dims [Hk, seqlen_k b, Dv], .dim B fun b => dims [seqlen_k b, Hk, D],
   .dim B fun b => dims [seqlen_k b, Hk, Dv], dims [NM * B * (Hk * G)], dims [NN * B * Hk],
   dims [NN * B * Hk]]

/-- Where the gradient kernel reads its tensors and leaves the accumulators, `dk` and `dv`. -/
abbrev GradientsLayout (B Hk G D Dv NM NN : ℕ) (seqlen_q seqlen_k : Fin B → ℕ)
    (layout : Shared.LayoutOf (FlashAttnBwdSm90_spec (𝕜 := ℝ) B Hk G D Dv NM NN seqlen_q seqlen_k)) : Prop :=
  let spec := FlashAttnBwdSm90_spec (𝕜 := ℝ) B Hk G D Dv NM NN seqlen_q seqlen_k
  Shaped layout (gradientsInputs B Hk G D Dv NM NN seqlen_q seqlen_k)
      (gradientsOutputs B Hk G D Dv NM NN seqlen_q seqlen_k) ∧
    ∀ (env : SourceEnv) (blockM blockN headDim warpgroups atomsM atomsN : ℕ),
    env.value "kBlockM" = blockM → env.value "kBlockN" = blockN →
    env.array "CollectiveMainloop.TileShape_MNK" 2 = headDim →
    env.value "CollectiveMainloop.NumMmaWarpGroups" = warpgroups →
    env.value "CollectiveMainloop.AtomLayoutMdQ" = atomsM →
    env.value "CollectiveMainloop.AtomLayoutNdKV" = atomsN →
    ∀ (state) (input),
      let outcome : Outcome _ _ _ := ⟨state, input, spec.f_machine state input, ()⟩
      let tensorMap (b : Fin B) (map : String) (row head column : ℕ) : ℤ :=
        b * env.array (map ++ ".stride") 3 + row * env.array (map ++ ".stride") 1 +
          head * env.array (map ++ ".stride") 2 + column
      let rowSum (b : Fin B) (h : Fin (Hk * G)) (i : Fin (seqlen_q b)) (stride : String) : ℤ :=
        i + h * env.array stride 1 + b * env.array stride 2
      let dq (b : Fin B) (h : Fin (Hk * G)) (i : Fin (seqlen_q b)) (d : Fin D) :=
        h * env.array "mainloop.stride_dQaccum" 1 + b * env.array "mainloop.stride_dQaccum" 2 +
        (dqTile blockM headDim warpgroups atomsM
          (env.value "CollectiveMainloop.dQ_swapAB" ≠ 0)).offset i d
      let params (b : Fin B) := backwardProblem input b
      let queryBox := atomStorage (productColumns env "AtomLayoutNdKV") blockM
      let keyBox := atomStorage (productColumns env "AtomLayoutMdQ") blockN
      let gradientBox :=
        atomStorage (productColumns env "AtomLayoutNdKV") blockN (some gradientTolerance)
      let gradient : Storage := { tolerance := some gradientTolerance }
      let dense (b : Fin B) (tensor : String) (row head column : ℕ) : ℤ :=
        b * env.array ("epilogue.stride_" ++ tensor) 3 + row * env.array ("epilogue.stride_" ++ tensor) 0 +
          head * env.array ("epilogue.stride_" ++ tensor) 2 + column
      let dkv (b : Fin B) (g : Fin Hk) (j : Fin (seqlen_k b)) (stride : String) (column : ℕ) : ℤ :=
        g * env.array stride 1 + b * env.array stride 2 +
        (dkvTile blockN headDim warpgroups atomsN).offset j column
      (∀ b : Fin B,
        Derives layout env state input [b] (seqlen_q b) (env.array "mainloop.shape_Q" 0)) ∧
      (∀ b : Fin B,
        Derives layout env state input [b] (seqlen_k b) (env.array "mainloop.shape_K" 0)) ∧
      Passes layout state input "mainloop.softmax_scale" input.softmax_scale ∧
      Passes layout state input "mainloop.softmax_scale_log2" input.softmax_scale_log2 ∧
      Passes layout state input "mainloop.softcap_val" input.softcap_val ∧
      Passes layout state input "mainloop.window_size_left" input.window_size_left ∧
      Passes layout state input "mainloop.window_size_right" input.window_size_right ∧
      (∀ (b : Fin B) (h : Fin (Hk * G)) (i : Fin (seqlen_q b)) (d : Fin D),
        Reads layout env state input [b, i, h, d] (input.q b i h d) (env.value "mainloop.tma_load_Q")
          (tensorMap b "mainloop.tma_load_Q" i h d) queryBox) ∧
      (∀ (b : Fin B) (g : Fin Hk) (j : Fin (seqlen_k b)) (d : Fin D),
        Reads layout env state input [b, j, g, d] (input.k b j g d) (env.value "mainloop.tma_load_K")
          (tensorMap b "mainloop.tma_load_K" j g d) keyBox) ∧
      (∀ (b : Fin B) (g : Fin Hk) (j : Fin (seqlen_k b)) (e : Fin Dv),
        Reads layout env state input [b, j, g, e] (input.v b j g e) (env.value "mainloop.tma_load_V")
          (tensorMap b "mainloop.tma_load_V" j g e) (atomStorage (headTile env) blockN)) ∧
      (∀ (b : Fin B) (h : Fin (Hk * G)) (i : Fin (seqlen_q b)) (e : Fin Dv),
        Reads layout env state input [b, i, h, e] (input.dout b i h e) (env.value "mainloop.tma_load_dO")
          (tensorMap b "mainloop.tma_load_dO" i h e) queryBox) ∧
      (∀ (b : Fin B) (h : Fin (Hk * G)) (i : Fin (seqlen_q b)),
        Reads layout env state input [b, h, i] (input.softmax_lse_log2 b h i) (env.value "mainloop.mLSE")
          (rowSum b h i "mainloop.stride_LSE_log2")) ∧
      (∀ (b : Fin B) (h : Fin (Hk * G)) (i : Fin (seqlen_q b)),
        Reads layout env state input [b, h, i] (input.dsoftmax_sum b h i) (env.value "mainloop.mdPsum")
          (rowSum b h i "mainloop.stride_dPsum")) ∧
      (∀ (b : Fin B) (h : Fin (Hk * G)) (i : Fin (seqlen_q b)) (d : Fin D),
        Reads layout env state input [b, h, i, d] (state.dq_accum b h i d)
          (env.value "mainloop.mdQaccum") (dq b h i d)) ∧
      (∀ (b : Fin B) (h : Fin (Hk * G)) (i : Fin (seqlen_q b)) (d : Fin D),
        Writes layout env outcome [b, h, i, d] (outcome.state.dq_accum b h i d)
          (env.value "mainloop.mdQaccum") (dq b h i d) gradient
          (some (|state.dq_accum b h i d| + dqMagnitude (params b) h i d))) ∧
      (∀ (b : Fin B) (g : Fin Hk) (j : Fin (seqlen_k b)) (d : Fin D),
        Reads layout env state input [b, g, j, d] (state.dk_accum.map fun held => held b g j d)
          (env.value "epilogue.mdKaccum") (dkv b g j "epilogue.stride_dKaccum" d)) ∧
      (∀ (b : Fin B) (g : Fin Hk) (j : Fin (seqlen_k b)) (d : Fin D),
        Writes layout env outcome [b, g, j, d] (outcome.state.dk_accum.map fun held => held b g j d)
          (env.value "epilogue.mdKaccum") (dkv b g j "epilogue.stride_dKaccum" d) gradient
          (some (state.dk_accum.map fun held => |held b g j d| + dkMagnitude (params b) g j d))) ∧
      (∀ (b : Fin B) (g : Fin Hk) (j : Fin (seqlen_k b)) (d : Fin D),
        Reads layout env state input [b, j, g, d] (state.dk.map fun held => held b j g d)
          (env.value "epilogue.ptr_dK") (dense b "dK" j g d)) ∧
      (∀ (b : Fin B) (g : Fin Hk) (j : Fin (seqlen_k b)) (e : Fin Dv),
        Reads layout env state input [b, g, j, e] (state.dv_accum.map fun held => held b g j e)
          (env.value "epilogue.mdVaccum") (dkv b g j "epilogue.stride_dVaccum" e)) ∧
      (∀ (b : Fin B) (g : Fin Hk) (j : Fin (seqlen_k b)) (e : Fin Dv),
        Writes layout env outcome [b, g, j, e] (outcome.state.dv_accum.map fun held => held b g j e)
          (env.value "epilogue.mdVaccum") (dkv b g j "epilogue.stride_dVaccum" e) gradient
          (some (state.dv_accum.map fun held => |held b g j e| + dvMagnitude (params b) g j e))) ∧
      (∀ (b : Fin B) (g : Fin Hk) (j : Fin (seqlen_k b)) (e : Fin Dv),
        Reads layout env state input [b, j, g, e] (state.dv.map fun held => held b j g e)
          (env.value "epilogue.ptr_dV") (dense b "dV" j g e)) ∧
      (∀ (b : Fin B) (g : Fin Hk) (j : Fin (seqlen_k b)) (d : Fin D),
        Writes layout env outcome [b, j, g, d] (outcome.state.dk.map fun held => held b j g d)
          (env.value "epilogue.tma_store_dK") (tensorMap b "epilogue.tma_store_dK" j g d) gradientBox
          (some (state.dk.map fun _ => dkMagnitude (params b) g j d))) ∧
      (∀ (b : Fin B) (g : Fin Hk) (j : Fin (seqlen_k b)) (e : Fin Dv),
        Writes layout env outcome [b, j, g, e] (outcome.state.dv.map fun held => held b j g e)
          (env.value "epilogue.tma_store_dV") (tensorMap b "epilogue.tma_store_dV" j g e) gradientBox
          (some (state.dv.map fun _ => dvMagnitude (params b) g j e))) ∧
      Scratch layout env "mainloop.dq_semaphore" (NM * B * (Hk * G)) ∧
      Scratch layout env "epilogue.dk_semaphore" (NN * B * Hk) ∧
      Scratch layout env "epilogue.dv_semaphore" (NN * B * Hk)

def GradientsLayoutExpected : Prop :=
  ∀ (B Hk G D Dv NM NN : ℕ) (seqlen_q seqlen_k : Fin B → ℕ),
    let spec := FlashAttnBwdSm90_spec (𝕜 := ℝ) B Hk G D Dv NM NN seqlen_q seqlen_k
    ∃ layout, spec.Layout = some layout ∧ GradientsLayout B Hk G D Dv NM NN seqlen_q seqlen_k layout

/-! ### `FlashAttnBwdPostprocessConvertdQ` -/

/-- `dq` is the scale times the accumulator, whatever `dq` held. -/
def PostprocessExpected : Prop :=
  ∀ {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [Transcendental 𝕜]
    (B H L D : ℕ) (seqlen_q : Fin B → ℕ) (state) (input) (b : Fin B) (i : Fin (seqlen_q b))
    (h : Fin H) (d : Fin D),
    ((FlashAttnBwdPostprocessConvertdQ_spec (𝕜 := 𝕜) B H L D seqlen_q).f_machine state input).dq
      b i h d = input.softmax_scale * input.dQaccum b h i d

/-- The accumulator is within what the gradient kernel leaves, and the scale is at most `1`. -/
def PostprocessPreExpected : Prop :=
  ∀ {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [Transcendental 𝕜]
    (B H L D : ℕ) (seqlen_q : Fin B → ℕ) (state) (input),
    (FlashAttnBwdPostprocessConvertdQ_spec (𝕜 := 𝕜) B H L D seqlen_q).Pre state input ↔
      (∀ b h i d, |input.dQaccum b h i d| ≤ 1769472) ∧
      0 ≤ input.softmax_scale ∧ input.softmax_scale ≤ 1

/-- Postprocess runs one block for each tile of the longest problem's rows, head and problem. With
`cu_seqlens` the problems' rows follow each other in `dQ`, and each starts at a whole tile of the one
accumulator. -/
def PostprocessLaunchExpected : Prop :=
  ∀ {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [Transcendental 𝕜]
    (B H L D : ℕ) (seqlen_q : Fin B → ℕ),
    ∃ layout, (FlashAttnBwdPostprocessConvertdQ_spec (𝕜 := 𝕜) B H L D seqlen_q).Layout = some layout ∧
      layout.inputs.length = 25 ∧
      ∀ (env : SourceEnv) (state) (input),
        let shape := env.array "shape_dQ"
        let stride := env.array "stride_dQ"
        let accum := env.array "shape_dQaccum"
        let varlen := env.value "cu_seqlens" ≠ 0
        let start := env.array "cu_seqlens"
        let used := env.array "seqused"
        Launches layout env state input ↔
          env.value "IsSm90" = 1 ∧
          PointersAligned env ["ptr_dQ"] ∧ (shape 1).tmod 8 = 0 ∧
          0 < shape 1 ∧ shape 1 ≤ env.value "kHeadDim" ∧
          StridesOfCopies env ["stride_dQ"] ∧ (0 ≤ stride 0 ∧ 0 ≤ stride 2 ∧ 0 ≤ stride 3) ∧
          (stride 2 = shape 1 ∧ stride 0 = shape 2 * shape 1 ∧
            (env.value "cu_seqlens" = 0 → stride 3 = shape 0 * stride 0) ∧
            accum 1 = shape 2 ∧ accum 2 = (if varlen then 1 else (B : ℤ)) ∧
            shape 3 = if varlen then 1 else (B : ℤ)) ∧
          (env.array "stride_dQaccum" 1 = accum 0 ∧
            env.array "stride_dQaccum" 2 = if varlen then 0 else accum 0 * accum 1) ∧
          accum 0 = roundUp (if varlen then shape 0 + B * env.value "kBlockM" else shape 0)
            (env.value "kBlockM") * env.value "kHeadDim" ∧
          (∀ b : Fin B, varlen → start (b + 1) ≤ shape 0) ∧
          (∀ b : Fin B, varlen → env.value "seqused" ≠ 0 → used b ≤ start (b + 1) - start b) ∧
          IntArray env "cu_seqlens" (B + 1) ∧ IntArray env "seqused" B ∧
          (∀ b : Fin B, (varlen → 0 ≤ start b ∧ start b ≤ start (b + 1)) ∧
            (env.value "seqused" ≠ 0 → 0 ≤ used b)) ∧
          (∀ b : Fin B, usedLength env "seqused" "cu_seqlens" (shape 0) b ≤ L) ∧
          (env.value "cu_seqlens" = 0 → (L : ℤ) = shape 0) ∧ (L : ℤ) < 2 ^ 31 ∧
          (∀ b : Fin B, usedLength env "seqused" "cu_seqlens" (shape 0) b = seqlen_q b) ∧
          shape 2 = H ∧ shape 1 = D ∧
          GridIs env (tileCount L (env.value "kBlockM")) H B ∧
          BlockIs env (env.value "MaxThreadsPerBlock")

/-- The shapes of the inputs of the layout in order, its scalars, its conditions and the grid and block
sizes included. -/
def postprocessInputs (B H D : ℕ) (seqlen_q : Fin B → ℕ) : List Spec.Shape :=
  [.dim B fun b => dims [H, seqlen_q b, D]] ++ scalars 9 ++ [dims [B], dims [B]] ++ scalars 2 ++
  [dims [B], dims [B]] ++ scalars 3 ++ [dims [B], .dim B fun b => dims [seqlen_q b, H, D]] ++
  scalars 2 ++ [dims [3], dims [3]]

/-- The shapes of its outputs. -/
def postprocessOutputs (B H D : ℕ) (seqlen_q : Fin B → ℕ) : List Spec.Shape :=
  [.dim B fun b => dims [seqlen_q b, H, D]]

/-- Where postprocess reads the accumulator and writes `dq`. -/
abbrev PostprocessLayout {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [Transcendental 𝕜]
    (B H L D : ℕ) (seqlen_q : Fin B → ℕ)
    (layout : Shared.LayoutOf (FlashAttnBwdPostprocessConvertdQ_spec (𝕜 := 𝕜) B H L D seqlen_q)) : Prop :=
  let spec := FlashAttnBwdPostprocessConvertdQ_spec (𝕜 := 𝕜) B H L D seqlen_q
  Shaped layout (postprocessInputs B H D seqlen_q) (postprocessOutputs B H D seqlen_q) ∧
    ∀ (env : SourceEnv) (tile : AccumTile), env.value "kBlockM" = tile.rows →
    env.value "kHeadDim" = tile.columns → env.value "MmaShapeN" = tile.width →
    env.value "NumdQWarpGgroups" = tile.warpgroups →
    (env.value "dQ_swapAB" ≠ 0 ↔ tile.transposed = true) →
    ∀ (state) (input),
      let outcome : Outcome _ _ _ := ⟨state, input, spec.f_machine state input, ()⟩
      Passes layout state input "softmax_scale" input.softmax_scale ∧
      (∀ b : Fin B,
        Derives layout env state input [b] (seqlen_q b)
          (usedLength env "seqused" "cu_seqlens" (env.array "shape_dQ" 0) b)) ∧
      (∀ (b : Fin B) (h : Fin H) (i : Fin (seqlen_q b)) (d : Fin D),
        Reads layout env state input [b, h, i, d] (input.dQaccum b h i d) (env.value "mdQaccum")
          (h * env.array "stride_dQaccum" 1 +
            (if env.value "cu_seqlens" ≠ 0 then blockStart env "cu_seqlens" b * tile.columns
              else b * env.array "stride_dQaccum" 2) + tile.offset i d)) ∧
      (∀ (b : Fin B) (h : Fin H) (i : Fin (seqlen_q b)) (d : Fin D),
        Reads layout env state input [b, i, h, d] (state.dq b i h d) (env.value "ptr_dQ")
          (denseOffset env "stride_dQ" "cu_seqlens" b i h + d)) ∧
      (∀ (b : Fin B) (h : Fin H) (i : Fin (seqlen_q b)) (d : Fin D),
        Writes layout env outcome [b, i, h, d] (outcome.state.dq b i h d) (env.value "ptr_dQ")
          (denseOffset env "stride_dQ" "cu_seqlens" b i h + d)
          { tolerance := some (.allclose (1 / 100000) (16 / 1000)) })

def PostprocessLayoutExpected : Prop :=
  ∀ {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [Transcendental 𝕜]
    (B H L D : ℕ) (seqlen_q : Fin B → ℕ),
    let spec := FlashAttnBwdPostprocessConvertdQ_spec (𝕜 := 𝕜) B H L D seqlen_q
    ∃ layout, spec.Layout = some layout ∧ PostprocessLayout B H L D seqlen_q layout

end AMDGPU.Shared.Flash3
