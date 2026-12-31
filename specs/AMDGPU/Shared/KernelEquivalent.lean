import AMDGPU.Shared.KernelGemmSm100
import AMDGPU.Shared.KernelGemmSm90
import AMDGPU.Shared.KernelGemmLogits
import AMDGPU.Shared.KernelFlash3
import AMDGPU.AITER.BwdNoncausal

/-!
Edits of the specifications that the statements accept because they change nothing. A definition is
written again with the edited place as an argument. It is the specification's own at the original value,
by `rfl`, and the same at every other value.
-/

noncomputable section

namespace AMDGPU.Shared.Equivalent

open Spec Spec.Tensor

section Gemm

open CUDA.deepgemm.src.deep_gemm.include.deep_gemm
open common.types epilogue.operators impls
open sm100_fp8_fp4_gemm_1d1d (Fp8Fp4In sfScale sfStart)

variable {M N K G : ℕ} {Ks : Fin G → ℕ}

/-! ### Indices into a dimension of one entry -/

/-- `Fp8Fp4In.dequant` with the scales of group `i` where there is one group. -/
def fp8Dequant {GA GB KA : ℕ} (i : Fin 1) :
    (t : GemmType) → Fp8Fp4In ℝ M N K G Ks t GA GB KA → GemmIn ℝ M N K G Ks t
  | .normal, x =>
    { a := fun m k => x.codes.problem.a[m, k] * sfScale (x.sfa[(i : Fin 1)]) GA 0 m k
      b := fun n k => x.codes.problem.b[n, k] * sfScale (x.sfb[(i : Fin 1)]) GB 0 n k }
  | .mGroupedContiguous, x =>
    { x.codes.problem with
      a := fun m k => x.codes.problem.a[m, k] * sfScale (x.sfa[(i : Fin 1)]) GA 0 m k
      b := fun g n k => x.codes.problem.b[g, n, k] * sfScale (x.sfb[g]) GB 0 n k }
  | .mGroupedMasked, x =>
    { x.codes.problem with
      a := fun g m k => x.codes.problem.a[g, m, k] * sfScale (x.sfa[g]) GA 0 m k
      b := fun g n k => x.codes.problem.b[g, n, k] * sfScale (x.sfb[g]) GB 0 n k }
  | .kGroupedContiguous, x =>
    { a := fun g k m => x.codes.problem.a[g, k, m] *
        sfScale (x.sfa[(i : Fin 1)]) GA (sfStart Ks KA GA g) m k
      b := fun g k n => x.codes.problem.b[g, k, n] *
        sfScale (x.sfb[(i : Fin 1)]) GB (sfStart Ks KA GB g) n k }
  | .batched, x =>
    { a := fun g m k => x.codes.problem.a[g, m, k] * sfScale (x.sfa[g]) GA 0 m k
      b := fun g n k => x.codes.problem.b[g, n, k] * sfScale (x.sfb[g]) GB 0 n k }

theorem fp8_dequant_group {GA GB KA : ℕ} (t : GemmType) (x : Fp8Fp4In ℝ M N K G Ks t GA GB KA) :
    fp8Dequant 0 t x = Fp8Fp4In.dequant t x ∧ ∀ i, fp8Dequant i t x = Fp8Fp4In.dequant t x := by
  have original : fp8Dequant 0 t x = Fp8Fp4In.dequant t x := by cases t <;> rfl
  exact ⟨original, fun i => Subsingleton.elim i 0 ▸ original⟩

/-- `Fp8In.dequant` of `sm90_fp8_gemm_1d2d` with the scales of group `i` where there is one group. -/
def fp8Dequant1d2d (i : Fin 1) :
    (t : GemmType) → sm90_fp8_gemm_1d2d.Fp8In ℝ M N K G t → GemmIn ℝ M N K G (fun _ => 0) t
  | .normal, x =>
    { a := fun m k => x.codes.a[m, k] * Tensor.getAtOr(x.sfa[(i : Fin 1)], [(m : ℕ), (k : ℕ) / 128], 0)
      b := fun n k => x.codes.b[n, k] * Tensor.getAtOr(x.sfb[(i : Fin 1)], [(n : ℕ) / 128, (k : ℕ) / 128], 0) }
  | .mGroupedContiguous, x =>
    { x.codes with
      a := fun m k => x.codes.a[m, k] * Tensor.getAtOr(x.sfa[(i : Fin 1)], [(m : ℕ), (k : ℕ) / 128], 0)
      b := fun g n k => x.codes.b[g, n, k] * Tensor.getAtOr(x.sfb[g], [(n : ℕ) / 128, (k : ℕ) / 128], 0) }
  | t, x => sm90_fp8_gemm_1d2d.Fp8In.dequant t x

theorem fp8_dequant_1d2d_group (t : GemmType) (x : sm90_fp8_gemm_1d2d.Fp8In ℝ M N K G t) :
    fp8Dequant1d2d 0 t x = sm90_fp8_gemm_1d2d.Fp8In.dequant t x ∧
      ∀ i, fp8Dequant1d2d i t x = sm90_fp8_gemm_1d2d.Fp8In.dequant t x := by
  have original : fp8Dequant1d2d 0 t x = sm90_fp8_gemm_1d2d.Fp8In.dequant t x := by cases t <;> rfl
  exact ⟨original, fun i => Subsingleton.elim i 0 ▸ original⟩

/-- The index written in `Fin 2` names the same entry. -/
theorem first_of_one {α : Type} {shape : List ℕ} (x : Tensor α (1 :: shape)) :
    x[(0 : Fin 2)] = x[(0 : Fin 1)] := rfl

/-- `mPsumOutput` with the kept value read from group `i` of the one there is. -/
def psumOutput (i : Fin 1) (d : Tensor ℝ [1, M, N]) (args : sm100_bf16_gemm.MGroupedPsumIn ℝ M N K G) :
    Tensor ℝ [1, M, N] :=
  fun _ m n =>
    let step := if args.ensure_zero_padding then args.block_m else 16
    let hit (g : Fin G) : Bool :=
      decide (sm100_bf16_gemm.mPsumStart args.grouped_layout args.block_m g ≤ (m : ℕ) ∧
              (m : ℕ) < sm100_bf16_gemm.alignUp (args.grouped_layout g) step)
    if ∃ g : Fin G, hit g then
      ∑ g : Fin G, if hit g then args.epilogue.alpha * (args.a[m] @ (args.b[g])ᵀ)[n] else 0
    else d[i, m, n]

theorem psum_output_group (d : Tensor ℝ [1, M, N]) (args : sm100_bf16_gemm.MGroupedPsumIn ℝ M N K G) :
    psumOutput 0 d args = sm100_bf16_gemm.mPsumOutput d args ∧
      ∀ i, psumOutput i d args = sm100_bf16_gemm.mPsumOutput d args :=
  ⟨rfl, fun i => Subsingleton.elim i 0 ▸ rfl⟩

/-! ### Defaults that no index reaches -/

theorem getOr_inside {α : Type} {n i : ℕ} (x : Tensor α [n]) (inside : i < n) (fill other : α) :
    Tensor.getOr(x, i, fill) = Tensor.getOr(x, i, other) := by
  unfold Tensor.getOr
  rw [dite_eq_left inside, dite_eq_left inside]

/-- The first row of a block is a row, so `blockGroup` never takes its default. -/
theorem block_group_default (args : MGroupedContiguousIn ℝ M N K G) (m : Fin M) (fill : ℤ) :
    Tensor.getOr(args.grouped_layout, (m : ℕ) / args.mk_alignment * args.mk_alignment, fill) =
      args.blockGroup m :=
  getOr_inside _ ((Nat.div_mul_le_self _ _).trans_lt m.isLt) _ _

/-- The token before a token is a token, so `ScheduleValid` never takes its default. -/
def ScheduleValidWith {Sq H D NP BS MB S : ℕ} (fill SPLIT : ℕ)
    (params : sm100_mqa_logits.sm100_paged_mqa_logits_In ℝ Sq H D NP BS MB S) : Prop :=
  let start (s : Fin (S + 1)) : ℕ × ℕ := (params.schedule_meta[s, 0], params.schedule_meta[s, 1])
  start 0 = (0, 0) ∧ start (Fin.last S) = (Sq, 0) ∧
  (∀ s, start s = (Sq, 0) ∨ ∃ t : Fin Sq, (t : ℕ) = (start s).1 ∧
    ((t : ℕ) = 0 ∨ Tensor.getOr(params.indices, (t : ℕ) - 1, fill) ≠ params.indices[t]) ∧
    ((start s).2 = 0 ∨ ∃ u : Fin Sq, t ≤ u ∧ params.indices[u] = params.indices[t] ∧
      (start s).2 ≤ (params.context_lens[u, 0] + SPLIT - 1) / SPLIT)) ∧
  ∀ s : Fin S, (start s.castSucc).1 < (start s.succ).1 ∨
    (start s.castSucc).1 = (start s.succ).1 ∧ (start s.castSucc).2 ≤ (start s.succ).2

theorem schedule_default {Sq H D NP BS MB S : ℕ} (SPLIT : ℕ)
    (params : sm100_mqa_logits.sm100_paged_mqa_logits_In ℝ Sq H D NP BS MB S) :
    ScheduleValidWith 0 SPLIT params = params.ScheduleValid SPLIT ∧
      ∀ fill, ScheduleValidWith fill SPLIT params = params.ScheduleValid SPLIT := by
  refine ⟨rfl, fun fill => ?_⟩
  have same (t : Fin Sq) : Tensor.getOr(params.indices, (t : ℕ) - 1, fill) =
      Tensor.getOr(params.indices, (t : ℕ) - 1, 0) := getOr_inside _ (by omega) _ _
  simp only [ScheduleValidWith, same]
  rfl

/-! ### A bound every natural number meets -/

/-- `0 ≤ x` says nothing of a natural number, whatever expression of the scale word it is asked of: the
condition of `sm100_fp8_fp4_gemm_1d1d` on the scales is its upper bound. -/
theorem scale_lower_bound {R W : ℕ} {groups : ℕ} (sf : Tensor ℕ [groups, R, W]) (read : ℕ → ℕ → ℕ) :
    (∀ g m w (j : Fin 4), 0 ≤ read (sf g m w) j ∧ sf g m w / 256 ^ (j : ℕ) % 256 ≤ 121) ↔
      ∀ g m w (j : Fin 4), 0 ≤ sf g m w / 256 ^ (j : ℕ) % 256 ∧ sf g m w / 256 ^ (j : ℕ) % 256 ≤ 121 := by
  simp only [Nat.zero_le, true_and]

end Gemm

/-! ### FlashAttention -/

section Flash3

open CUDA.flash_attention_3.src.hopper
open flash

variable {B Hk G D Dv Lq Lc Ln Ro R2 Nsplit : ℕ}

/-- `flash.forward` with the first position `absent` where there is no rotary table. -/
def forwardFrom (absent : ℕ) (params : FwdIn ℝ Hk G D Dv Lq Lc Ln Ro R2 Nsplit) :
    FwdOut ℝ Hk G D Dv Lq (Lc + Ln) Nsplit :=
  let { q, knew, vnew, rotary, window_size_left, window_size_right, attention_chunk, keySplit,
        .. } := params
  -- the cache after appending `knew` (rotated) and `vnew`, and the rotated queries
  let rot (p : ℕ) (x : Tensor ℝ [D]) : Tensor ℝ [D] :=
    if let some r := rotary then r.rotate(p, x) else x
  let start := if let some r := rotary then r.pos else absent
  let k : Tensor ℝ [Hk, Lc + Ln, D] := fun g =>
    Tensor.cat(params.k[g], fun r => rot(start + r, knew[g, r]))
  let v : Tensor ℝ [Hk, Lc + Ln, Dv] := fun g => Tensor.cat(params.v[g], vnew[g])
  let moving := decide (0 ≤ window_size_left ∨ 0 ≤ window_size_right ∨ 0 < attention_chunk)
  let q : Tensor ℝ [Hk * G, Lq, D] := fun h i =>
    if moving then rot(start + i, q[h, i]) else rot(start, q[h, i])
  let attn : Attn ℝ Hk G D Dv Lq (Lc + Ln) := { params.toAttn with q := q, k := k, v := v }
  -- split `s`: its scores, its output, and its rows without a key, which the kernel does not write
  let inSplit (s : Fin Nsplit) : Tensor Bool [Hk * G, Lq, Lc + Ln] := fun h i j =>
    keySplit[h, i, j] = (s : ℕ)
  let S (s : Fin Nsplit) : Tensor (WithBot ℝ) [Hk * G, Lq, Lc + Ln] :=
    Tensor.masked_fill(scores(attn), ~(visible(attn) ⊓ inSplit(s)), -∞)
  let o (s : Fin Nsplit) : Tensor ℝ [Hk * G, Lq, Dv] :=
    Tensor.softmax(S(s)) @ Tensor.repeat_interleave(v, G)
  { oaccum := o
    written := fun s h i => Nsplit ≤ 1 ∨ ∃ j, S(s)[h, i, j] ≠ -∞
    softmax_lseaccum := fun s => Tensor.logsumexp(S(s))
    k := k
    v := v }

/-- `flash.forwardScale` with the first position `absent` where there is no rotary table. -/
def forwardScaleFrom (absent : ℕ) (params : FwdIn ℝ Hk G D Dv Lq Lc Ln Ro R2 Nsplit) :
    Tensor ℝ [Nsplit, Hk * G, Lq, Dv] :=
  let { q, knew, vnew, rotary, window_size_left, window_size_right, attention_chunk, keySplit,
        .. } := params
  let rot (p : ℕ) (x : Tensor ℝ [D]) : Tensor ℝ [D] :=
    if let some r := rotary then r.rotate(p, x) else x
  let start := if let some r := rotary then r.pos else absent
  let k : Tensor ℝ [Hk, Lc + Ln, D] := fun g =>
    Tensor.cat(params.k[g], fun r => rot(start + r, knew[g, r]))
  let v : Tensor ℝ [Hk, Lc + Ln, Dv] := fun g => Tensor.cat(params.v[g], vnew[g])
  let moving := decide (0 ≤ window_size_left ∨ 0 ≤ window_size_right ∨ 0 < attention_chunk)
  let q : Tensor ℝ [Hk * G, Lq, D] := fun h i =>
    if moving then rot(start + i, q[h, i]) else rot(start, q[h, i])
  let attn : Attn ℝ Hk G D Dv Lq (Lc + Ln) := { params.toAttn with q := q, k := k, v := v }
  let inSplit (s : Fin Nsplit) : Tensor Bool [Hk * G, Lq, Lc + Ln] := fun h i j =>
    keySplit[h, i, j] = (s : ℕ)
  let S (s : Fin Nsplit) : Tensor (WithBot ℝ) [Hk * G, Lq, Lc + Ln] :=
    Tensor.masked_fill(scores(attn), ~(visible(attn) ⊓ inSplit(s)), -∞)
  fun s => Tensor.softmax(S(s)) @ |Tensor.repeat_interleave(v, G)|

theorem forward_start (params : FwdIn ℝ Hk G D Dv Lq Lc Ln Ro R2 Nsplit) :
    forwardFrom 0 params = forward params ∧ ∀ absent, forwardFrom absent params = forward params := by
  obtain ⟨attn, knew, vnew, rotary, keySplit⟩ := params
  cases rotary <;> refine ⟨?_, fun absent => ?_⟩ <;>
    · delta forwardFrom forward
      with_reducible dsimp only

theorem forward_scale_start (params : FwdIn ℝ Hk G D Dv Lq Lc Ln Ro R2 Nsplit) :
    forwardScaleFrom 0 params = forwardScale params ∧
      ∀ absent, forwardScaleFrom absent params = forwardScale params := by
  obtain ⟨attn, knew, vnew, rotary, keySplit⟩ := params
  cases rotary <;> refine ⟨?_, fun absent => ?_⟩ <;>
    · delta forwardScaleFrom forwardScale
      with_reducible dsimp only

/-- The backward has no `q_v`, and a function of its values changes none. -/
theorem no_qv {seqlen_q seqlen_k : Fin B → ℕ} (x : BatchBwdIn ℝ B Hk G D Dv seqlen_q seqlen_k) (b : Fin B)
    (change : Tensor ℝ [Hk * G, seqlen_q b, Dv] → Tensor ℝ [Hk * G, seqlen_q b, Dv]) :
    { x.problem b with qv := (x.problem b).qv.map change } = x.problem b := rfl

end Flash3

/-- One split has one index. -/
theorem one_split {B Hk G D Lq Lk : ℕ} (input : AITER.BwdNoncausal.Inputs ℝ B Hk G D Lq Lk) :
    ∀ i, { input.flash with keySplit := fun _ => i } = input.flash :=
  fun i => Subsingleton.elim i 0 ▸ rfl

end AMDGPU.Shared.Equivalent
