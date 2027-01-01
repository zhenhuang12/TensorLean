import AMDGPU.Symbolic.MetaTheory.StepSound

/-!
Symbolic effects of the scalar carries, 64-bit scalar shifts, `V_LSHL_ADD_U64` and moves within rows of
16 lanes, and the theorem that covers every instruction. The variants of `_bwd_preprocess` need these.
-/

namespace AMDGPU.Symbolic

section Effects

variable {env : Env} {r : Regs} {G : Graph}

/-- A step of a proof about 64-bit halves. -/
macro "halves" : tactic => `(tactic| (
  simp only [Op.eval, List.map, LaneOp.eval, pair_half, shift64_eval, Fin.getElem_fin,
    Vector.getElem_ofFn]
  try rfl))

theorem sop1Node_runs (op : SOp1) {a : Id} {x : Word} (h : Denotes env G a fun _ => x) :
    Runs env r G (sop1Node op a) fun G' id => Denotes env G' id fun _ => op.eval x := by
  cases op with
  | not =>
    refine .bind (lit_runs _) fun _ _ _ ones => (bin_runs (h.mono (by extends)) ones).weaken
      fun _ _ value => value.congr fun _ => ?_
    simp only [BinOp.eval, SOp1.eval]
    exact BitVec.xor_allOnes
  | abs =>
    refine .bind (lit_runs _) fun _ _ _ zero => .bind (node2_runs (h.mono (by extends)) zero)
      fun _ _ _ less => .bind (bin_runs (zero.mono (by extends)) (h.mono (by extends)))
      fun _ _ _ negated => (node3_runs (less.mono (by extends)) negated (h.mono (by extends))).weaken
      fun _ _ value => value.congr fun _ => ?_
    have sign : x.slt 0 = x.msb := by rw [BitVec.slt_eq_decide, BitVec.msb_eq_toInt]; rfl
    have minus : (0 : Word) - x = -x := BitVec.zero_sub x
    simp only [Op.eval, List.map, LaneOp.eval, select_flag, BinOp.eval, SOp1.eval, sign, minus]

theorem sop1_effect (op : SOp1) (dst : SReg) (a : SSrc) (next : Nat) :
    EffectSound env r G (.sop1 op dst a) next := by
  refine .bind (ssrc_runs a) fun _ _ _ ha => .bind (sop1Node_runs op ha) fun _ _ _ hv =>
    .bind (node1_runs hv) fun _ _ _ hs => .pure fun G' _ =>
    .writes (.cons (.s (by known)) (.cons (.scc ?_) .nil)) .pc
  exact (hs.mono (by extends)).congr fun _ => rfl

theorem saddCarry_effect (subtract : Bool) (dst : SReg) (a b : SSrc) (next : Nat) :
    EffectSound env r G (.saddCarry subtract dst a b) next := by
  refine .bind (ssrc_runs a) fun _ _ _ ha => .bind (ssrc_runs b) fun _ _ _ hb =>
    .bind readScc_runs fun _ _ _ hc => .bind (node3_runs (by known) (by known) (by known))
    fun _ _ _ hv => .bind (node3_runs (by known) (by known) (by known)) fun _ _ _ hs =>
    .pure fun G' _ => .writes (.cons (.s ?_) (.cons (.scc ?_) .nil)) .pc
  · refine (hv.mono (by extends)).congr fun _ => ?_
    simp only [Op.eval, List.map, LaneOp.eval, addCarryValue, Simplify.flag_ne_zero]
    rfl
  · refine (hs.mono (by extends)).congr fun _ => ?_
    simp only [Op.eval, List.map, LaneOp.eval, addCarryValue, Simplify.flag_ne_zero]
    rfl

theorem sshift64_effect (op : VShift64) (dst : SReg) (value : SSrc64) (amount : SSrc) (next : Nat) :
    EffectSound env r G (.sshift64 op dst value amount) next := by
  refine .bind (ssrc64_runs value) fun _ value _ hv => ?_
  obtain ⟨v0, v1⟩ := hv
  refine .bind (ssrc_runs amount) fun _ _ _ ha => .bind (lit_runs _) fun _ _ _ hz =>
    .bind (node4_runs (v0.mono (by extends)) (v1.mono (by extends)) (by known) (by known))
      fun _ _ _ h0 =>
    .bind (node4_runs (v0.mono (by extends)) (v1.mono (by extends)) (by known) (by known))
      fun _ _ _ h1 => ?_
  have h0 := h0.congr (value' := fun _ => half false (op.eval (r.ssrc _) (r.ssrc64 _)))
    fun _ => by halves
  have h1 := h1.congr (value' := fun _ => half true (op.eval (r.ssrc _) (r.ssrc64 _)))
    fun _ => by halves
  exact .bind (nonzero64_runs (h0.mono (by extends)) h1) fun _ _ _ h2 => .pure fun G' _ =>
    .writes (.cons (.s (h0.mono (by extends))) (.cons (.s (h1.mono (by extends)))
      (.cons (.scc (h2.mono (by extends))) .nil))) .pc

theorem movDppRows_effect (rows : BitVec 4) (dst src : VReg) (select : Dpp) (next : Nat) :
    EffectSound env r G (.movDppRows rows dst src select) next := by
  refine .bind active_runs fun _ mask _ hm => .bind execMask_runs fun _ _ _ h => ?_
  obtain ⟨low, high⟩ := h
  refine .bind (readV_runs _) fun _ _ _ old => .bind (readV_runs _) fun _ _ _ ha =>
    .bind (node3_runs (low.mono (by extends)) (high.mono (by extends)) ha) fun _ _ _ moved =>
    .bind (lit_runs _) fun _ _ _ row0 => .bind (lit_runs _) fun _ _ _ row1 =>
    .bind (node2_runs (by known) row1) fun _ _ _ row =>
    .bind (node3_runs row (by known) (by known)) fun _ _ _ value => .pure fun G' _ =>
    .writes (.cons (.v (by known) ?_) .nil) .pc
  refine (value.mono (by extends)).congr fun lane => ?_
  simp only [Op.eval, List.map, LaneOp.eval, select_flag, maskOf_exec, Fin.getElem_fin,
    Vector.getElem_ofFn, maskOf, pair_half, rowMask, BitVec.getLsbD_ofFnLE, lane.isLt, dite_true]
  split
  · simp only [Regs.fetch, Regs.exec, Fin.getElem_fin, Vector.getElem_ofFn]; rfl
  · rfl

theorem half_xor (high : Bool) (x y : BitVec 64) : half high (x ^^^ y) = half high x ^^^ half high y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [Simplify.getLsbD_half, BitVec.getLsbD_xor, hi, decide_true, Bool.true_and]

theorem scmp64_effect (equal : Bool) (a b : SSrc64) (next : Nat) :
    EffectSound env r G (.scmp64 equal a b) next := by
  refine .bind (ssrc64_runs a) fun _ a' _ ha => ?_
  obtain ⟨a0, a1⟩ := ha
  refine .bind (ssrc64_runs b) fun _ b' _ hb => ?_
  obtain ⟨b0, b1⟩ := hb
  refine .bind (bin_runs (a0.mono (by extends)) b0) fun _ low _ h0 =>
    .bind (bin_runs (a1.mono (by extends)) (b1.mono (by extends))) fun _ high _ h1 => ?_
  have h0 := h0.congr fun _ => (half_xor false _ _).symm
  have h1 := h1.congr fun _ => (half_xor true _ _).symm
  refine .bind (nonzero64_runs (h0.mono (by extends)) h1) fun _ differs _ h2 => ?_
  have test : (r.ssrc64 a ^^^ r.ssrc64 b != 0) = !(r.ssrc64 a == r.ssrc64 b) := by
    rw [Bool.eq_iff_iff]
    simp [BitVec.xor_eq_zero_iff]
  cases equal
  · refine .pure fun _ _ => .writes (.cons (.scc ((h2.mono (by extends)).congr fun _ => ?_)) .nil) .pc
    rw [test]
    simp
  · refine .bind (lit_runs _) fun _ one _ h3 => .bind (bin_runs (h2.mono (by extends)) h3)
      fun _ _ _ h4 => .pure fun _ _ => .writes (.cons (.scc ((h4.mono (by extends)).congr fun _ => ?_)) .nil) .pc
    rw [test]
    cases r.ssrc64 a == r.ssrc64 b <;> rfl

theorem vmov64_effect (dst : VReg) (src : VSrc64) (next : Nat) :
    EffectSound env r G (.vmov64 dst src) next := by
  refine .bind active_runs fun _ mask _ hm => .bind (vsrc64_runs src) fun _ value _ hv =>
    .pure fun G' _ => .writes (.cons (.v (by known) ?_) (.cons (.v (by known) ?_) .nil)) .pc
  · exact (hv.1.mono (by extends)).congr fun lane => by simp [half]
  · exact (hv.2.mono (by extends)).congr fun lane => by simp [half]

theorem lshlAdd64_effect (dst : VReg) (value : VSrc64) (shift : Nat) (addend : VSrc64) (next : Nat) :
    EffectSound env r G (.lshlAdd64 dst value shift addend) next := by
  refine .bind active_runs fun _ mask _ hm => .bind (vsrc64_runs value) fun _ value _ hv =>
    .bind (vsrc64_runs addend) fun _ addend _ ha => ?_
  obtain ⟨v0, v1⟩ := hv
  obtain ⟨a0, a1⟩ := ha
  dsimp only
  split
  · exact Runs.pure fun _ _ => EffectIs.unsupported
  rename_i small
  refine .bind (lit_runs _) fun _ amount _ hs => .bind (lit_runs _) fun _ zero _ hz =>
    .bind (node4_runs (v0.mono (by extends)) (v1.mono (by extends)) (by known) (by known))
      fun _ _ _ s0 =>
    .bind (node4_runs (v0.mono (by extends)) (v1.mono (by extends)) (by known) (by known))
      fun _ _ _ s1 =>
    .bind (node4_runs (s0.mono (by extends)) (by known) (a0.mono (by extends)) (a1.mono (by extends)))
      fun _ _ _ h0 =>
    .bind (node4_runs (s0.mono (by extends)) (s1.mono (by extends)) (a0.mono (by extends))
        (a1.mono (by extends)))
      fun _ _ _ h1 => .pure fun G' _ => .writes (.cons (.v (by known) ?_)
        (.cons (.v (by known) ?_) .nil)) .pc
  all_goals
    have amount : (pair (BitVec.ofNat 32 shift) 0).toNat % 64 = shift := by
      simp only [Simplify.toNat_pair, BitVec.toNat_ofNat]
      omega
  · refine (h0.mono (by extends)).congr fun lane => ?_
    simp only [Op.eval, List.map, LaneOp.eval, pair_half, WideOp.eval, amount, Fin.getElem_fin,
      Vector.getElem_ofFn]
    rfl
  · refine (h1.mono (by extends)).congr fun lane => ?_
    simp only [Op.eval, List.map, LaneOp.eval, pair_half, WideOp.eval, amount, Fin.getElem_fin,
      Vector.getElem_ofFn]
    rfl

theorem isNaN_small {bits : Word} (small : bits.extractLsb' 23 8 = 0) : F32.isNaN bits = false := by
  unfold F32.isNaN F32.decode
  simp only [small]
  simp

/-- Flushing a denormal leaves a NaN a NaN and makes no other number one. -/
theorem flush_isNaN (bits : Word) : F32.isNaN (F32.flush bits) = F32.isNaN bits := by
  unfold F32.flush
  split
  · rename_i denormal
    have field : F32.exponent bits = 0 := by
      unfold F32.isDenormal at denormal
      simp only [Bool.and_eq_true, beq_iff_eq] at denormal
      exact denormal.1
    rw [isNaN_small (BitVec.eq_of_toNat_eq field), isNaN_small]
    rw [BitVec.extractLsb'_and]
    simp
  · rfl

theorem flushCompare_effect (op : VCmp) (dst : SReg) (a b : SignSrc) (next : Nat) :
    EffectSound env r G (.flushCompare op dst a b) next := by
  unfold EffectSound effect
  dsimp only
  split
  · exact .pure fun _ _ => .unsupported
  rename_i plain
  obtain ⟨sourceA, absA, negA⟩ := a
  obtain ⟨sourceB, absB, negB⟩ := b
  simp only [not_or, ne_eq, Bool.not_eq_true, Decidable.not_not] at plain
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := plain
  refine .bind active_runs fun _ mask _ hm => .bind (vsrc_runs sourceA) fun _ x _ ha =>
    .bind (vsrc_runs sourceB) fun _ y _ hb => .bind (vcmpNode_runs .unordF32 (by known) (by known))
    fun _ holds _ hg => .bind (writeActiveMask_runs (by known) hg) fun _ _ _ h =>
    .pure fun _ le => ?_
  have same : (Instr.flushCompare .unordF32 dst ⟨sourceA, false, false⟩ ⟨sourceB, false, false⟩).effect
      r next = (Instr.vcmp .unordF32 dst sourceA sourceB).effect r next := by
    simp only [Instr.effect, Regs.signSrc, VCmp.eval, flush_isNaN]
    rfl
  rw [same]
  exact .writes (h.imp fun _ _ w => w.mono le) .pc

theorem flush_effect (target : Target) (op : FlushOp) (dst : VReg) (a b c : FSrc) (next : Nat) :
    EffectSound env r G (.flush target op dst a b c) next := by
  refine .bind active_runs fun _ mask _ hm => .bind (fsrc_runs _ _) fun _ _ _ ha =>
    .bind (fsrc_runs _ _) fun _ _ _ hb => .bind (fsrc_runs _ _) fun _ _ _ hc =>
    .bind (node3_runs (by known) (by known) (by known)) fun _ _ _ hv => .pure fun G' _ =>
    .writes (.cons (.v (by known) ?_) .nil) .pc
  exact (hv.mono (by extends)).congr fun _ => by simp [Op.eval, LaneOp.eval]

theorem flushPacked_effect (target : Target) (op : FlushPk) (dst : VReg) (a b c : PkSrc) (next : Nat) :
    EffectSound env r G (.flushPacked target op dst a b c) next := by
  refine .bind active_runs fun _ mask _ hm => .bind (fsrc_runs _ _) fun _ _ _ a0 =>
    .bind (fsrc_runs _ _) fun _ _ _ b0 => .bind (fsrc_runs _ _) fun _ _ _ c0 =>
    .bind (fsrc_runs _ _) fun _ _ _ a1 => .bind (fsrc_runs _ _) fun _ _ _ b1 =>
    .bind (fsrc_runs _ _) fun _ _ _ c1 => .bind (node3_runs (by known) (by known) (by known))
    fun _ low _ h0 => .bind (node3_runs (by known) (by known) (by known)) fun _ high _ h1 =>
    .pure fun G' _ => .writes (.cons (.v (by known) ?_) (.cons (.v (by known) ?_) .nil)) .pc
  · exact (h0.mono (by extends)).congr fun _ => by
      rcases op with (_ | _) | _ <;> simp [Op.eval, LaneOp.eval, flushPkOp, FlushPk.eval]
  · exact (h1.mono (by extends)).congr fun _ => by
      rcases op with (_ | _) | _ <;> simp [Op.eval, LaneOp.eval, flushPkOp, FlushPk.eval]

theorem flushScale_effect (target : Target) (dst : VReg) (mask : SReg) (value denominator numerator : VSrc)
    (next : Nat) : EffectSound env r G (.flushScale target dst mask value denominator numerator) next := by
  refine .bind active_runs fun _ enabled _ hm => .bind (vsrc_runs value) fun _ _ _ ha =>
    .bind (vsrc_runs denominator) fun _ _ _ hb => .bind (vsrc_runs numerator) fun _ _ _ hc =>
    .bind (node3_runs (by known) (by known) (by known)) fun _ scaled _ h0 =>
    .bind (node3_runs (by known) (by known) (by known)) fun _ changed _ h1 =>
    .bind (writeActiveMask_runs (value := fun lane => (flushScaleValue target (r.vsrc lane value)
      (r.vsrc lane denominator) (r.vsrc lane numerator)).2) (by known) (h1.congr fun _ => rfl))
    fun _ _ _ h2 => .pure fun G' le =>
    .writes (.cons (.v (by known) ?_) (h2.imp fun _ _ w => w.mono le)) .pc
  exact (h0.mono (by extends)).congr fun _ => by simp [Op.eval, LaneOp.eval, flushScaleValue]

theorem flushFmas_effect (target : Target) (dst : VReg) (a b c : VSrc) (next : Nat) :
    EffectSound env r G (.flushFmas target dst a b c) next := by
  refine .bind active_runs fun _ mask _ hm => .bind (vsrc_runs a) fun _ _ _ ha =>
    .bind (vsrc_runs b) fun _ _ _ hb => .bind (vsrc_runs c) fun _ _ _ hc =>
    .bind (readS_runs _) fun _ low _ h0 => .bind (readS_runs _) fun _ high _ h1 =>
    .bind (node2_runs (by known) (by known)) fun _ scale _ hs =>
    .bind (node4_runs hs (by known) (by known) (by known)) fun _ value _ hv => .pure fun G' _ =>
    .writes (.cons (.v (by known) ?_) .nil) .pc
  refine (hv.mono (by extends)).congr fun lane => ?_
  simp only [Op.eval, List.map, LaneOp.eval, Simplify.flag_ne_zero, Simplify.maskOf_get]
  simp [flushFmasValue, Regs.mask, Regs.pair, pair]

theorem lane_other (lane : Fin 64) :
    Fin.ofNat 64 ((BitVec.ofNat 32 lane.val ^^^ 16 : Word)).toNat = Fin.ofNat 64 (lane.val ^^^ 16) := by
  revert lane; decide

theorem lane_position (lane : Fin 64) :
    (BitVec.ofNat 32 lane.val &&& 31 : Word).slt 16 = decide (lane.val % 32 < 16) := by
  revert lane; decide

theorem permlane16Swap_effect (a : VReg) (b : VReg) (next : Nat) :
    EffectSound env r G (.permlane16Swap a b) next := by
  unfold EffectSound effect
  dsimp only
  split
  · exact .pure fun _ _ => .unsupported
  rename_i differ
  refine .bind active_runs fun _ mask _ hm => .bind execMask_runs fun _ _ _ h => ?_
  obtain ⟨low, high⟩ := h
  refine .bind (readV_runs _) fun _ _ _ ha => .bind (readV_runs _) fun _ _ _ hb =>
    .bind (node_runs .nil) fun _ _ _ here => .bind (lit_runs _) fun _ _ _ row =>
    .bind (node2_runs (by known) row) fun _ _ _ other =>
    .bind (node2_runs other (by known)) fun _ _ _ ma =>
    .bind (node2_runs (by known) (by known)) fun _ _ _ mb =>
    .bind (lit_runs _) fun _ _ _ rows =>
    .bind (node2_runs (by known) rows) fun _ _ _ position =>
    .bind (node2_runs position (by known)) fun _ _ _ lower =>
    .bind (node3_runs lower (by known) (by known)) fun _ _ _ newA =>
    .bind (node3_runs (by known) (by known) (by known)) fun _ _ _ newB => .pure fun G' _ => ?_
  have exec : ExecIs env r G' _ _ := ⟨low.mono (by extends), high.mono (by extends)⟩
  refine .regs (concrete := [
      .v a r.exec (Vector.ofFn fun lane => if lane.val % 32 < 16 then
        (r.vgpr b)[Fin.ofNat 64 (lane.val ^^^ 16)] else (r.vgpr a)[lane]),
      .v b r.exec (Vector.ofFn fun lane => if lane.val % 32 < 16 then (r.vgpr b)[lane] else
        (r.vgpr a)[Fin.ofNat 64 (lane.val ^^^ 16)])])
    (.cons (.v (by known) ((newA.mono (by extends)).congr fun lane => ?_))
      (.cons (.v (by known) ((newB.mono (by extends)).congr fun lane => ?_)) .nil)) .pc ?_ ?_
  · simp only [Op.eval, List.map, LaneOp.eval, BinOp.eval, lane_other, lane_position, select_flag]
    simp
  · simp only [Op.eval, List.map, LaneOp.eval, BinOp.eval, lane_other, lane_position, select_flag]
    simp
  · simp [ChecksIn, Check.ids, exec.low.bound, exec.high.bound]
  · intro holds
    have full := exec.full (holds _ (List.mem_singleton_self _))
    simp only [Instr.effect]
    rw [ite_eq_left ⟨full, differ⟩]

theorem setMode_effect (offset width value : Nat) (resolved : Bool) (next : Nat) :
    EffectSound env r G (.setMode offset width value resolved) next := by
  cases resolved
  · exact .pure fun _ _ => .unsupported
  · exact .pure fun _ _ => .writes .nil .pc

theorem sdwa_effect (op : VOp2) (dst : VReg) (a b : SubSrc) (place : Select) (next : Nat) :
    EffectSound env r G (.sdwa op dst a b place) next := by
  refine .bind active_runs fun _ mask _ hm => .bind (vsrc_runs _) fun _ _ _ ha =>
    .bind (vsrc_runs _) fun _ _ _ hb => .bind (node2_runs (by known) (by known)) fun _ value _ hv =>
    .pure fun G' _ => .writes (.cons (.v (by known) ?_) .nil) .pc
  exact (hv.mono (by extends)).congr fun _ => by simp [Op.eval, LaneOp.eval, Regs.sub]

theorem packFp8_effect (target : Target) (clamp upper : Bool) (dst a b : VReg) (scale : Option VSrc)
    (next : Nat) : EffectSound env r G (.packFp8 target clamp upper dst a b scale) next := by
  refine .bind active_runs fun _ mask _ hm => .bind (readV_runs _) fun _ _ _ old =>
    .bind (readV_runs _) fun _ _ _ ha => .bind (readV_runs _) fun _ _ _ hb => ?_
  cases scale with
  | none =>
    refine .bind (node3_runs (old.mono (by extends)) (ha.mono (by extends)) hb) fun _ value _ hv =>
      .pure fun G' _ => .writes (.cons (.v (by known) ?_) .nil) .pc
    exact (hv.mono (by extends)).congr fun _ => by simp [Op.eval, LaneOp.eval, packFp8Value]
  | some scale =>
    refine .bind (vsrc_runs _) fun _ _ _ hs => .bind (node4_runs (old.mono (by extends))
      (ha.mono (by extends)) (hb.mono (by extends)) hs) fun _ value _ hv =>
      .pure fun G' _ => .writes (.cons (.v (by known) ?_) .nil) .pc
    exact (hv.mono (by extends)).congr fun _ => by simp [Op.eval, LaneOp.eval, packFp8Value]

/-- The symbolic effect of every instruction describes its effect. -/
theorem effect_sound (instr : Instr) (next : Nat) :
    Runs env r G (effect instr next) fun G' e => EffectIs env G' e (instr.effect r next) := by
  cases instr with
  | nop states => exact nop_effect _ next
  | cacheControl => exact .pure fun _ _ => .unsupported
  | branch offset => exact branch_effect _ next
  | endpgm => exact endpgm_effect next
  | barrier => exact barrier_effect next
  | waitcnt vm lgkm => exact waitcnt_effect _ _ next
  | waitLgkm count => exact waitLgkm_effect _ next
  | waitBoth vm lgkm => exact .pure fun _ _ => .wait
  | sop1 op dst a => exact sop1_effect _ _ _ next
  | saddCarry subtract dst a b => exact saddCarry_effect _ _ _ _ next
  | sshift64 op dst value amount => exact sshift64_effect _ _ _ _ next
  | movDppRows rows dst src select => exact movDppRows_effect _ _ _ _ next
  | saveexec
  | cvtSdwa | vcmpSdwa | cndmaskSign | movDppKeep | fop2Dpp | fmaMix | indexOn
  | movIndexed | sloadOffset | dsPermute
  | cndmaskSdwa | vcmp64 | vcmpSign | madConst | f64 | f64Scale | f64Fmas
  | cvtF32F64 | cvtF64F32 | vcmpLtF64 | ldsLoad | matrixScaled | unpackFp8
  | wideAtomic | f64Ldexp | cvtIntF64 | cvtF64Int | vcmpF64 | f16 | pkF16 | packBf8 =>
    exact .pure fun _ _ => .unsupported
  | setMode offset width value resolved => exact setMode_effect _ _ _ _ next
  | sdwa op dst a b place => exact sdwa_effect _ _ _ _ _ next
  | packFp8 target clamp upper dst a b scale => exact packFp8_effect _ _ _ _ _ _ _ next
  | cbranch cond offset => exact cbranch_effect _ _ next
  | smov dst src => exact smov_effect _ _ next
  | smov64 dst src => exact smov64_effect _ _ next
  | sop2 op dst a b => exact sop2_effect _ _ _ _ next
  | sand64 dst a b => exact sand64_effect _ _ _ next
  | sop64 op dst a b => exact sop64_effect _ _ _ _ next
  | scselect64 dst a b => exact scselect64_effect _ _ _ next
  | scselect32 dst a b => exact scselect32_effect _ _ _ next
  | scmpEqU32 a b => exact scmpEqU32_effect _ _ next
  | scmp op a b => exact scmp_effect _ _ _ next
  | sload count dst base offset => exact sload_effect _ _ _ _ next
  | readfirstlane dst src => exact readfirstlane_effect _ _ next
  | readlane dst src lane => exact readlane_effect _ _ _ next
  | writelane dst src lane => exact writelane_effect _ _ _ next
  | vop1 op dst a => exact vop1_effect _ _ _ next
  | vop2 op dst a b => exact vop2_effect _ _ _ _ next
  | vop3 op dst a b c => exact vop3_effect _ _ _ _ _ next
  | fop2 target op dst a b => exact fop2_effect _ _ _ _ _ next
  | fop3 target op dst a b c => exact fop3_effect _ _ _ _ _ _ next
  | fop1 target op dst a => exact fop1_effect _ _ _ _ next
  | fclamp2 target op dst a b => exact fclamp2_effect _ _ _ _ _ next
  | fclamp3 target op dst a b c => exact fclamp3_effect _ _ _ _ _ _ next
  | approx target op dst a => exact approx_effect _ _ _ _ next
  | divScale target dst mask value denominator numerator => exact divScale_effect _ _ _ _ _ _ next
  | divFmas target dst a b c => exact divFmas_effect _ _ _ _ _ next
  | divFixup target dst value denominator numerator => exact divFixup_effect _ _ _ _ _ next
  | madU64 dst carry a b c => exact madU64_effect _ _ _ _ _ next
  | vcmpGtI32 dst a b => exact vcmpGtI32_effect _ _ _ next
  | vcmp op dst a b => exact vcmp_effect _ _ _ _ next
  | vcndmask dst a b mask => exact vcndmask_effect _ _ _ _ next
  | movDpp dst src select => exact movDpp_effect _ _ _ next
  | addDpp target dst a b select => exact addDpp_effect _ _ _ _ _ next
  | pk2 target op dst a b => exact pk2_effect _ _ _ _ _ next
  | pkSel2 target op dst a b => exact pkSel2_effect _ _ _ _ _ next
  | pkFma target dst a b c => exact pkFma_effect _ _ _ _ _ next
  | pkSelFma target dst a b c => exact pkSelFma_effect _ _ _ _ _ next
  | pkMov dst low high => exact pkMov_effect _ _ _ next
  | permlane32Swap a b => exact permlane32Swap_effect _ _ next
  | permlane16Swap a b => exact permlane16Swap_effect _ _ next
  | flushCompare op dst a b => exact flushCompare_effect _ _ _ _ next
  | flush target op dst a b c => exact flush_effect _ _ _ _ _ _ next
  | flushPacked target op dst a b c => exact flushPacked_effect _ _ _ _ _ _ next
  | flushScale target dst mask value denominator numerator => exact flushScale_effect _ _ _ _ _ _ next
  | flushFmas target dst a b c => exact flushFmas_effect _ _ _ _ _ next
  | mfma target shape dst a b c => exact mfma_effect _ _ _ _ _ _ next
  | matrix target form dst a b c => exact matrix_effect _ _ _ _ _ _ next
  | bufferLoad count dst addr resource offset => exact bufferLoad_effect _ _ _ _ _ next
  | bufferStore src addr resource offset => exact bufferStore_effect _ _ _ _ next
  | bufferStores count src addr resource offset => exact bufferStores_effect _ _ _ _ _ next
  | dsWrite64 addr data offset => exact dsWrite64_effect _ _ _ next
  | dsRead32 dst addr offset => exact dsRead32_effect _ _ _ next
  | dsRead align dst addr offsets => exact dsRead_effect _ _ _ _ next
  | dsWrite align addr words => exact dsWrite_effect _ _ _ next
  | dsReadTr16 target dst addr offset => exact dsReadTr16_effect _ _ _ _ next
  | dsReadTr8 target dst addr offset => exact dsReadTr8_effect _ _ _ _ next
  | dsBpermute dst addr src offset => exact dsBpermute_effect _ _ _ _ next
  | scratchLoad count dst slot => exact scratchLoad_effect _ _ _ next
  | scratchStore count src slot => exact scratchStore_effect _ _ _ next
  | trap id => exact .pure fun _ _ => .unsupported
  | smovSharedBase target dst => exact smovSharedBase_effect _ _ next
  | snot64 dst src => exact snot64_effect _ _ next
  | sff1 dst src => exact sff1_effect _ _ next
  | mbcnt upper dst a b => exact mbcnt_effect _ _ _ _ next
  | addCarry subtract dst carryOut a b carryIn => exact addCarry_effect _ _ _ _ _ _ next
  | shift64 op dst amount value => exact shift64_effect _ _ _ _ next
  | scmp64 equal a b => exact scmp64_effect _ _ _ next
  | vmov64 dst src => exact vmov64_effect _ _ next
  | lshlAdd64 dst value shift addend => exact lshlAdd64_effect _ _ _ _ next
  | madI64 dst carry a b c => exact madI64_effect _ _ _ _ _ next
  | load count dst address => exact load_effect _ _ _ next
  | store count src address => exact store_effect _ _ _ next
  | narrowLoad form dst address => exact narrowLoad_effect _ _ _ next
  | narrowStore short upper src address => exact narrowStore_effect _ _ _ _ next
  | atomic op result address data compare => exact atomic_effect _ _ _ _ _ next

end Effects

end AMDGPU.Symbolic
