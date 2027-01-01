import AMDGPU.Semantics.Atomic
import AMDGPU.Semantics.Machine
import AMDGPU.Semantics.MemoryBytes

/-! Register writes to different registers commute, and an effect only depends on the registers
its instruction names. -/

namespace AMDGPU

namespace RegWrite

def Clash : RegWrite → RegWrite → Prop
  | .s a _, .s b _ => a = b
  | .v a _ _, .v b _ _ => a = b
  | .scc _, .scc _ => True
  | _, _ => False

end RegWrite

namespace Regs

theorem set_comm (r : Regs) (a b : RegWrite) (h : ¬a.Clash b) :
    (r.set a).set b = (r.set b).set a := by
  cases a <;> cases b <;> simp_all [RegWrite.Clash, set, Function.update_of_ne]
  · exact Function.update_comm h _ _ _
  · rw [Function.update_of_ne (Ne.symm h)]
    exact Function.update_comm h _ _ _

theorem setAll_append (r : Regs) (a b : List RegWrite) :
    r.setAll (a ++ b) = (r.setAll a).setAll b := List.foldl_append

theorem setAll_set_comm (r : Regs) (a : RegWrite) (b : List RegWrite)
    (h : ∀ y ∈ b, ¬a.Clash y) : (r.set a).setAll b = (r.setAll b).set a := by
  induction b generalizing r with
  | nil => rfl
  | cons y b ih =>
    simp only [setAll, List.foldl_cons] at *
    rw [set_comm _ _ _ (h y (by simp)), ih _ fun z hz => h z (by simp [hz])]

theorem setAll_comm (r : Regs) (a b : List RegWrite) (h : ∀ x ∈ a, ∀ y ∈ b, ¬x.Clash y) :
    (r.setAll a).setAll b = (r.setAll b).setAll a := by
  induction a generalizing r with
  | nil => rfl
  | cons x a ih =>
    show ((r.set x).setAll a).setAll b = ((r.setAll b).set x).setAll a
    rw [ih _ fun z hz => h z (by simp [hz]), setAll_set_comm _ _ _ (h x (by simp))]

theorem setAll_sgpr (r : Regs) (writes : List RegWrite) (index : SReg)
    (h : ∀ value, .s index value ∉ writes) : (r.setAll writes).sgpr index = r.sgpr index := by
  induction writes generalizing r with
  | nil => rfl
  | cons x writes ih =>
    show ((r.set x).setAll writes).sgpr index = _
    rw [ih _ fun v hv => h v (by simp [hv])]
    cases x with
    | s dst value =>
      have : index ≠ dst := by rintro rfl; exact h value (by simp)
      simp [set, Function.update_of_ne this]
    | _ => rfl

theorem setAll_vgpr (r : Regs) (writes : List RegWrite) (index : VReg)
    (h : ∀ mask value, .v index mask value ∉ writes) :
    (r.setAll writes).vgpr index = r.vgpr index := by
  induction writes generalizing r with
  | nil => rfl
  | cons x writes ih =>
    show ((r.set x).setAll writes).vgpr index = _
    rw [ih _ fun m v hv => h m v (by simp [hv])]
    cases x with
    | v dst mask value =>
      have : index ≠ dst := by rintro rfl; exact h mask value (by simp)
      simp [set, Function.update_of_ne this]
    | _ => rfl

theorem setAll_scc (r : Regs) (writes : List RegWrite) (h : ∀ value, .scc value ∉ writes) :
    (r.setAll writes).scc = r.scc := by
  induction writes generalizing r with
  | nil => rfl
  | cons x writes ih =>
    show ((r.set x).setAll writes).scc = _
    rw [ih _ fun v hv => h v (by simp [hv])]
    cases x with
    | scc value => exact absurd (by simp) (h value)
    | _ => rfl

end Regs

/-- Registers a write touches are among those the instruction names. -/
def RegWrite.Within (instr : Instr) : RegWrite → Prop
  | .s dst _ => dst ∈ instr.sregs
  | .v dst _ _ => dst ∈ instr.vregs
  | .scc _ => True

theorem Regs.carry_congr {a b : Regs} {carryIn : Option SReg}
    (h : ∀ i ∈ Instr.carryRegs carryIn, a.sgpr i = b.sgpr i) : a.carry carryIn = b.carry carryIn := by
  cases carryIn with
  | none => simp only [Regs.carry, Option.any_none, funext_iff, implies_true]
  | some mask =>
    have low := h mask (by simp [Instr.carryRegs])
    have high := h (mask + 1) (by simp [Instr.carryRegs])
    funext lane
    show a.mask mask lane = b.mask mask lane
    unfold Regs.mask Regs.pair
    rw [low, high]

theorem Regs.locate_congr {a b : Regs} {address : Address}
    (hv : ∀ i ∈ Instr.addressRegs address, a.vgpr i = b.vgpr i)
    (hs : ∀ i ∈ Instr.addressScalars address, a.sgpr i = b.sgpr i) (exec : a.exec = b.exec) :
    a.locate address = b.locate address := by
  cases address with
  | bufferBase target addr resource base offset =>
    have scalar : a.ssrc base = b.ssrc base := by
      cases base with
      | reg index => exact hs index (by simp [Instr.addressScalars, Instr.ssrcRegs])
      | lit => rfl
    simp only [Instr.addressRegs, Instr.addressScalars, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq, or_imp, forall_and] at hv hs
    simp only [Regs.locate, Regs.buffer?, hv, hs, scalar]
  | _ =>
    simp only [Instr.addressRegs, Instr.addressScalars, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at hv hs
    simp only [Regs.locate, Regs.buffer?, Regs.pair, hv, hs, exec]

set_option maxHeartbeats 800000 in
/-- An instruction acts by what it reads. -/
theorem Instr.effect_congr_reads (instr : Instr) (a b : Regs) (next : Nat)
    (hs : ∀ i ∈ instr.sregs, a.sgpr i = b.sgpr i) (vw : ∀ i ∈ instr.vreads, a.vgpr i = b.vgpr i)
    (hc : a.scc = b.scc) : instr.effect a next = instr.effect b next := by
  have ssrc : ∀ s : SSrc, (∀ i ∈ ssrcRegs s, a.sgpr i = b.sgpr i) → a.ssrc s = b.ssrc s := by
    rintro (i | v) h
    · exact h i (by simp [ssrcRegs])
    · rfl
  have ssrc64 : ∀ s : SSrc64, (∀ i ∈ ssrc64Regs s, a.sgpr i = b.sgpr i) → a.ssrc64 s = b.ssrc64 s := by
    rintro (i | v) h
    · simp only [Regs.ssrc64, Regs.pair, h i (by simp [ssrc64Regs]), h (i + 1) (by simp [ssrc64Regs])]
    · rfl
  have vsrc : ∀ (s : VSrc) (lane : Fin 64), (∀ i ∈ srcRegs s, a.vgpr i = b.vgpr i) →
      (∀ i ∈ scalarRegs s, a.sgpr i = b.sgpr i) → a.vsrc lane s = b.vsrc lane s := by
    rintro (i | s) lane h h'
    · simp only [Regs.vsrc, h i (by simp [srcRegs])]
    · refine ssrc s ?_
      cases s with
      | reg i => exact fun j hj => h' j (by simpa [ssrcRegs, scalarRegs] using hj)
      | lit => simp [ssrcRegs]
  have exec : (∀ i ∈ [execReg, execReg + 1], a.sgpr i = b.sgpr i) → a.exec = b.exec := by
    intro h
    simp only [Regs.exec, Regs.pair, h execReg (by simp), h (execReg + 1) (by simp)]
  have buffer : ∀ i, (∀ j ∈ [i, i + 1, i + 2, i + 3], a.sgpr j = b.sgpr j) →
      a.buffer? i = b.buffer? i := by
    intro i h
    simp only [Regs.buffer?, h i (by simp), h (i + 1) (by simp), h (i + 2) (by simp),
      h (i + 3) (by simp)]
  have vsrc64 : ∀ (s : VSrc64) (lane : Fin 64), (∀ i ∈ srcRegs64 s, a.vgpr i = b.vgpr i) →
      (∀ i ∈ scalarRegs64 s, a.sgpr i = b.sgpr i) → a.vsrc64 lane s = b.vsrc64 lane s := by
    rintro (i | s) lane h h'
    · simp only [Regs.vsrc64, h i (by simp [srcRegs64]), h (i + 1) (by simp [srcRegs64])]
    · exact ssrc64 s h'
  have fsrc64 : ∀ (f : FSrc64) (lane : Fin 64), (∀ i ∈ srcRegs64 f.source, a.vgpr i = b.vgpr i) →
      (∀ i ∈ scalarRegs64 f.source, a.sgpr i = b.sgpr i) → a.fsrc64 lane f = b.fsrc64 lane f := by
    intro f lane h h'
    simp only [Regs.fsrc64, vsrc64 f.source lane h h']
  have fsrc : ∀ (target : Target) (f : FSrc) (lane : Fin 64), (∀ i ∈ srcRegs f.source, a.vgpr i = b.vgpr i) →
      (∀ i ∈ scalarRegs f.source, a.sgpr i = b.sgpr i) → a.fsrc target lane f = b.fsrc target lane f := by
    intro target f lane h h'
    simp only [Regs.fsrc, vsrc f.source lane h h']
  have block : ∀ first count, (∀ i ∈ Instr.block first count, a.vgpr i = b.vgpr i) →
      a.block first count = b.block first count := by
    intro first count h
    funext index
    simp only [Regs.block]
    split
    · exact h _ (List.mem_map.mpr ⟨index, List.mem_range.mpr ‹_›, rfl⟩)
    · rfl
  have so : ∀ i ∈ instr.soperands, a.sgpr i = b.sgpr i :=
    fun i hi => hs i (List.mem_append_right _ (List.mem_append_left _ hi))
  have sm : ∀ i ∈ instr.smasks, a.sgpr i = b.sgpr i :=
    fun i hi => hs i (List.mem_append_right _ (List.mem_append_right _ hi))
  clear hs
  have full : (∀ i ∈ [execReg, execReg + 1], a.sgpr i = b.sgpr i) → a.full = b.full := by
    intro h
    simp only [Regs.full, Regs.pair, h execReg (by simp), h (execReg + 1) (by simp)]
  cases instr
  case cbranch cond offset =>
    have : cond.eval a = cond.eval b := by
      cases cond <;> simp_all [Cond.eval, Regs.pair]
    simp only [Instr.effect, this]
  case mfma target shape dst x y c =>
    simp only [vreads, List.mem_append] at vw
    simp only [Instr.effect, full sm, block x _ fun i hi => vw i (.inl (.inl hi)),
      block y _ fun i hi => vw i (.inl (.inr hi))]
    cases c with
    | inl first => simp only [block first _ fun i hi => vw i (.inr hi)]
    | inr => rfl
  case matrix target form dst x y c =>
    simp only [vreads, List.mem_append] at vw
    simp only [Instr.effect, full sm, block x _ fun i hi => vw i (.inl (.inl hi)),
      block y _ fun i hi => vw i (.inl (.inr hi))]
    cases c with
    | inl first => simp only [block first _ fun i hi => vw i (.inr hi)]
    | inr => rfl
  case matrixScaled target form dst x y c scaleA scaleB =>
    simp only [vreads, List.mem_cons, List.mem_append] at vw
    simp only [Instr.effect, full sm, vw scaleA.1 (.inl rfl), vw scaleB.1 (.inr (.inl rfl)),
      block x _ fun i hi => vw i (.inr (.inr (.inl (.inl hi)))),
      block y _ fun i hi => vw i (.inr (.inr (.inl (.inr hi))))]
    cases c with
    | inl first => simp only [block first _ fun i hi => vw i (.inr (.inr (.inr hi)))]
    | inr => rfl
  case packFp8 target clamp upper dst x y scale =>
    simp only [vreads, List.mem_cons] at vw
    have same : ∀ lane, scale.map (a.vsrc lane) = scale.map (b.vsrc lane) := by
      intro lane
      cases scale with
      | none => rfl
      | some source => exact congrArg some (vsrc source lane (fun i hi => vw i (.inr (.inr (.inr hi)))) so)
    simp only [Instr.effect, vw dst (.inl rfl), vw x (.inr (.inl rfl)), vw y (.inr (.inr (.inl rfl))), same, exec sm]
  case unpackFp8 target upper dst src scale =>
    simp only [vreads, List.mem_cons] at vw
    have same : ∀ lane, scale.map (a.vsrc lane) = scale.map (b.vsrc lane) := by
      intro lane
      cases scale with
      | none => rfl
      | some source => exact congrArg some (vsrc source lane (fun i hi => vw i (.inr hi)) so)
    simp only [Instr.effect, vw src (.inl rfl), same, exec sm]
  case bufferStores count src addr resource offset =>
    simp only [vreads, List.mem_cons] at vw
    simp only [Instr.effect, vw addr (.inl rfl), block src count fun i hi => vw i (.inr hi),
      buffer resource so, exec sm]
  case scratchLoad count dst slot => simp only [Instr.effect, block _ _ vw, exec sm]
  case scratchStore count src slot => simp only [Instr.effect, block _ _ vw, exec sm]
  case dsWrite align addr words =>
    simp only [vreads, List.mem_cons] at vw
    have data : ∀ lane : Fin 64, (words.map fun word =>
        ((b.vgpr addr)[lane].toNat + word.2, (a.vgpr word.1)[lane])) =
        words.map fun word => ((b.vgpr addr)[lane].toNat + word.2, (b.vgpr word.1)[lane]) :=
      fun lane => List.map_congr_left fun word member => by
        rw [vw word.1 (.inr (List.mem_map.mpr ⟨word, member, rfl⟩))]
    simp only [Instr.effect, vw addr (.inl rfl), exec sm, data]
  case vcndmask dst x y mask =>
    have pair : a.pair mask = b.pair mask := by
      simp only [Regs.pair, sm mask (by simp), sm (mask + 1) (by simp)]
    simp only [soperands, vreads, List.mem_append] at so vw
    simp only [Instr.effect, pair, exec fun i hi => sm i (by simp_all),
      vsrc x _ (fun i hi => vw i (.inl hi)) fun i hi => so i (.inl hi),
      vsrc y _ (fun i hi => vw i (.inr hi)) fun i hi => so i (.inr hi)]
  case movDpp dst src select =>
    have fetch : a.fetch select src = b.fetch select src := by
      funext lane
      simp only [Regs.fetch, exec sm, vw src (by simp)]
    simp only [Instr.effect, exec sm, fetch]
  case movDppRows rows dst src select =>
    simp only [Instr.effect, Regs.fetch, exec sm, vw src (by simp), vw dst (by simp)]
  case addDpp target dst x y select =>
    simp only [Instr.effect, Regs.fetch, exec sm, vw x (by simp), vw y (by simp)]
  case vcmpSign op dst x y =>
    simp only [soperands, vreads, List.mem_append] at so vw
    simp only [Instr.effect, Regs.signSrc, exec sm,
      vsrc x.source _ (fun i hi => vw i (.inl hi)) fun i hi => so i (.inl hi),
      vsrc y.source _ (fun i hi => vw i (.inr hi)) fun i hi => so i (.inr hi)]
  case f64 target op dst x y z =>
    simp only [soperands, vreads, List.mem_append] at so vw
    simp only [Instr.effect, exec sm,
      fsrc64 x _ (fun i hi => vw i (.inl (.inl hi))) fun i hi => so i (.inl (.inl hi)),
      fsrc64 y _ (fun i hi => vw i (.inl (.inr hi))) fun i hi => so i (.inl (.inr hi)),
      fsrc64 z _ (fun i hi => vw i (.inr hi)) fun i hi => so i (.inr hi)]
  case f64Scale target dst mask x y z =>
    simp only [soperands, vreads, List.mem_append] at so vw
    simp only [Instr.effect, exec sm,
      fsrc64 x _ (fun i hi => vw i (.inl (.inl hi))) fun i hi => so i (.inl (.inl hi)),
      fsrc64 y _ (fun i hi => vw i (.inl (.inr hi))) fun i hi => so i (.inl (.inr hi)),
      fsrc64 z _ (fun i hi => vw i (.inr hi)) fun i hi => so i (.inr hi)]
  case f64Fmas target dst x y z =>
    simp only [soperands, vreads, List.mem_append] at so vw
    simp only [Instr.effect, Regs.mask, Regs.pair, sm vccReg (by simp), sm (vccReg + 1) (by simp),
      exec fun i hi => sm i (by simp_all),
      fsrc64 x _ (fun i hi => vw i (.inl (.inl hi))) fun i hi => so i (.inl (.inl hi)),
      fsrc64 y _ (fun i hi => vw i (.inl (.inr hi))) fun i hi => so i (.inl (.inr hi)),
      fsrc64 z _ (fun i hi => vw i (.inr hi)) fun i hi => so i (.inr hi)]
  case cvtF32F64 target dst x => simp only [Instr.effect, exec sm, fsrc64 x _ vw so]
  case vcmpLtF64 dst x y =>
    simp only [soperands, vreads, List.mem_append] at so vw
    simp only [Instr.effect, exec sm,
      fsrc64 x _ (fun i hi => vw i (.inl hi)) fun i hi => so i (.inl hi),
      fsrc64 y _ (fun i hi => vw i (.inr hi)) fun i hi => so i (.inr hi)]
  case f64Ldexp target dst x power =>
    simp only [soperands, vreads, List.mem_append] at so vw
    simp only [Instr.effect, exec sm,
      fsrc64 x _ (fun i hi => vw i (.inl hi)) fun i hi => so i (.inl hi),
      vsrc power _ (fun i hi => vw i (.inr hi)) fun i hi => so i (.inr hi)]
  case cvtIntF64 signed dst x => simp only [Instr.effect, exec sm, fsrc64 x _ vw so]
  case vcmpF64 accept dst x y =>
    simp only [soperands, vreads, List.mem_append] at so vw
    simp only [Instr.effect, exec sm,
      fsrc64 x _ (fun i hi => vw i (.inl hi)) fun i hi => so i (.inl hi),
      fsrc64 y _ (fun i hi => vw i (.inr hi)) fun i hi => so i (.inr hi)]
  case f16 target op upper dst x y z =>
    simp only [soperands, vreads, halfRegs, halfScalarRegs, List.flatMap_cons, List.flatMap_nil, List.mem_cons,
      List.mem_append] at so vw
    simp only [Instr.effect, Regs.half, exec sm, vw dst (.inl rfl),
      vsrc x.source _ (fun i hi => vw i (.inr (.inl hi))) fun i hi => so i (.inl hi),
      vsrc y.source _ (fun i hi => vw i (.inr (.inr (.inl hi)))) fun i hi => so i (.inr (.inl hi)),
      vsrc z.source _ (fun i hi => vw i (.inr (.inr (.inr (.inl hi))))) fun i hi => so i (.inr (.inr (.inl hi)))]
  case pkF16 target op dst x y z =>
    simp only [soperands, vreads, halfRegs, halfScalarRegs, List.flatMap_cons, List.flatMap_nil,
      List.mem_append] at so vw
    have same : ∀ operand ∈ [x.1, x.2, y.1, y.2, z.1, z.2], ∀ lane, a.half lane operand = b.half lane operand := by
      intro operand member lane
      simp only [Regs.half]
      rw [vsrc operand.source lane (fun i hi => vw i (by aesop)) fun i hi => so i (by aesop)]
    simp only [Instr.effect, exec sm, same _ (by simp : x.1 ∈ _), same x.2 (by simp), same y.1 (by simp),
      same y.2 (by simp), same z.1 (by simp), same z.2 (by simp)]
  case packBf8 target clamp upper dst x y =>
    simp only [Instr.effect, exec sm, vw dst (by simp), vw x (by simp), vw y (by simp)]
  case flushCompare op dst x y =>
    simp only [soperands, vreads, List.mem_append] at so vw
    simp only [Instr.effect, Regs.signSrc, exec sm,
      vsrc x.source _ (fun i hi => vw i (.inl hi)) fun i hi => so i (.inl hi),
      vsrc y.source _ (fun i hi => vw i (.inr hi)) fun i hi => so i (.inr hi)]
  case sdwa op dst x y place =>
    simp only [soperands, vreads, List.mem_append] at so vw
    simp only [Instr.effect, Regs.sub, exec sm,
      vsrc x.source _ (fun i hi => vw i (.inl hi)) fun i hi => so i (.inl hi),
      vsrc y.source _ (fun i hi => vw i (.inr hi)) fun i hi => so i (.inr hi)]
  case cndmaskSdwa dst x y mask =>
    have pair : a.pair mask = b.pair mask := by
      simp only [Regs.pair, sm mask (by simp), sm (mask + 1) (by simp)]
    simp only [soperands, vreads, List.mem_append] at so vw
    simp only [Instr.effect, pair, Regs.sub, exec fun i hi => sm i (by simp_all),
      vsrc x.source _ (fun i hi => vw i (.inl hi)) fun i hi => so i (.inl hi),
      vsrc y.source _ (fun i hi => vw i (.inr hi)) fun i hi => so i (.inr hi)]
  case saveexec op dst src =>
    simp only [soperands] at so
    simp only [Instr.effect, ssrc64 src so, Regs.pair, sm execReg (by simp), sm (execReg + 1) (by simp)]
  case movDppKeep dst src select =>
    have fetch : a.fetch select src = b.fetch select src := by
      funext lane
      simp only [Regs.fetch, exec sm, vw src (by simp)]
    have fetches : a.fetches select = b.fetches select := by
      funext lane
      simp only [Regs.fetches, exec sm]
    simp only [Instr.effect, exec sm, fetch, fetches, vw dst (by simp)]
  case fop2Dpp target flush keep op dst x y select =>
    have fetch : a.fetch select x = b.fetch select x := by
      funext lane
      simp only [Regs.fetch, exec sm, vw x (by simp)]
    have fetches : a.fetches select = b.fetches select := by
      funext lane
      simp only [Regs.fetches, exec sm]
    cases keep with
    | false => simp only [Instr.effect, exec sm, fetch, Bool.false_and, Bool.false_eq_true, ite_false, vw y (by simp)]
    | true => simp only [Instr.effect, exec sm, fetch, fetches, vw dst (by simp), vw y (by simp)]
  case cvtSdwa target op dst x =>
    simp only [Instr.effect, Regs.sub, exec sm, vsrc x.source _ vw so]
  case vcmpSdwa op dst x y =>
    simp only [soperands, vreads, List.mem_append] at so vw
    simp only [Instr.effect, Regs.sub, exec sm,
      vsrc x.source _ (fun i hi => vw i (.inl hi)) fun i hi => so i (.inl hi),
      vsrc y.source _ (fun i hi => vw i (.inr hi)) fun i hi => so i (.inr hi)]
  case cndmaskSign dst x y mask =>
    have pair : a.pair mask = b.pair mask := by
      simp only [Regs.pair, sm mask (by simp), sm (mask + 1) (by simp)]
    simp only [soperands, vreads, List.mem_append] at so vw
    simp only [Instr.effect, pair, Regs.signSrc, exec fun i hi => sm i (by simp_all),
      vsrc x.source _ (fun i hi => vw i (.inl hi)) fun i hi => so i (.inl hi),
      vsrc y.source _ (fun i hi => vw i (.inr hi)) fun i hi => so i (.inr hi)]
  case fmaMix target flushed dst x y z =>
    simp only [soperands, vreads, List.mem_append] at so vw
    simp only [Instr.effect, Regs.mixSrc, exec sm,
      vsrc x.source _ (fun i hi => vw i (.inl (.inl hi))) fun i hi => so i (.inl (.inl hi)),
      vsrc y.source _ (fun i hi => vw i (.inl (.inr hi))) fun i hi => so i (.inl (.inr hi)),
      vsrc z.source _ (fun i hi => vw i (.inr hi)) fun i hi => so i (.inr hi)]
  case indexOn src =>
    simp only [soperands, List.mem_cons, forall_eq_or_imp] at so
    simp only [Instr.effect, so.1, ssrc src so.2]
  case movIndexed limit dst src =>
    simp only [Instr.effect, so m0Reg (by simp), exec sm]
    split
    · rename_i inside
      have below : src + (b.sgpr m0Reg &&& 0xff).toNat < limit := inside.2
      have named := vw (src + (b.sgpr m0Reg &&& 0xff).toNat)
        (List.mem_map.mpr ⟨_, List.mem_range.mpr (Nat.lt_sub_of_add_lt (Nat.add_comm src _ ▸ below)), rfl⟩)
      simp only [named]
    · rfl
  case addCarry subtract dst carryOut x y carryIn =>
    simp only [soperands, vreads, smasks, List.mem_append] at so vw sm
    have carry := Regs.carry_congr fun i hi => sm i (.inl hi)
    simp only [Instr.effect, carry, exec fun i hi => sm i (.inr hi),
      vsrc x _ (fun i hi => vw i (.inl hi)) fun i hi => so i (.inl hi),
      vsrc y _ (fun i hi => vw i (.inr hi)) fun i hi => so i (.inr hi)]
  case load count dst address =>
    simp only [Instr.effect, Regs.locate_congr vw so (exec sm), exec sm]
  case store count src address =>
    simp only [vreads, List.mem_append] at vw
    simp only [Instr.effect, Regs.locate_congr (fun i hi => vw i (.inl hi)) so (exec sm), exec sm,
      block src count fun i hi => vw i (.inr hi)]
  case narrowLoad form dst address =>
    simp only [vreads, List.mem_append] at vw
    simp only [Instr.effect, Regs.locate_congr (fun i hi => vw i (.inl hi)) so (exec sm), exec sm]
    cases place : form.place with
    | word => rfl
    | half target upper => simp only [vw dst (.inr (by simp [keptRegs, place]))]
  case narrowStore short upper src address =>
    simp only [vreads, List.mem_cons] at vw
    simp only [Instr.effect, Regs.locate_congr (fun i hi => vw i (.inr hi)) so (exec sm), exec sm,
      vw src (.inl rfl)]
  case ldsLoad target count addr resource base =>
    simp only [soperands, List.mem_cons, forall_eq_or_imp] at so
    simp only [Instr.effect, Instr.transfer?, exec sm, so.1,
      Regs.locate_congr (address := .bufferBase target addr resource base 0) vw
        so.2 (exec sm)]
  case dsReadTr8 target dst addr offset =>
    simp only [Instr.effect, Instr.byteLoad?, full sm, vw addr (by simp [vreads])]
  case atomic op result address data compare =>
    simp only [vreads, List.mem_append] at vw
    have value : a.vgpr data = b.vgpr data :=
      vw data (.inr (by unfold atomicRegs; split <;> simp))
    simp only [Instr.effect, Regs.locate_congr (fun i hi => vw i (.inl hi)) so (exec sm), exec sm, value]
    by_cases swaps : op = .cmpswap
    · simp only [vw compare (.inr (by simp [atomicRegs, swaps]))]
    · simp only [swaps, ite_false]
  case wideAtomic op result address data compare =>
    simp only [vreads, List.mem_append] at vw
    have located := Regs.locate_congr (fun i hi => vw i (.inl hi)) so (exec sm)
    cases op with
    | cmpswap =>
      simp only [Instr.effect, located, exec sm, vw data (.inr (by simp [wideAtomicRegs])),
        vw (data + 1) (.inr (by simp [wideAtomicRegs])),
        vw compare (.inr (by simp [wideAtomicRegs])),
        vw (compare + 1) (.inr (by simp [wideAtomicRegs]))]
    | _ =>
      simp only [Instr.effect, located, exec sm, vw data (.inr (by simp [wideAtomicRegs])),
        vw (data + 1) (.inr (by simp [wideAtomicRegs]))]
  -- `smasks` lists `EXEC` alone, or after another mask.
  all_goals
    first
    | simp only [Instr.effect, exec sm, full sm]
    | simp only [Instr.effect, Regs.mask, Regs.pair, sm _ List.mem_cons_self,
        sm _ (List.mem_cons_of_mem _ List.mem_cons_self),
        exec fun i hi => sm i (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hi))]
    | simp only [Instr.effect]
  all_goals
    try simp (disch := first
      | (intro i hi; exact so i (by simp [hi, pkScalarRegs]))
      | (intro i hi; exact vw i (by simp [hi, pkRegs]))
      | exact so
      | simp) only [ssrc, ssrc64, vsrc, vsrc64, fsrc, buffer, hc]
  -- The remaining operands are plain registers.
  all_goals
    simp only [vreads, soperands, List.mem_cons, List.mem_append, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at vw so
    simp only [vw, so, Regs.pair]

theorem Instr.effect_congr (instr : Instr) (a b : Regs) (next : Nat)
    (hs : ∀ i ∈ instr.sregs, a.sgpr i = b.sgpr i) (hv : ∀ i ∈ instr.vregs, a.vgpr i = b.vgpr i)
    (hc : a.scc = b.scc) : instr.effect a next = instr.effect b next :=
  instr.effect_congr_reads a b next hs (fun i hi => hv i (List.mem_append_right _ hi)) hc

theorem Instr.effect_regs_within {instr : Instr} {r : Regs} {next pc : Nat} {writes}
    (h : instr.effect r next = .regs writes pc) : ∀ write ∈ writes, write.Within instr := by
  cases instr
  all_goals
    simp only [Instr.effect, writeS64, Location.issue] at h
    repeat' split at h
  all_goals
    first
    | simp only [reduceCtorEq] at h
    | (simp only [Effect.regs.injEq] at h
       obtain ⟨h, _⟩ := h
       subst h
       simp +contextual [RegWrite.Within, sregs, vregs, block])

/-- An atomic operation writes the destinations of its instruction, and no scalar register. -/
theorem Location.issue_atomic {location : Location} {atomic : Atomic} {queue op}
    (h : location.issue atomic.pending = .memory queue op) :
    (∀ i ∈ op.vregs, i ∈ atomic.destinations) ∧ op.sregs = [] := by
  unfold Location.issue at h
  split at h
  case h_2 => cases h
  cases h
  unfold Atomic.pending
  repeat' split
  all_goals simp [Pending.vregs, Pending.sregs]

theorem Instr.effect_memory_within {instr : Instr} {r : Regs} {next : Nat} {queue op}
    (h : instr.effect r next = .memory queue op) :
    (∀ i ∈ op.vregs, i ∈ instr.vregs) ∧ ∀ i ∈ op.sregs, i ∈ instr.sregs := by
  cases instr
  case atomic | wideAtomic =>
    simp only [Instr.effect] at h
    split at h
    · cases h
    obtain ⟨vector, scalar⟩ := Location.issue_atomic h
    refine ⟨fun i member => ?_, by simp [scalar]⟩
    have written := vector i member
    simp only [Atomic.destinations, List.mem_flatMap, Option.mem_toList, List.mem_cons,
      List.not_mem_nil, or_false] at written
    exact List.mem_append_left _ (by simpa [vwrites] using written)
  all_goals
    simp only [Instr.effect, Location.issue] at h
    repeat' split at h
  all_goals
    first
    | simp only [reduceCtorEq] at h
    | (simp only [Effect.memory.injEq] at h
       obtain ⟨_, h⟩ := h
       subst h
       first
       | (have := (byteLoad?_full ‹_›).2
          simp [Pending.vregs, Pending.sregs, sregs, vregs, this])
       | simp +contextual [Pending.vregs, Pending.sregs, sregs, vregs, block])

/-- The scratch memory that a store writes when it is issued belongs to its instruction. -/
theorem Instr.effect_memory_spills {instr : Instr} {r : Regs} {next : Nat} {queue op}
    (h : instr.effect r next = .memory queue op) : ∀ write ∈ op.spills, write.Within instr := by
  have none (other : op.spills = []) : ∀ write ∈ op.spills, write.Within instr := by simp [other]
  cases instr
  case scratchStore count src slot =>
    simp only [Instr.effect, Effect.memory.injEq] at h
    obtain ⟨-, rfl⟩ := h
    intro write member
    simp only [Pending.spills] at member
    split at member
    · obtain ⟨entry, inside, rfl⟩ := List.mem_map.mp member
      have := List.snd_lt_of_mem_zipIdx inside
      simp only [List.length_map, List.length_range] at this
      simp only [RegWrite.Within, vregs, vwrites, block, List.mem_append, List.mem_map, List.mem_range]
      exact .inl ⟨entry.2, this, rfl⟩
    · simp at member
  case scratchLoad count dst slot =>
    simp only [Instr.effect, Effect.memory.injEq] at h
    obtain ⟨-, rfl⟩ := h
    intro write member
    simp only [Pending.spills] at member
    split at member
    · obtain ⟨entry, inside, rfl⟩ := List.mem_map.mp member
      have := List.snd_lt_of_mem_zipIdx inside
      simp only [List.length_map, List.length_range] at this
      simp only [RegWrite.Within, vregs, vwrites, block, List.mem_append, List.mem_map, List.mem_range]
      exact .inl ⟨entry.2, this, rfl⟩
    · simp at member
  case dsBpermute dst addr src offset | dsPermute dst addr src offset =>
    simp only [Instr.effect, Effect.memory.injEq] at h
    obtain ⟨-, rfl⟩ := h
    intro write member
    simp only [Pending.spills] at member
    split at member
    · simp only [List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil, List.mem_singleton] at member
      subst member
      simp [RegWrite.Within, vregs]
    · simp at member
  all_goals
    simp only [Instr.effect, Location.issue, Atomic.pending] at h
    repeat' split at h
  all_goals
    first
    | simp only [reduceCtorEq] at h
    | (simp only [Effect.memory.injEq] at h
       obtain ⟨-, rfl⟩ := h
       exact none rfl)

namespace Pending

/-- Registers a completed operation writes are its destinations. -/
theorem regWrites_dst {op : Pending} {memory} {write} (h : write ∈ op.regWrites memory) :
    match write with
    | .s dst _ => dst ∈ op.sregs
    | .v dst _ _ => dst ∈ op.vregs
    | .scc _ => False := by
  cases op with
  | store | nstore | rmw | cacheControl => simp [regWrites] at h
  | lanewise op =>
    obtain ⟨dst, same, value, rfl⟩ := Atomic.results_dst h
    exact same
  | sload dst addresses =>
    obtain ⟨⟨a, k⟩, hk, rfl⟩ := List.mem_map.mp h
    have := (List.mem_zipIdx hk).2.1
    simp only [sregs, List.mem_map, List.mem_range]
    exact ⟨k, by omega, rfl⟩
  | vload space dst mask addresses =>
    obtain ⟨⟨a, k⟩, hk, rfl⟩ := List.mem_map.mp h
    have := (List.mem_zipIdx hk).2.1
    simp only [vregs, List.mem_map, List.mem_range]
    exact ⟨k, by omega, rfl⟩
  | nload space load dst mask addresses old =>
    simp only [regWrites, List.mem_cons, List.not_mem_nil, or_false] at h
    subst h
    simp [vregs]
  | tload dst addresses source =>
    simp only [regWrites, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> simp [vregs]
  | fill => simp [regWrites] at h
  | bload load =>
    simp only [regWrites, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> simp [vregs]
  | deliver dst mask values =>
    simp only [regWrites] at h
    split at h
    · simp at h
    · obtain ⟨⟨a, k⟩, hk, rfl⟩ := List.mem_map.mp h
      have := (List.mem_zipIdx hk).2.1
      simp only [vregs, ‹¬_›, ite_false, List.mem_map, List.mem_range]
      exact ⟨k, by omega, rfl⟩

/-- No common destination. -/
def Disjoint (a b : Pending) : Prop :=
  (∀ i ∈ a.vregs, i ∉ b.vregs) ∧ ∀ i ∈ a.sregs, i ∉ b.sregs

theorem Disjoint.symm {a b : Pending} (h : a.Disjoint b) : b.Disjoint a :=
  ⟨fun i hi hj => h.1 i hj hi, fun i hi hj => h.2 i hj hi⟩

theorem Disjoint.not_clash {a b : Pending} (h : a.Disjoint b) {memory memory'} {x y}
    (hx : x ∈ a.regWrites memory) (hy : y ∈ b.regWrites memory') : ¬x.Clash y := by
  have hx := regWrites_dst hx
  have hy := regWrites_dst hy
  cases x <;> cases y <;> simp only [RegWrite.Clash, not_false_eq_true] at *
  · rintro rfl; exact h.2 _ hx hy
  · rintro rfl; exact h.1 _ hx hy

theorem hazard_eq_false {op : Pending} {instr : Instr} (h : op.hazard instr = false) :
    (∀ i ∈ op.vregs, i ∉ instr.vregs) ∧ ∀ i ∈ op.sregs, i ∉ instr.sregs := by
  simp only [hazard, Bool.or_eq_false_iff, List.any_eq_false, List.contains_iff_mem] at h
  exact h

theorem within_not_clash {op : Pending} {instr : Instr} (h : op.hazard instr = false) {memory}
    {x y : RegWrite} (hx : x.Within instr) (hy : y ∈ op.regWrites memory) : ¬x.Clash y := by
  have h := hazard_eq_false h
  have hy := regWrites_dst hy
  cases x <;> cases y <;> simp only [RegWrite.Clash, RegWrite.Within, not_false_eq_true] at *
  · rintro rfl; exact h.2 _ hy hx
  · rintro rfl; exact h.1 _ hy hx

theorem mergeLanes_congr (mask : Lanes Bool) (a b old : Lanes Word)
    (h : ∀ lane : Fin 64, mask[lane] = true → a[lane] = b[lane]) :
    mergeLanes mask a old = mergeLanes mask b old := by
  simp only [mergeLanes]
  congr 1
  funext lane
  split
  · exact h lane ‹_›
  · rfl

/-- A narrow load depends on its own bytes only. -/
theorem _root_.AMDGPU.NarrowLoad.value_congr (load : NarrowLoad) {a b : Word} (old : Word)
    (same : ∀ k < load.size, wordByte a k = wordByte b k) : load.value a old = load.value b old := by
  obtain ⟨short, signed, place⟩ := load
  have zero : a.extractLsb' 0 8 = b.extractLsb' 0 8 :=
    same 0 (by unfold NarrowLoad.size; split <;> omega)
  cases short with
  | false => cases signed <;> simp only [NarrowLoad.value, zero]
  | true =>
    have one : a.extractLsb' 8 8 = b.extractLsb' 8 8 := same 1 (by simp [NarrowLoad.size])
    have both : a.extractLsb' 0 16 = b.extractLsb' 0 16 := by
      apply BitVec.eq_of_getLsbD_eq
      intro bit inside
      by_cases low : bit < 8
      · have := congrArg (·.getLsbD bit) zero
        simpa [low, inside] using this
      · have := congrArg (·.getLsbD (bit - 8)) one
        simpa [show bit - 8 < 8 by omega, show 8 + (bit - 8) = bit by omega, inside] using this
    cases signed <;> simp only [NarrowLoad.value, both]

theorem narrow_congr (load : NarrowLoad) {memory memory' : Memory} {address : Nat} (old : Word)
    (same : ∀ k < load.size, memory (address + k) = memory' (address + k)) :
    load.value (memory.read address) old = load.value (memory'.read address) old := by
  refine load.value_congr old fun k small => ?_
  have : load.size ≤ 4 := by unfold NarrowLoad.size; split <;> omega
  rw [Memory.wordByte_read _ _ _ (by omega), Memory.wordByte_read _ _ _ (by omega), same k small]

/-- The addresses of an atomic cover every byte it touches. -/
theorem lanewise_agree {op : Atomic} {a b : Memory}
    (h : ∀ entry ∈ (lanewise op).reads, ∀ k < op.size, a (entry.2 + k) = b (entry.2 + k)) :
    op.Agree a b := by
  rintro byte ⟨lane, address, found, low, high⟩
  have := h (op.space, address) (by
    simp only [reads, List.mem_filterMap]
    exact ⟨lane, List.mem_finRange _, by simp [found]⟩) (byte - address) (by omega)
  simpa [Nat.add_sub_cancel' low] using this

/-- A transposed byte load depends on the eight bytes of each lane. -/
theorem _root_.AMDGPU.ByteLoad.register_congr (load : ByteLoad) {memory memory' : Memory}
    (upper : Bool) (same : ∀ (lane : Fin 64) (part : Fin 8),
      memory (load.addresses[lane] + part.val) = memory' (load.addresses[lane] + part.val)) :
    load.register memory upper = load.register memory' upper := by
  simp only [ByteLoad.register, same]

/-- Only the bytes an operation reads matter for its result. -/
theorem regWrites_congr (op : Pending) (memory memory' : Space → Memory)
    (h : ∀ entry ∈ op.reads, ∀ k < op.size,
      memory entry.1 (entry.2 + k) = memory' entry.1 (entry.2 + k)) (r : Regs) :
    r.setAll (op.regWrites memory) = r.setAll (op.regWrites memory') := by
  have word (four : op.size = 4) : ∀ entry ∈ op.reads,
      (memory entry.1).read entry.2 = (memory' entry.1).read entry.2 := by
    intro entry mem
    have h := h entry mem
    rw [four] at h
    simp only [Memory.read, h 3 (by omega), h 2 (by omega), h 1 (by omega)]
    rw [show memory entry.1 entry.2 = memory' entry.1 entry.2 from h 0 (by omega)]
  cases op with
  | store | nstore | rmw | fill | deliver | cacheControl => rfl
  | lanewise op =>
    have agree := lanewise_agree (a := memory op.space) (b := memory' op.space)
      fun entry read k small => by
        have := h entry read k small
        obtain ⟨_, -, found⟩ := List.mem_filterMap.mp read
        obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp found
        exact this
    simp only [regWrites, Atomic.regWrites_congr agree]
  | nload space load dst mask addresses old =>
    simp only [regWrites, Regs.setAll, List.foldl_cons, List.foldl_nil, Regs.set]
    rw [mergeLanes_congr]
    intro lane active
    simp only [Fin.getElem_fin, Vector.getElem_ofFn]
    cases found : addresses[lane.val] with
    | none => rfl
    | some address =>
      refine narrow_congr load _ (h (space, address) ?_)
      simp only [reads, List.mem_filterMap]
      exact ⟨lane, List.mem_finRange _, by simp_all⟩
  | bload load =>
    have same : ∀ upper, load.register (memory .lds) upper = load.register (memory' .lds) upper :=
      fun upper => load.register_congr upper fun lane part => by
        have at' : ∀ k < 8, memory .lds (load.addresses[lane] + k) =
            memory' .lds (load.addresses[lane] + k) := by
          intro k small
          by_cases low : k < 4
          · exact h (.lds, load.addresses[lane]) (List.mem_flatMap.mpr ⟨lane, by simp⟩) k low
          · have := h (.lds, load.addresses[lane] + 4)
              (List.mem_flatMap.mpr ⟨lane, by simp⟩) (k - 4) (show k - 4 < 4 by omega)
            rwa [show load.addresses[lane] + 4 + (k - 4) = load.addresses[lane] + k by omega]
              at this
        exact at' part.val part.isLt
    simp only [regWrites, same]
  | tload dst addresses source =>
    have same : ∀ upperWord, transposed (memory .lds) addresses source upperWord =
        transposed (memory' .lds) addresses source upperWord := by
      intro upperWord
      have item : ∀ (lane : Fin 64) (index : Fin 4),
          item (memory .lds) addresses[lane] index = item (memory' .lds) addresses[lane] index := by
        intro lane index
        simp only [Pending.item]
        rw [word rfl (.lds, addresses[lane] + 4 * (index.val / 2)) ?_]
        simp only [reads, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
        refine ⟨lane, List.mem_finRange _, ?_⟩
        rcases (show index.val / 2 = 0 ∨ index.val / 2 = 1 by omega) with h | h <;> simp [h]
      simp only [transposed, item]
    simp only [regWrites, same]
  | sload dst addresses =>
    congr 1
    refine List.map_congr_left fun entry he => ?_
    have := List.fst_mem_of_mem_zipIdx he
    rw [word rfl (.global, entry.1) (by simpa [reads] using this)]
  | vload space dst mask addresses =>
    let value (memory : Space → Memory) (lanes : Lanes (Option Nat)) : Lanes Word :=
      lanes.map fun address => (address.map (memory space).read).getD 0
    have single : ∀ lanes ∈ addresses, ∀ (k : Nat) (r : Regs),
        r.set (.v (dst + k) mask (value memory lanes)) =
          r.set (.v (dst + k) mask (value memory' lanes)) := by
      intro lanes member k r
      have : mergeLanes mask (value memory lanes) (r.vgpr (dst + k)) =
          mergeLanes mask (value memory' lanes) (r.vgpr (dst + k)) := by
        refine mergeLanes_congr _ _ _ _ fun lane active => ?_
        simp only [value, Fin.getElem_fin, Vector.getElem_map]
        cases found : lanes[lane.val] with
        | none => rfl
        | some a =>
          refine word rfl (space, a) ?_
          simp only [reads, List.mem_flatMap, List.mem_filterMap]
          refine ⟨lanes, member, lane, List.mem_finRange _, ?_⟩
          rw [ite_eq_left active]
          simp [found]
      simp only [Regs.set, this]
    have key : ∀ (list : List (Lanes (Option Nat) × Nat)), (∀ e ∈ list, e.1 ∈ addresses) →
        ∀ r : Regs,
        r.setAll (list.map fun e => .v (dst + e.2) mask (value memory e.1)) =
          r.setAll (list.map fun e => .v (dst + e.2) mask (value memory' e.1)) := by
      intro list
      induction list with
      | nil => exact fun _ _ => rfl
      | cons e list ih =>
        intro inside r
        simp only [Regs.setAll, List.map_cons, List.foldl_cons] at ih ⊢
        rw [single _ (inside e (by simp)), ih fun x hx => inside x (by simp [hx])]
    exact key _ (fun e he => List.fst_mem_of_mem_zipIdx he) r

/-- Issue and completion together write each value once, in scratch memory and in registers. -/
theorem writes_deliver (dst : VReg) (mask : Lanes Bool) (values : List (Lanes Word)) (memory : Space → Memory) :
    (deliver dst mask values).writes memory = values.zipIdx.map fun entry => .v (dst + entry.2) mask entry.1 := by
  by_cases scratch : scratchReg ≤ dst <;> simp [writes, spills, regWrites, scratch]

theorem writes_congr (op : Pending) (memory memory' : Space → Memory)
    (h : ∀ entry ∈ op.reads, ∀ k < op.size,
      memory entry.1 (entry.2 + k) = memory' entry.1 (entry.2 + k)) (r : Regs) :
    r.setAll (op.writes memory) = r.setAll (op.writes memory') := by
  simp only [writes, Regs.setAll_append, regWrites_congr op memory memory' h]

end Pending

end AMDGPU
