import AMDGPU.Semantics.Machine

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

theorem Instr.effect_congr (instr : Instr) (a b : Regs) (next : Nat)
    (hs : ∀ i ∈ instr.sregs, a.sgpr i = b.sgpr i) (hv : ∀ i ∈ instr.vregs, a.vgpr i = b.vgpr i)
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
  cases instr <;> simp only [Instr.effect]
  case smov dst src => rw [ssrc src fun i hi => hs i (by simp [sregs, hi])]
  case smov64 dst src => rw [ssrc64 src fun i hi => hs i (by simp [sregs, hi])]
  case sop2 op dst x y =>
    rw [ssrc x fun i hi => hs i (by simp [sregs, hi]), ssrc y fun i hi => hs i (by simp [sregs, hi]), hc]
  case sand64 dst x y =>
    rw [ssrc64 x fun i hi => hs i (by simp [sregs, hi]), ssrc64 y fun i hi => hs i (by simp [sregs, hi])]
  case scselect64 dst x y =>
    rw [ssrc64 x fun i hi => hs i (by simp [sregs, hi]),
      ssrc64 y fun i hi => hs i (by simp [sregs, hi]), hc]
  case scmpEqU32 x y =>
    rw [ssrc x fun i hi => hs i (by simp [sregs, hi]), ssrc y fun i hi => hs i (by simp [sregs, hi])]
  case sload count dst base offset =>
    simp only [Regs.pair, hs base (by simp [sregs]), hs (base + 1) (by simp [sregs])]
  all_goals
    have e : a.exec = b.exec := exec fun i hi => hs i (by simp [sregs] at hi ⊢; tauto)
  case readfirstlane dst src => simp only [e, hv src (by simp [vregs])]
  case vop1 op dst x =>
    simp only [e, vsrc x _ (fun i hi => hv i (by simp [vregs, hi])) fun i hi => hs i (by simp [sregs, hi])]
  case vop2 op dst x y =>
    simp only [e, vsrc x _ (fun i hi => hv i (by simp [vregs, hi])) fun i hi => hs i (by simp [sregs, hi]),
      vsrc y _ (fun i hi => hv i (by simp [vregs, hi])) fun i hi => hs i (by simp [sregs, hi])]
  case vop3 op dst x y z =>
    simp only [e, vsrc x _ (fun i hi => hv i (by simp [vregs, hi])) fun i hi => hs i (by simp [sregs, hi]),
      vsrc y _ (fun i hi => hv i (by simp [vregs, hi])) fun i hi => hs i (by simp [sregs, hi]),
      vsrc z _ (fun i hi => hv i (by simp [vregs, hi])) fun i hi => hs i (by simp [sregs, hi])]
  case vcmpGtI32 dst x y =>
    simp only [e, vsrc x _ (fun i hi => hv i (by simp [vregs, hi])) fun i hi => hs i (by simp [sregs, hi]),
      vsrc y _ (fun i hi => hv i (by simp [vregs, hi])) fun i hi => hs i (by simp [sregs, hi])]
  case vcndmask dst x y mask =>
    have p : a.pair mask = b.pair mask := by
      simp only [Regs.pair, hs mask (by simp [sregs]), hs (mask + 1) (by simp [sregs])]
    simp only [e, p, vsrc x _ (fun i hi => hv i (by simp [vregs, hi])) fun i hi => hs i (by simp [sregs, hi]),
      vsrc y _ (fun i hi => hv i (by simp [vregs, hi])) fun i hi => hs i (by simp [sregs, hi])]
  case movDpp dst src select => simp only [e, hv src (by simp [vregs])]
  case pk2 op dst x y =>
    simp only [e, hv x (by simp [vregs]), hv (x + 1) (by simp [vregs]), hv y (by simp [vregs]),
      hv (y + 1) (by simp [vregs])]
  case pkFma dst x y z =>
    simp only [e, hv x (by simp [vregs]), hv (x + 1) (by simp [vregs]), hv y (by simp [vregs]),
      hv (y + 1) (by simp [vregs]), hv z (by simp [vregs]), hv (z + 1) (by simp [vregs])]
  case bufferLoad count dst addr resource offset =>
    simp only [e, hv addr (by simp [vregs]),
      buffer resource fun i hi => hs i (by simp [sregs] at hi ⊢; tauto)]
  case bufferStore src addr resource offset =>
    simp only [e, hv addr (by simp [vregs]), hv src (by simp [vregs]),
      buffer resource fun i hi => hs i (by simp [sregs] at hi ⊢; tauto)]
  case dsWrite64 addr data offset =>
    simp only [e, hv addr (by simp [vregs]), hv data (by simp [vregs]), hv (data + 1) (by simp [vregs])]
  case dsRead32 dst addr offset => simp only [e, hv addr (by simp [vregs])]

theorem Instr.effect_regs_within {instr : Instr} {r : Regs} {next pc : Nat} {writes}
    (h : instr.effect r next = .regs writes pc) : ∀ write ∈ writes, write.Within instr := by
  cases instr <;> simp only [Instr.effect, writeS64] at h <;>
    first
    | (cases h; simp [RegWrite.Within, sregs, vregs])
    | (split at h <;> cases h)
    | cases h

theorem Instr.effect_memory_within {instr : Instr} {r : Regs} {next : Nat} {queue op}
    (h : instr.effect r next = .memory queue op) :
    (∀ i ∈ op.vregs, i ∈ instr.vregs) ∧ ∀ i ∈ op.sregs, i ∈ instr.sregs := by
  cases instr <;> simp only [Instr.effect] at h <;>
    first
    | (cases h; simp +contextual [Pending.vregs, Pending.sregs, sregs, vregs])
    | (split at h <;> cases h; simp +contextual [Pending.vregs, Pending.sregs, sregs, vregs])
    | cases h

namespace Pending

/-- Registers a completed operation writes are its destinations. -/
theorem regWrites_dst {op : Pending} {memory} {write} (h : write ∈ op.regWrites memory) :
    match write with
    | .s dst _ => dst ∈ op.sregs
    | .v dst _ _ => dst ∈ op.vregs
    | .scc _ => False := by
  cases op with
  | store => simp [regWrites] at h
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

/-- Only the bytes an operation reads matter for its result. -/
theorem regWrites_congr (op : Pending) (memory memory' : Space → Memory)
    (h : ∀ entry ∈ op.reads, ∀ k < 4,
      memory entry.1 (entry.2 + k) = memory' entry.1 (entry.2 + k)) (r : Regs) :
    r.setAll (op.regWrites memory) = r.setAll (op.regWrites memory') := by
  have word : ∀ entry ∈ op.reads,
      (memory entry.1).read entry.2 = (memory' entry.1).read entry.2 := by
    intro entry mem
    have h := h entry mem
    simp only [Memory.read, h 3 (by omega), h 2 (by omega), h 1 (by omega)]
    rw [show memory entry.1 entry.2 = memory' entry.1 entry.2 from h 0 (by omega)]
  cases op with
  | store => rfl
  | sload dst addresses =>
    congr 1
    refine List.map_congr_left fun entry he => ?_
    have := List.fst_mem_of_mem_zipIdx he
    rw [word (.global, entry.1) (by simpa [reads] using this)]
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
          refine word (space, a) ?_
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

end Pending

end AMDGPU
