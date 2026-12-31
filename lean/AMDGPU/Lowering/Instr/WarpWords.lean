import AMDGPU.Lowering.Instr.CollectiveRowsSpec
import AMDGPU.Lowering.Instr.Straight

/-! Steps shared by the warp operations: the lane number and the words of lane masks. -/

namespace AMDGPU.Lowering.Rows

theorem Keeps.refl (r : Regs) : Keeps r r [] [] := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- Two runs change the registers of both. -/
theorem Keeps.append {r r' r'' : Regs} {v v' s s' : List Nat} (first : Keeps r r' v s)
    (second : Keeps r' r'' v' s') : Keeps r r'' (v ++ v') (s ++ s') :=
  ⟨fun index outside => by
      rw [List.mem_append, not_or] at outside
      exact (second.1 index outside.2).trans (first.1 index outside.1),
    fun index outside => by
      rw [List.mem_append, not_or] at outside
      exact (second.2 index outside.2).trans (first.2 index outside.1)⟩

theorem Keeps.mono {r r' : Regs} {v v' s s' : List Nat} (keeps : Keeps r r' v s) (vregs : v ⊆ v')
    (sregs : s ⊆ s') : Keeps r r' v' s' :=
  ⟨fun index outside => keeps.1 index fun member => outside (vregs member),
    fun index outside => keeps.2 index fun member => outside (sregs member)⟩

theorem Keeps.sameMask {r r' : Regs} {v s : List Nat} (keeps : Keeps r r' v s) (low : Nat)
    (first : low ∉ s) (second : low + 1 ∉ s) (lane : Fin 64) : r'.mask low lane = r.mask low lane :=
  mask_eq _ _ _ _ (keeps.2 low first) (keeps.2 (low + 1) second)

theorem Keeps.sameExec {r r' : Regs} {v s : List Nat} (keeps : Keeps r r' v s)
    (below : ∀ index ∈ s, index < execReg) : r'.exec = r.exec :=
  exec_eq _ _ (keeps.2 _ fun member => Nat.lt_irrefl _ (below _ member))
    (keeps.2 _ fun member => Nat.not_lt_of_le (Nat.le_succ _) (below _ member))

theorem Keeps.sameSource {r r' : Regs} {v s : List Nat} (keeps : Keeps r r' v s) (source : VSrc)
    (vector : ∀ index : Nat, source = .vgpr index → index ∉ v)
    (scalar : ∀ index : Nat, source = .scalar (.reg index) → index ∉ s) (lane : Fin 64) :
    r'.vsrc lane source = r.vsrc lane source :=
  vsrc_eq _ _ _ _ (fun index same => keeps.1 index (vector index same))
    fun index same => keeps.2 index (scalar index same)

theorem Writes.active {r r' : Regs} {dst : Nat} {value : Fin 64 → Word} (writes : Writes r r' dst value)
    (lane : Fin 64) (active : r.exec[lane] = true) : (r'.vgpr dst)[lane] = value lane := by
  rw [writes lane, active]
  rfl

/-- An instruction that writes one VGPR. -/
theorem vector_step {instr : Instr} {r : Regs} {dst : Nat} {value : Fin 64 → Word}
    (effect : ∀ next, instr.effect r next = .regs [.v dst r.exec (Vector.ofFn value)] next) :
    ∃ r', Run [instr] r r' ∧ Writes r r' dst value ∧ Keeps r r' [dst] [] := by
  refine ⟨_, run_single effect, fun lane => ?_, fun index outside => ?_, fun _ _ => rfl⟩
  · simp
  · simp only [List.mem_singleton] at outside
    simp [outside]

/-- A comparison. -/
theorem compare_lanes (op : VCmp) (r : Regs) (dst : Nat) (a b : VSrc) :
    ∃ r', Run [.vcmp op dst a b] r r' ∧
      (∀ lane, r'.mask dst lane = (r.exec[lane] && op.eval (r.vsrc lane a) (r.vsrc lane b))) ∧
      Keeps r r' [] [dst, dst + 1] := by
  refine ⟨_, run_single fun _ => rfl, fun lane => ?_, fun _ _ => rfl, fun index outside => ?_⟩
  · rw [mask_writeS64, getLsbD_ofFnLE]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at outside
    exact sgpr_writeS64 _ _ _ _ outside.1 outside.2

theorem and_pair (r : Regs) (dst a b : Nat) :
    ∃ r', Run [.sand64 dst (.reg a) (.reg b)] r r' ∧
      (∀ lane, r'.mask dst lane = (r.mask a lane && r.mask b lane)) ∧
      Keeps r r' [] [dst, dst + 1] := by
  refine ⟨_, run_single fun _ => rfl, fun lane => ?_, fun _ _ => rfl, fun index outside => ?_⟩
  · rw [setAll_append]
    change Regs.mask (r.setAll (writeS64 dst (r.pair a &&& r.pair b))) dst lane = _
    rw [mask_writeS64, BitVec.getLsbD_and]
    rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at outside
    rw [setAll_append]
    exact sgpr_writeS64 _ _ _ _ outside.1 outside.2

theorem count_below : ∀ lane : Fin 64,
    Ops.mbcntU32B32 true lane (-1) (Ops.mbcntU32B32 false lane (-1) 0) = BitVec.ofNat 32 lane := by
  decide

theorem lane_number (t : Scratch) (r : Regs) :
    ∃ r', Run (laneNumber t) r r' ∧
      (∀ lane : Fin 64, r.exec[lane] = true → (r'.vgpr t.v)[lane] = BitVec.ofNat 32 lane) ∧
      Keeps r r' [t.v] [] := by
  obtain ⟨r₁, run₁, writes₁, keeps₁⟩ := vector_step (r := r)
    (instr := .mbcnt false t.v (.scalar (.lit (-1))) (.scalar (.lit 0))) fun _ => rfl
  obtain ⟨r₂, run₂, writes₂, keeps₂⟩ := vector_step (r := r₁)
    (instr := .mbcnt true t.v (.scalar (.lit (-1))) (.vgpr t.v)) fun _ => rfl
  refine ⟨r₂, run₁.append run₂, fun lane active => ?_, (keeps₁.append keeps₂).mono (by simp) (by simp)⟩
  have same : r₁.exec = r.exec := keeps₁.sameExec (by simp)
  rw [writes₂.active lane (by rw [same]; exact active)]
  change Ops.mbcntU32B32 true lane (-1) (r₁.vgpr t.v)[lane] = _
  rw [writes₁.active lane active]
  exact count_below lane

/-- Bit `bit` of the warp's word belongs to this lane. -/
def warpLane (lane : Fin 64) (bit : Fin 32) : Fin 64 := ⟨lane.val / 32 * 32 + bit.val, by omega⟩

/-- A lane mask as the word of each warp. -/
def IsWarpWord (value : Fin 64 → Word) (bits : Fin 64 → Bool) (lane : Fin 64) : Prop :=
  ∀ bit : Fin 32, (value lane).getLsbD bit = bits (warpLane lane bit)

theorem mask_low (r : Regs) (low : Nat) (bit : Fin 32) :
    (r.sgpr low).getLsbD bit = r.mask low ⟨bit, by omega⟩ := by
  simp only [Regs.mask, Regs.pair, BitVec.getLsbD_append, bit.isLt, ite_true]

theorem mask_high (r : Regs) (low : Nat) (bit : Fin 32) :
    (r.sgpr (low + 1)).getLsbD bit = r.mask low ⟨32 + bit, by omega⟩ := by
  simp only [Regs.mask, Regs.pair, BitVec.getLsbD_append, show ¬32 + bit.val < 32 by omega, ite_false,
    Nat.add_sub_cancel_left]

theorem warp_word (t : Scratch) (dst mask : Nat) (r : Regs)
    (numbers : ∀ lane : Fin 64, r.exec[lane] = true → (r.vgpr t.v)[lane] = BitVec.ofNat 32 lane)
    (free : t.s + 4 ≤ execReg) :
    ∃ r', Run (warpWord t dst mask) r r' ∧
      (∀ lane : Fin 64, r.exec[lane] = true → IsWarpWord (fun lane => (r'.vgpr dst)[lane]) (r.mask mask) lane) ∧
      Keeps r r' [t.v + 3, t.v + 4, dst] [t.s + 2, t.s + 3] := by
  obtain ⟨r₁, run₁, writes₁, keeps₁⟩ := vector_step (r := r)
    (instr := .vop1 .mov (t.v + 3) (.scalar (.reg mask))) fun _ => rfl
  obtain ⟨r₂, run₂, writes₂, keeps₂⟩ := vector_step (r := r₁)
    (instr := .vop1 .mov (t.v + 4) (.scalar (.reg (mask + 1)))) fun _ => rfl
  obtain ⟨r₃, run₃, lower, keeps₃⟩ :=
    compare_lanes (.u32 .lt) r₂ (t.s + 2) (.vgpr t.v) (.scalar (.lit 32))
  obtain ⟨r₄, run₄, writes₄, keeps₄⟩ := vector_step (r := r₃)
    (instr := .vcndmask dst (.vgpr (t.v + 4)) (.vgpr (t.v + 3)) (t.s + 2))
    (value := fun lane => if r₃.mask (t.s + 2) lane then (r₃.vgpr (t.v + 3))[lane]
      else (r₃.vgpr (t.v + 4))[lane]) fun _ => rfl
  have e₁ : r₁.exec = r.exec := keeps₁.sameExec (by simp)
  have e₂ : r₂.exec = r.exec := (keeps₂.sameExec (by simp)).trans e₁
  have e₃ : r₃.exec = r.exec := (keeps₃.sameExec (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)).trans e₂
  refine ⟨r₄, ((run₁.append run₂).append run₃).append run₄, fun lane active bit => ?_, ?_⟩
  · have number : (r₂.vgpr t.v)[lane] = BitVec.ofNat 32 lane := by
      rw [keeps₂.1 t.v (by simp), keeps₁.1 t.v (by simp)]
      exact numbers lane active
    have low : (r₃.vgpr (t.v + 3))[lane] = r.sgpr mask := by
      rw [keeps₃.1 _ (by simp), keeps₂.1 _ (by simp)]
      exact writes₁.active lane active
    have high : (r₃.vgpr (t.v + 4))[lane] = r.sgpr (mask + 1) := by
      rw [keeps₃.1 _ (by simp), writes₂.active lane (by rw [e₁]; exact active)]
      exact keeps₁.2 _ (by simp)
    have side : r₃.mask (t.s + 2) lane = decide (lane.val < 32) := by
      rw [lower lane, e₂, active, Bool.true_and]
      rw [vsrc_vgpr, vsrc_scalar, ssrc_lit, number]
      have : ∀ lane : Fin 64, Ops.cmpU32 .lt (BitVec.ofNat 32 lane) 32 = decide (lane.val < 32) := by decide
      exact this lane
    change ((r₄.vgpr dst)[lane]).getLsbD bit = _
    rw [writes₄.active lane (by rw [e₃]; exact active), side, low, high]
    simp only [decide_eq_true_eq]
    split_ifs with first
    · have same : (⟨bit, by omega⟩ : Fin 64) = warpLane lane bit := Fin.ext (by simp only [warpLane]; omega)
      rw [mask_low, same]
    · have same : (⟨32 + bit, by omega⟩ : Fin 64) = warpLane lane bit :=
        Fin.ext (by simp only [warpLane]; omega)
      rw [mask_high, same]
  · exact (((keeps₁.append keeps₂).append keeps₃).append keeps₄).mono (by simp) (by simp)

theorem warp_words (t : Scratch) (p : Nat) (r : Regs) (free : t.s + 16 ≤ execReg) :
    ∃ r', Run (warpWords t p) r r' ∧
      (∀ lane : Fin 64, r.exec[lane] = true → (r'.vgpr t.v)[lane] = BitVec.ofNat 32 lane ∧
        IsWarpWord (fun lane => (r'.vgpr (t.v + 1))[lane]) (fun lane => r.mask p lane && r.exec[lane]) lane ∧
        IsWarpWord (fun lane => (r'.vgpr (t.v + 2))[lane]) (fun lane => r.exec[lane]) lane) ∧
      Keeps r r' [t.v, t.v + 1, t.v + 2, t.v + 3, t.v + 4] [t.s, t.s + 1, t.s + 2, t.s + 3] := by
  obtain ⟨r₁, run₁, numbers₁, keeps₁⟩ := lane_number t r
  obtain ⟨r₂, run₂, both, keeps₂⟩ := and_pair r₁ t.s p execReg
  have e₁ : r₁.exec = r.exec := keeps₁.sameExec (by simp)
  have e₂ : r₂.exec = r.exec := (keeps₂.sameExec (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)).trans e₁
  have numbers₂ : ∀ lane : Fin 64, r₂.exec[lane] = true → (r₂.vgpr t.v)[lane] = BitVec.ofNat 32 lane := by
    intro lane active
    rw [keeps₂.1 _ (by simp)]
    exact numbers₁ lane (by rw [← e₂]; exact active)
  obtain ⟨r₃, run₃, words₃, keeps₃⟩ := warp_word t (t.v + 1) t.s r₂ numbers₂ (by omega)
  have e₃ : r₃.exec = r.exec := (keeps₃.sameExec (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)).trans e₂
  have numbers₃ : ∀ lane : Fin 64, r₃.exec[lane] = true → (r₃.vgpr t.v)[lane] = BitVec.ofNat 32 lane := by
    intro lane active
    rw [keeps₃.1 _ (by simp)]
    exact numbers₂ lane (by rw [e₂, ← e₃]; exact active)
  obtain ⟨r₄, run₄, words₄, keeps₄⟩ := warp_word t (t.v + 2) execReg r₃ numbers₃ (by omega)
  refine ⟨r₄, ((run₁.append run₂).append run₃).append run₄, fun lane active => ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [keeps₄.1 _ (by simp)]
    exact numbers₃ lane (by rw [e₃]; exact active)
  · intro bit
    have value := words₃ lane (by rw [e₂]; exact active) bit
    change ((r₄.vgpr (t.v + 1))[lane]).getLsbD bit = _
    rw [keeps₄.1 _ (by simp)]
    refine value.trans ?_
    rw [both, keeps₁.sameMask p (by simp) (by simp), ← exec_mask r₁, e₁]
  · intro bit
    refine (words₄ lane (by rw [e₃]; exact active) bit).trans ?_
    rw [← exec_mask r₃, e₃]
  · refine (((keeps₁.append keeps₂).append keeps₃).append keeps₄).mono ?_ ?_ <;>
      · intro index member
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or] at member ⊢
        omega

end AMDGPU.Lowering.Rows
