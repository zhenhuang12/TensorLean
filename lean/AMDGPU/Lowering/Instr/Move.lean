import AMDGPU.Lowering.Instr.MoveSpec
import Mathlib.Tactic.IntervalCases

namespace AMDGPU.Lowering.Rows

@[simp] theorem vsrc_scalar (r : Regs) (lane : Fin 64) (source : SSrc) :
    r.vsrc lane (.scalar source) = r.ssrc source := rfl

@[simp] theorem vsrc_vgpr (r : Regs) (lane : Fin 64) (index : VReg) :
    r.vsrc lane (.vgpr index) = (r.vgpr index)[lane] := rfl

@[simp] theorem ssrc_lit (r : Regs) (value : Word) : r.ssrc (.lit value) = value := rfl

theorem ssrc_set_v (r : Regs) (dst : VReg) (mask : Lanes Bool) (value : Lanes Word)
    (source : SSrc) : (r.set (.v dst mask value)).ssrc source = r.ssrc source := by
  cases source <;> rfl

/-- Writing a VGPR does not change an operand that is another register. -/
theorem vsrc_set_v (r : Regs) (dst : VReg) (mask : Lanes Bool) (value : Lanes Word) (lane : Fin 64)
    (source : VSrc) (other : source ≠ .vgpr dst) :
    (r.set (.v dst mask value)).vsrc lane source = r.vsrc lane source := by
  cases source with
  | vgpr index =>
    have : index ≠ dst := fun same => other (by rw [same])
    simp [this]
  | scalar source => exact ssrc_set_v ..

@[simp] theorem pair_set_v (r : Regs) (dst : VReg) (mask : Lanes Bool) (value : Lanes Word)
    (low : SReg) : (r.set (.v dst mask value)).pair low = r.pair low := rfl

theorem mov_expected : MovExpected := by
  intro dst words
  induction words generalizing dst with
  | nil => exact fun r _ => ⟨r, .nil r, by simp, ⟨fun _ _ => rfl, fun _ _ => rfl⟩, rfl⟩
  | cons src rest ih =>
    intro r safe
    let first := r.set (.v dst r.exec (Vector.ofFn fun lane => r.vsrc lane src))
    have other : ∀ (position : Nat) (source : VSrc), rest[position]? = some source →
        source ≠ .vgpr dst := by
      rintro position source found rfl
      have bound : dst < dst ∨ dst + (position + 1) ≤ dst := safe (position + 1) dst (by simpa using found)
      omega
    obtain ⟨r', run, values, ⟨vkeep, skeep⟩, scc⟩ := ih (dst + 1) first (by
      intro position index found
      have bound := safe (position + 1) index (by simpa using found)
      have := other position _ found
      have fresh : index ≠ dst := fun same => this (by rw [same])
      omega)
    refine ⟨r', .cons (fun _ => rfl) run, ?_, ⟨?_, skeep⟩, scc⟩
    · intro position source found lane
      cases position with
      | zero =>
        obtain rfl : src = source := by simpa using found
        have kept := vkeep dst (by simp [Nat.add_assoc])
        simp [kept, first]
      | succ position =>
        have found : rest[position]? = some source := by simpa using found
        have value := values position source found lane
        have : dst + (position + 1) = dst + 1 + position := by omega
        have fresh : dst + 1 + position ≠ dst := by omega
        have same : first.vsrc lane source = r.vsrc lane source :=
          vsrc_set_v _ _ _ _ _ _ (other position source found)
        simp only [this, value, same]
        simp [first, fresh]
    · intro index outside
      simp only [List.length_cons, List.mem_map, List.mem_range, not_exists, not_and] at outside
      have fresh : index ≠ dst := fun same => outside 0 (Nat.succ_pos _) same.symm
      rw [vkeep index (by
        simp only [List.mem_map, List.mem_range, not_exists, not_and]
        exact fun k bound same => outside (k + 1) (Nat.succ_lt_succ bound)
          (by rw [← same, Nat.add_assoc, Nat.add_comm 1 k]))]
      simp [first, fresh]

theorem mov_pred_expected : MovPredExpected := by
  intro dst src r
  refine ⟨_, run_single fun _ => rfl, pair_setAll_writeS64 .., ⟨fun _ _ => rfl, ?_⟩, rfl⟩
  intro index outside
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at outside
  simp [writeS64, outside]

/-- A single vector instruction writes its lanes and nothing else. -/
theorem single_vector {instr : Instr} {r : Regs} {dst : VReg} {value : Fin 64 → Word}
    (effect : ∀ next, instr.effect r next = .regs [.v dst r.exec (Vector.ofFn value)] next) :
    ∃ r', Run [instr] r r' ∧ Writes r r' dst value ∧ Keeps r r' [dst] [] ∧ r'.scc = r.scc := by
  refine ⟨_, run_single effect, fun lane => by simp, ⟨fun index outside => ?_, fun _ _ => rfl⟩, rfl⟩
  have : index ≠ dst := by simpa using outside
  simp [this]

/-- Two vector instructions, the second of which does not read the first's result. -/
theorem double_vector {first second : Instr} {r : Regs} {dst dst' : VReg}
    {value value' : Fin 64 → Word} (distinct : dst ≠ dst')
    (effect : ∀ next, first.effect r next = .regs [.v dst r.exec (Vector.ofFn value)] next)
    (effect' : ∀ next, second.effect (r.set (.v dst r.exec (Vector.ofFn value))) next =
      .regs [.v dst' r.exec (Vector.ofFn value')] next) :
    ∃ r', Run [first, second] r r' ∧ Writes r r' dst value ∧ Writes r r' dst' value' ∧
      Keeps r r' [dst, dst'] [] ∧ r'.scc = r.scc := by
  refine ⟨_, .cons effect (.cons effect' (.nil _)), fun lane => by simp [distinct],
    fun lane => by simp [distinct.symm], ⟨fun index outside => ?_, fun _ _ => rfl⟩, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at outside
  simp [outside]

theorem selp_expected : SelpExpected := fun _ _ _ _ _ => single_vector fun _ => rfl

theorem selp_wide_expected : SelpWideExpected := by
  intro dst aLow aHigh bLow bHigh mask r safeA safeB
  refine double_vector (Nat.lt_succ_self dst).ne (fun _ => rfl) fun _ => ?_
  simp only [Instr.effect, exec_set_v, pair_set_v, vsrc_set_v _ _ _ _ _ _ safeA,
    vsrc_set_v _ _ _ _ _ _ safeB]

theorem getLsbD_reverse_word (value : Word) (i : Nat) (bound : i < 32) :
    value.reverse.getLsbD i = value.getLsbD (31 - i) := by
  rw [BitVec.getLsbD_reverse, BitVec.getMsbD]
  simp [bound]

theorem brev_expected : BrevExpected := by
  intro dst a r
  obtain ⟨r', run, writes, rest⟩ := single_vector (instr := .vop1 .bfrev dst a) (r := r) fun _ => rfl
  exact ⟨r', _, run, writes, fun lane i bound => getLsbD_reverse_word _ i bound, rest⟩

theorem append_low (high low : Word) : (high ++ low).extractLsb' 0 32 = low := by
  apply BitVec.eq_of_getLsbD_eq
  intro i bound
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [bound]

theorem append_high (high low : Word) : (high ++ low).extractLsb' 32 32 = high := by
  apply BitVec.eq_of_getLsbD_eq
  intro i bound
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [bound]

theorem reverse_append (high low : Word) (i : Nat) (bound : i < 64) :
    (low.reverse ++ high.reverse).getLsbD i = (high ++ low).getLsbD (63 - i) := by
  rw [BitVec.getLsbD_append, BitVec.getLsbD_append]
  by_cases small : i < 32
  · rw [ite_eq_left small, ite_eq_right (by omega), getLsbD_reverse_word _ _ small]
    congr 1
    omega
  · rw [ite_eq_right small, ite_eq_left (by omega), getLsbD_reverse_word _ _ (by omega)]
    congr 1
    omega

theorem brev_wide_expected : BrevWideExpected := by
  intro dst temp low high r notLow notHigh safe
  refine ⟨_, fun lane => (r.vsrc lane low).reverse ++ (r.vsrc lane high).reverse,
    .cons (fun _ => rfl) (.cons (fun _ => rfl) (.cons (fun _ => rfl) (.nil _))), ?_, ?_,
    fun lane i bound => reverse_append _ _ i bound, ⟨fun index outside => ?_, fun _ _ => rfl⟩, rfl⟩
  · intro lane
    by_cases active : r.exec[lane.val] <;> simp [active, notLow.symm, notHigh, VOp1.eval, append_low]
  · intro lane
    by_cases active : r.exec[lane.val] <;>
      simp [active, notHigh.symm, VOp1.eval, append_high, vsrc_set_v _ _ _ _ _ _ safe]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at outside
    simp [outside]

theorem pack_word (low high : Word) :
    ((0xffff : Word) &&& low) ||| (high <<< ((16 : Word).toNat % 32)) =
      high.extractLsb' 0 16 ++ low.extractLsb' 0 16 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i bound
  have mask : (0xffff : Word).getLsbD i = decide (i < 16) := by
    interval_cases i <;> rfl
  rw [BitVec.getLsbD_or, BitVec.getLsbD_and, mask, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_append,
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
  by_cases small : i < 16
  · simp [small]
  · have : i - 16 < 16 := by omega
    simp [small, bound, this]

theorem pack_expected : PackExpected := by
  intro dst temp low high r distinct safe
  refine ⟨_, .cons (fun _ => rfl) (.cons (fun _ => rfl) (.cons (fun _ => rfl) (.nil _))), ?_,
    ⟨fun index outside => ?_, fun _ _ => rfl⟩, rfl⟩
  · intro lane
    simp only [setAll_cons, setAll_nil, vsrc_set_v _ _ _ _ _ _ safe]
    by_cases active : r.exec[lane.val]
    · simp [active, distinct, distinct.symm, VOp2.eval, ← pack_word]
    · simp [active, distinct, distinct.symm]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at outside
    simp [outside]

theorem low_half (value : Word) :
    (0xffff : Word) &&& value = (value.extractLsb' 0 16).setWidth 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i bound
  have mask : (0xffff : Word).getLsbD i = decide (i < 16) := by
    interval_cases i <;> rfl
  rw [BitVec.getLsbD_and, mask]
  simp [bound]

theorem high_half (value : Word) :
    value >>> ((16 : Word).toNat % 32) = (value.extractLsb' 16 16).setWidth 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i bound
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', bound, decide_true, Bool.true_and,
    BitVec.getLsbD_ushiftRight]
  by_cases small : i < 16
  · simp [small]
  · have : 32 ≤ 16 + i := by omega
    simp [small, this]

theorem unpack_expected : UnpackExpected := by
  intro low high src r distinct safe
  refine double_vector distinct (fun _ => ?_) fun _ => ?_
  · simp only [Instr.effect, VOp2.eval, vsrc_scalar, ssrc_lit, low_half]
  · simp only [Instr.effect, VOp2.eval, exec_set_v, vsrc_set_v _ _ _ _ _ _ safe, vsrc_scalar,
      ssrc_lit, high_half]

theorem append_toNat (high low : Word) :
    (high ++ low).toNat = high.toNat * 2 ^ 32 + low.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt low.isLt, Nat.shiftLeft_eq]

theorem cvta_to_shared_expected : CvtaToSharedExpected := by
  intro dst low high aperture r
  obtain ⟨r', run, writesLow, writesHigh, rest⟩ :=
    double_vector (first := .vop1 .mov dst low) (second := .vop1 .mov (dst + 1) (.scalar (.lit 0)))
      (r := r) (value := fun lane => r.vsrc lane low) (value' := fun _ => 0)
      (Nat.lt_succ_self dst).ne (fun _ => rfl) (fun _ => rfl)
  refine ⟨r', fun lane => (0 : Word) ++ r.vsrc lane low, run, ?_, ?_, ?_, rest⟩
  · intro lane
    simp only [writesLow lane, append_low]
  · intro lane
    simp only [writesHigh lane, append_high]
  · intro lane address base above below
    have := (r.vsrc lane low).isLt
    have zero : (0 : Word).toNat = 0 := rfl
    simp only [address, base, append_toNat, zero] at *
    omega

end AMDGPU.Lowering.Rows
