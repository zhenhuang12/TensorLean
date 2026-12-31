import AMDGPU.Semantics.MachineBehaviour
import AMDGPU.Semantics.MachineScratchSpec

/-! Proofs of the expected behaviour of the private segment. -/

namespace AMDGPU.Machine

theorem set_lane_value (r : Regs) (dst reg : Nat) (mask : Lanes Bool) (value : Lanes Word) (lane : Fin 64) :
    ((r.set (.v dst mask value)).vgpr reg)[lane] =
      if mask[lane] = true ∧ reg = dst then value[lane] else (r.vgpr reg)[lane] := by
  by_cases same : reg = dst
  · subst same
    cases on : mask[lane] <;> simp_all [Regs.set, mergeLanes]
  · simp [Regs.set, same]

/-- Writing consecutive vector registers. -/
theorem setAll_block (dst : Nat) (mask : Lanes Bool) (value : Nat → Lanes Word) (count : Nat) (r : Regs) :
    let r' := r.setAll (((List.range count).map value).zipIdx.map fun entry => .v (dst + entry.2) mask entry.1)
    r'.sgpr = r.sgpr ∧ r'.scc = r.scc ∧ ∀ (reg : Nat) (lane : Fin 64), (r'.vgpr reg)[lane] =
      if mask[lane] = true ∧ dst ≤ reg ∧ reg < dst + count then (value (reg - dst))[lane]
      else (r.vgpr reg)[lane] := by
  induction count with
  | zero =>
    refine ⟨rfl, rfl, fun reg lane => ?_⟩
    rw [ite_eq_right fun h => by have := h.2.1; have := h.2.2; omega]
    rfl
  | succ count ih =>
    dsimp only at ih ⊢
    have step : r.setAll (((List.range (count + 1)).map value).zipIdx.map fun entry =>
          .v (dst + entry.2) mask entry.1) =
        (r.setAll (((List.range count).map value).zipIdx.map fun entry =>
          .v (dst + entry.2) mask entry.1)).set (.v (dst + count) mask (value count)) := by
      simp [List.range_succ, List.zipIdx_append, Regs.setAll]
    rw [step]
    generalize r.setAll _ = before at ih ⊢
    obtain ⟨scalars, scc, lanes⟩ := ih
    refine ⟨scalars, scc, fun reg lane => ?_⟩
    rw [set_lane_value, lanes]
    by_cases last : reg = dst + count
    · subst last
      simp
    · have : reg < dst + (count + 1) ↔ reg < dst + count := by omega
      simp only [last, and_false, ite_false, this]

/-- An issued memory instruction only enters its queue. -/
theorem issued_memory {program : Program} {w w' : Wave} {instr : Instr} {size : Nat} {op : Pending}
    (fetch : program w.pc = some (instr, size)) (effect : ∀ next, instr.effect w.regs next = .memory .vm op)
    (issue : Issue program w w') : w' = { w.enqueue .vm op with pc := w.pc + size } := by
  cases issue with
  | regs _ fetch' effect' | wait _ fetch' effect' | barrier _ fetch' effect' | exit _ fetch' effect' =>
    cases fetch.symm.trans fetch'
    cases (effect _).symm.trans effect'
  | memory _ fetch' effect' =>
    cases fetch.symm.trans fetch'
    cases (effect _).symm.trans effect'
    rfl

/-! Comparisons of register numbers, over `Nat` where `omega` reads them. -/

theorem within_shift {base slot word count : Nat} :
    (base + slot ≤ base + word ∧ base + word < base + slot + count) ↔ slot ≤ word ∧ word < slot + count := by
  omega

theorem shift_sub (base slot word : Nat) : base + word - (base + slot) = word - slot := by omega

theorem not_beyond {base dst count : Nat} (fits : dst + count ≤ base) (positive : 0 < count) : ¬base ≤ dst := by
  omega

theorem before_shift {base slot reg count : Nat} (small : reg < base) :
    ¬(base + slot ≤ reg ∧ reg < base + slot + count) := by omega

theorem scratch_store_expected : ScratchStoreExpected := by
  intro program w w' count src slot size fetch issue
  rw [issued_memory fetch (fun _ => rfl) issue]
  have beyond : scratchReg ≤ scratchReg + slot := Nat.le_add_right ..
  have issued : (w.enqueue .vm (.deliver (scratchReg + slot) w.regs.exec
      ((List.range count).map (w.regs.block src count)))).regs = w.regs.setAll
        (((List.range count).map (w.regs.block src count)).zipIdx.map fun entry =>
          .v (scratchReg + slot + entry.2) w.regs.exec entry.1) := by
    rw [Wave.enqueue, Pending.spills, ite_eq_left beyond]
  obtain ⟨scalars, scc, lanes⟩ := setAll_block (scratchReg + slot) w.regs.exec
    (w.regs.block src count) count w.regs
  rw [← issued] at scalars scc lanes
  refine ⟨scalars, scc, fun reg small => ?_, fun word lane => ?_, _, rfl, rfl, rfl, ?_, rfl, fun views => ?_⟩
  · exact Vector.ext fun n bound => (lanes reg ⟨n, bound⟩).trans (ite_eq_right fun h => before_shift small h.2)
  · refine (lanes _ lane).trans ?_
    simp only [within_shift, shift_sub]
    by_cases inside : slot ≤ word ∧ word < slot + count
    · have short : word - slot < count := by omega
      simp only [Regs.block, short, ite_true]
    · rw [ite_eq_right fun h => inside h.2, ite_eq_right fun h => inside h.2]
  · simp [Pending.vregs]
  · simp [Pending.loaded]

theorem scratch_load_expected : ScratchLoadExpected := by
  intro program w w' count dst slot size fits fetch issue
  rw [issued_memory fetch (fun _ => rfl) issue]
  have calm : (Pending.deliver dst w.regs.exec
      ((List.range count).map (w.regs.block (scratchReg + slot) count))).spills = [] := by
    rcases Nat.eq_zero_or_pos count with rfl | positive
    · simp [Pending.spills]
    · rw [Pending.spills, ite_eq_right (not_beyond fits positive)]
  have arrives (views) : (Pending.deliver dst w.regs.exec
      ((List.range count).map (w.regs.block (scratchReg + slot) count))).loaded views =
        ((List.range count).map (w.regs.block (scratchReg + slot) count)).zipIdx.map fun entry =>
          .v (dst + entry.2) w.regs.exec entry.1 := by
    rcases Nat.eq_zero_or_pos count with rfl | positive
    · simp [Pending.loaded]
    · rw [Pending.loaded, ite_eq_right (not_beyond fits positive)]
  refine ⟨Wave.enqueue_regs calm, _, rfl, rfl, rfl, fun reg => ?_, fun r views reg lane => ?_⟩
  · rcases Nat.eq_zero_or_pos count with rfl | positive
    · simp only [Pending.vregs, List.range_zero, List.map_nil, List.length_nil, ite_self, List.not_mem_nil,
        false_iff]
      exact fun h => absurd h.2 (Nat.not_lt.mpr h.1)
    · rw [Pending.vregs, ite_eq_right (not_beyond fits positive)]
      simp only [List.length_map, List.length_range, List.mem_map, List.mem_range]
      exact ⟨fun ⟨k, small, same⟩ => by omega, fun inside => ⟨reg - dst, by omega, by omega⟩⟩
  · rw [arrives, (setAll_block dst w.regs.exec (w.regs.block (scratchReg + slot) count) count r).2.2 reg lane]
    by_cases inside : dst ≤ reg ∧ reg < dst + count
    · have short : reg - dst < count := by omega
      simp only [Regs.block, short, ite_true, Nat.add_assoc]
    · rw [ite_eq_right fun h => inside h.2, ite_eq_right fun h => inside h.2]

theorem scratch_forward_expected : ScratchForwardExpected := by
  intro program w w₁ w₂ count src dst slot size size' fits fetch issue fetch' issue'
  obtain ⟨scalars, -, -, stored, store, queue, -⟩ :=
    scratch_store_expected program w w₁ count src slot size fetch issue
  obtain ⟨-, load, queue', -, -, -, loaded⟩ :=
    scratch_load_expected program w₁ w₂ count dst slot size' fits fetch' issue'
  refine ⟨store, load, by rw [queue', queue, List.append_assoc]; rfl, fun r views word lane small on => ?_⟩
  have same : w₁.regs.exec = w.regs.exec := by simp only [Regs.exec, Regs.pair, scalars]
  have first : dst + word - dst = word := by omega
  have second : slot + word - slot = word := by omega
  rw [loaded, same, ite_eq_left ⟨on, by omega, by omega⟩, first, stored,
    ite_eq_left ⟨on, by omega, by omega⟩, second]

/-- Scratch loads and stores do not keep a scratch load from being issued. -/
theorem _root_.AMDGPU.Pending.scratch_blocks {count dst slot first : Nat} {mask : Lanes Bool} {values : List (Lanes Word)}
    (fits : dst + count ≤ scratchReg) (scratch : first + values.length ≤ scratchReg ∨ scratchReg ≤ first) :
    (Pending.deliver first mask values).blocks (.scratchLoad count dst slot) = false := by
  rcases scratch with small | store
  · simp only [Pending.blocks, fits, ite_true, List.any_eq_false, List.contains_iff_mem, Pending.vregs,
      Instr.vreads, Instr.block]
    intro reg writes reads
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp reads
    split at writes
    · cases writes
    · obtain ⟨n, less, same⟩ := List.mem_map.mp writes
      have less := List.mem_range.mp less
      have same : first + n = scratchReg + slot + k := same
      exact absurd (Nat.lt_of_lt_of_le (Nat.add_lt_add_left less first) small)
        (Nat.not_lt.mpr (same ▸ Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_right ..)))
  · simp [Pending.blocks, fits, Pending.vregs, store]

theorem scratch_reload_expected : ScratchReloadExpected := by
  rintro program access w count dst slot size fits fetch older lgkm flat ⟨-, fault⟩
  rw [fetch] at fault
  rcases fault with (⟨op, member, blocked⟩ | ⟨op, member, -⟩) | forbidden
  · obtain ⟨first, mask, values, rfl, scratch⟩ := older op member
    rw [Pending.scratch_blocks fits scratch] at blocked
    cases blocked
  · simp [lgkm, flat] at member
  · exact forbidden ⟨nofun, nofun, nofun⟩

theorem scratch_overwrite_expected : ScratchOverwriteExpected := by
  intro program w w₁ w₂ count dst slot size count' dst' slot' size' fits fits' empty fetch issue fetch' issue'
  obtain ⟨regs, first, queue, -, -, -, loaded⟩ :=
    scratch_load_expected program w w₁ count dst slot size fits fetch issue
  obtain ⟨-, second, queue', -, -, -, loaded'⟩ :=
    scratch_load_expected program w₁ w₂ count' dst' slot' size' fits' fetch' issue'
  refine ⟨first, second, by rw [queue', queue, empty]; rfl, fun r views views' reg lane => ?_⟩
  rw [loaded', loaded, regs]

theorem scratch_reload_limits_expected : ScratchReloadLimitsExpected := by
  intro program access w instr size op running fetch hazard kind
  refine ⟨running, ?_⟩
  rw [fetch]
  refine .inl ?_
  rcases kind with ⟨member, other⟩ | member | member
  · refine .inl ⟨op, member, ?_⟩
    unfold Pending.blocks
    split
    · exact (other.elim (fun other => other _ _ _ rfl) fun other => other _ _ _ rfl).elim
    · exact hazard
  · exact .inr ⟨op, List.mem_append_left _ member, hazard⟩
  · exact .inr ⟨op, List.mem_append_right _ member, hazard⟩

end AMDGPU.Machine
