import AMDGPU.Lowering.Instr.EncodableSpec
import AMDGPU.Lowering.Instr.WarpWords
import AMDGPU.Reconstruct.Commute

/-! Proof that operands can be moved to registers. -/

namespace AMDGPU.Lowering.Rows

/-- The states of the two sequences. -/
structure Alike (t : Nat) (a b : Regs) : Prop where
  scalar : b.sgpr = a.sgpr
  scc : b.scc = a.scc
  vector : ∀ index : Nat, (∀ k < 6, t + k ≠ index) → b.vgpr index = a.vgpr index

theorem Alike.exec {t : Nat} {a b : Regs} (alike : Alike t a b) : b.exec = a.exec := by
  simp only [Regs.exec, Regs.pair, alike.scalar]

/-! ### Writes -/

theorem merged_same (mask : Lanes Bool) (old : Lanes Word) {value value' : Fin 64 → Word}
    (same : ∀ lane : Fin 64, mask[lane] = true → value' lane = value lane) :
    mergeLanes mask (Vector.ofFn value') old = mergeLanes mask (Vector.ofFn value) old := by
  unfold mergeLanes
  refine congrArg Vector.ofFn (funext fun lane => ?_)
  by_cases on : mask[lane] = true
  · rw [ite_eq_left on, ite_eq_left on]
    simpa using same lane on
  · rw [ite_eq_right on, ite_eq_right on]

theorem Alike.set_s {t : Nat} {a b : Regs} (alike : Alike t a b) (dst : Nat) (value : Word) :
    Alike t (a.set (.s dst value)) (b.set (.s dst value)) :=
  ⟨by simp only [Regs.set, alike.scalar], alike.scc, alike.vector⟩

theorem Alike.set_v {t : Nat} {a b : Regs} (alike : Alike t a b) (dst : Nat) {value value' : Fin 64 → Word}
    (same : ∀ lane : Fin 64, a.exec[lane] = true → value' lane = value lane) :
    Alike t (a.set (.v dst a.exec (Vector.ofFn value))) (b.set (.v dst b.exec (Vector.ofFn value'))) := by
  refine ⟨alike.scalar, alike.scc, fun index outside => ?_⟩
  simp only [Regs.set]
  by_cases here : index = dst
  · subst here
    rw [Function.update_self, Function.update_self, alike.exec, alike.vector index outside]
    exact merged_same _ _ same
  · rw [Function.update_of_ne here, Function.update_of_ne here]
    exact alike.vector index outside

theorem Alike.set_mask {t : Nat} {a b : Regs} (alike : Alike t a b) (dst : Nat) {value value' : BitVec 64} (same : value' = value) :
    Alike t (a.setAll (writeS64 dst value)) (b.setAll (writeS64 dst value')) := by
  subst same
  exact (alike.set_s dst _).set_s (dst + 1) _

theorem Alike.set {t : Nat} {a b : Regs} (alike : Alike t a b) (write : RegWrite) : Alike t (a.set write) (b.set write) := by
  cases write with
  | s dst value => exact alike.set_s dst value
  | scc value => exact ⟨alike.scalar, rfl, alike.vector⟩
  | v dst mask value =>
    refine ⟨alike.scalar, alike.scc, fun index outside => ?_⟩
    simp only [Regs.set]
    by_cases here : index = dst
    · subst here
      rw [Function.update_self, Function.update_self, alike.vector index outside]
    · rw [Function.update_of_ne here, Function.update_of_ne here]
      exact alike.vector index outside

theorem Alike.setAll {t : Nat} (writes : List RegWrite) : ∀ {a b : Regs}, Alike t a b → Alike t (a.setAll writes) (b.setAll writes) := by
  induction writes with
  | nil => exact fun alike => alike
  | cons write rest step => exact fun alike => step (alike.set write)

/-- A temporary does not matter. -/
theorem Alike.temp {t : Nat} {a b : Regs} (alike : Alike t a b) (k : Nat) (small : k < 6) (mask : Lanes Bool)
    (value : Lanes Word) : Alike t a (b.set (.v (t + k) mask value)) :=
  ⟨alike.scalar, alike.scc, fun index outside => (Function.update_of_ne (outside k small).symm _ _).trans (alike.vector index outside)⟩

theorem written_lane (b : Regs) (dst : Nat) (value : Fin 64 → Word) (lane : Fin 64) (on : b.exec[lane] = true) :
    ((b.set (.v dst b.exec (Vector.ofFn value))).vgpr dst)[lane] = value lane := by
  simp only [Fin.getElem_fin] at on
  simp [Regs.set, mergeLanes, on]

/-! ### Operands -/

def Unheld (t : Nat) (source : VSrc) : Prop := ∀ k < 6, source ≠ .vgpr (t + k)

theorem held_direct (t : Nat) (source : VSrc) : direct (held t source).2 = true := by
  unfold held
  split
  · assumption
  · rfl

theorem held_run {t : Nat} {a b : Regs} (alike : Alike t a b) (k : Nat) (small : k < 3) (source : VSrc)
    (free : Unheld t source) :
    ∃ b', Run (held (t + k) source).1 b b' ∧ Alike t a b' ∧
      (∀ lane : Fin 64, a.exec[lane] = true → b'.vsrc lane (held (t + k) source).2 = a.vsrc lane source) ∧
      ∀ index : Nat, index ≠ t + k → b'.vgpr index = b.vgpr index := by
  have read : ∀ lane, b.vsrc lane source = a.vsrc lane source := fun lane =>
    vsrc_eq a b lane source (fun index same => alike.vector index fun k small here => free k small (by rw [same, here]))
      fun index _ => by rw [alike.scalar]
  unfold held
  split
  · exact ⟨b, .nil b, alike, fun lane _ => read lane, fun _ _ => rfl⟩
  · refine ⟨_, run_single fun _ => rfl, alike.temp k (by omega) _ _, fun lane on => ?_, fun index other => ?_⟩
    · exact (written_lane b (t + k) _ lane (by rw [alike.exec]; exact on)).trans (read lane)
    · exact Function.update_of_ne other _ _

/-- A held operand survives moves to the other temporaries. -/
theorem held_later {t j k : Nat} {b b' : Regs} (source : VSrc) (free : Unheld t source) (small : j < 6) (other : j ≠ k)
    (scalar : b'.sgpr = b.sgpr) (vector : ∀ index : Nat, index ≠ t + j → b'.vgpr index = b.vgpr index) (lane : Fin 64) :
    b'.vsrc lane (held (t + k) source).2 = b.vsrc lane (held (t + k) source).2 := by
  refine vsrc_eq b b' lane _ (fun index same => vector index fun here => ?_) fun index _ => by rw [scalar]
  subst here
  unfold held at same
  split at same
  · exact free j small same
  · injection same with same
    exact other (Nat.add_left_cancel same).symm

theorem held_three {t : Nat} {a b : Regs} (alike : Alike t a b) (x y z : VSrc) (freeX : Unheld t x) (freeY : Unheld t y)
    (freeZ : Unheld t z) (instr : VSrc → VSrc → VSrc → Instr) {writes : List RegWrite}
    (last : ∀ b' : Regs, Alike t a b' → ∀ x' y' z' : VSrc,
      (∀ lane : Fin 64, a.exec[lane] = true → b'.vsrc lane x' = a.vsrc lane x ∧ b'.vsrc lane y' = a.vsrc lane y ∧
        b'.vsrc lane z' = a.vsrc lane z) →
      ∃ writes', (∀ next, (instr x' y' z').effect b' next = .regs writes' next) ∧ Alike t (a.setAll writes) (b'.setAll writes')) :
    ∃ b', Run (withHeld t x y z instr) b b' ∧ Alike t (a.setAll writes) b' := by
  obtain ⟨b₁, run₁, alike₁, value₁, -⟩ := held_run alike 0 (by omega) x freeX
  obtain ⟨b₂, run₂, alike₂, value₂, keep₂⟩ := held_run alike₁ 1 (by omega) y freeY
  obtain ⟨b₃, run₃, alike₃, value₃, keep₃⟩ := held_run alike₂ 2 (by omega) z freeZ
  obtain ⟨writes', effect, final⟩ := last b₃ alike₃ (held t x).2 (held (t + 1) y).2 (held (t + 2) z).2 fun lane on => by
    refine ⟨?_, ?_, value₃ lane on⟩
    · refine (held_later (k := 0) x freeX (by omega) (by omega) (alike₃.scalar.trans alike₂.scalar.symm) keep₃ lane).trans ?_
      exact (held_later (k := 0) x freeX (by omega) (by omega) (alike₂.scalar.trans alike₁.scalar.symm) keep₂ lane).trans (value₁ lane on)
    · exact (held_later (k := 1) y freeY (by omega) (by omega) (alike₃.scalar.trans alike₂.scalar.symm) keep₃ lane).trans (value₂ lane on)
  exact ⟨_, run₁.append (run₂.append (run₃.append (run_single effect))), final⟩

theorem noOperand_free (t : Nat) : Unheld t noOperand := fun _ _ => nofun

/-- A shift through a pair of temporaries. -/
theorem shifted_pair {t : Nat} {a b : Regs} (alike : Alike t a b) (op : VShift64) (dst low : Nat) (amount : VSrc)
    (free : Unheld t amount) (apart : ∀ k < 6, t + k ≠ low ∧ t + k ≠ low + 1 ∧ t + k ≠ dst ∧ t + k ≠ dst + 1)
    (read : ∀ lane : Fin 64, a.exec[lane] = true → b.vsrc lane (held t amount).2 = a.vsrc lane amount) :
    let shifted (lane : Fin 64) := op.eval (a.vsrc lane amount) (a.vsrc64 lane (.vgpr low))
    ∃ b', Run [.vop1 .mov (t + 4) (.vgpr low), .vop1 .mov (t + 5) (.vgpr (low + 1)),
        .shift64 op (t + 4) (held t amount).2 (.vgpr (t + 4)), .vop1 .mov dst (.vgpr (t + 4)),
        .vop1 .mov (dst + 1) (.vgpr (t + 5))] b b' ∧
      Alike t (a.setAll [.v dst a.exec (Vector.ofFn fun lane => (shifted lane).extractLsb' 0 32),
        .v (dst + 1) a.exec (Vector.ofFn fun lane => (shifted lane).extractLsb' 32 32)]) b' := by
  intro shifted
  let b₁ := b.set (.v (t + 4) b.exec (Vector.ofFn fun lane => (b.vgpr low)[lane]))
  have alike₁ : Alike t a b₁ := alike.temp 4 (by omega) _ _
  let b₂ := b₁.set (.v (t + 5) b₁.exec (Vector.ofFn fun lane => (b₁.vgpr (low + 1))[lane]))
  have alike₂ : Alike t a b₂ := alike₁.temp 5 (by omega) _ _
  let moved (lane : Fin 64) := op.eval (b₂.vsrc lane (held t amount).2) ((b₂.vgpr (t + 5))[lane] ++ (b₂.vgpr (t + 4))[lane])
  let half₁ := b₂.set (.v (t + 4) b₂.exec (Vector.ofFn fun lane => (moved lane).extractLsb' 0 32))
  let b₃ := half₁.set (.v (t + 5) b₂.exec (Vector.ofFn fun lane => (moved lane).extractLsb' 32 32))
  have alike₃ : Alike t a b₃ := (alike₂.temp 4 (by omega) _ _).temp 5 (by omega) _ _
  have moved_same : ∀ lane : Fin 64, a.exec[lane] = true → moved lane = shifted lane := by
    intro lane on
    have amount_same : b₂.vsrc lane (held t amount).2 = a.vsrc lane amount := by
      refine (held_later (b := b₁) (b' := b₂) (k := 0) (j := 5) amount free (by omega) (by omega) rfl (fun index other => Function.update_of_ne other _ _) lane).trans ?_
      exact (held_later (b := b) (b' := b₁) (k := 0) (j := 4) amount free (by omega) (by omega) rfl (fun index other => Function.update_of_ne other _ _) lane).trans (read lane on)
    have high : (b₂.vgpr (t + 5))[lane] = (a.vgpr (low + 1))[lane] := by
      rw [written_lane b₁ (t + 5) _ lane (by rw [alike₁.exec]; exact on), alike₁.vector (low + 1) fun k small => (apart k small).2.1]
    have low_ : (b₂.vgpr (t + 4))[lane] = (a.vgpr low)[lane] := by
      have kept : b₂.vgpr (t + 4) = b₁.vgpr (t + 4) := Function.update_of_ne (fun same => by cases Nat.add_left_cancel same) _ _
      rw [kept, written_lane b (t + 4) _ lane (by rw [alike.exec]; exact on), alike.vector low fun k small => (apart k small).1]
    simp only [moved, shifted, amount_same, high, low_, Regs.vsrc64]
  have firstWord : ∀ lane : Fin 64, a.exec[lane] = true → (b₃.vgpr (t + 4))[lane] = (shifted lane).extractLsb' 0 32 := by
    intro lane on
    have kept : b₃.vgpr (t + 4) = half₁.vgpr (t + 4) := Function.update_of_ne (fun same => by cases Nat.add_left_cancel same) _ _
    rw [kept, written_lane b₂ (t + 4) _ lane (by rw [alike₂.exec]; exact on), moved_same lane on]
  have secondWord : ∀ lane : Fin 64, a.exec[lane] = true → (b₃.vgpr (t + 5))[lane] = (shifted lane).extractLsb' 32 32 := by
    intro lane on
    have := written_lane half₁ (t + 5) (fun lane => (moved lane).extractLsb' 32 32) lane (by
      rw [show half₁.exec = b₂.exec from rfl, alike₂.exec]; exact on)
    refine (show (b₃.vgpr (t + 5))[lane] = _ from this).trans ?_
    rw [moved_same lane on]
  let b₄ := b₃.set (.v dst b₃.exec (Vector.ofFn fun lane => (b₃.vgpr (t + 4))[lane]))
  have alike₄ : Alike t _ b₄ := alike₃.set_v dst firstWord
  let b₅ := b₄.set (.v (dst + 1) b₄.exec (Vector.ofFn fun lane => (b₄.vgpr (t + 5))[lane]))
  refine ⟨b₅, .cons (fun _ => rfl) (.cons (fun _ => rfl) (.cons (fun _ => rfl) (.cons (fun _ => rfl) (.cons (fun _ => rfl) (.nil _))))), ?_⟩
  refine alike₄.set_v (dst + 1) fun lane on => ?_
  have kept : b₄.vgpr (t + 5) = b₃.vgpr (t + 5) := Function.update_of_ne (apart 5 (by omega)).2.2.1 _ _
  rw [kept]
  exact secondWord lane on

/-! ### Instructions -/

theorem encodable_step {t : Nat} {instr : Instr} {a b : Regs} {writes : List RegWrite} (alike : Alike t a b)
    (free : ∀ k < 6, t + k ∉ instr.vregs) (effect : ∀ next, instr.effect a next = .regs writes next) :
    ∃ b', Run (encodableInstr t instr) b b' ∧ Alike t (a.setAll writes) b' := by
  have unheld : ∀ source : VSrc, (∀ index ∈ Instr.srcRegs source, index ∈ instr.vregs) → Unheld t source := by
    rintro _ inside k small rfl
    exact free k small (inside _ (by simp [Instr.srcRegs]))
  have mask : ∀ {b' : Regs}, Alike t a b' → ∀ low, b'.pair low = a.pair low := fun alike low => by
    simp only [Regs.pair, alike.scalar]
  have plain : ∃ b', Run [instr] b b' ∧ Alike t (a.setAll writes) b' := by
    refine ⟨_, run_single fun next => ?_, alike.setAll writes⟩
    rw [Instr.effect_congr instr b a next (fun index _ => by rw [alike.scalar])
      (fun index member => alike.vector index fun k small here => free k small (here ▸ member)) alike.scc]
    exact effect next
  cases instr with
  | vop2 op dst x y =>
    cases effect 0
    refine held_three alike x y noOperand (unheld x (by simp [Instr.vregs]; tauto)) (unheld y (by simp [Instr.vregs]; tauto))
      (noOperand_free t) (fun a b _ => .vop2 op dst a b) fun b' alike' x' y' z' same => ⟨_, fun _ => rfl, alike'.set_v dst fun lane on => ?_⟩
    rw [(same lane on).1, (same lane on).2.1]
  | vop3 op dst x y z =>
    cases effect 0
    refine held_three alike x y z (unheld x (by simp [Instr.vregs]; tauto)) (unheld y (by simp [Instr.vregs]; tauto))
      (unheld z (by simp [Instr.vregs]; tauto)) (fun a b c => .vop3 op dst a b c) fun b' alike' x' y' z' same =>
        ⟨_, fun _ => rfl, alike'.set_v dst fun lane on => ?_⟩
    rw [(same lane on).1, (same lane on).2.1, (same lane on).2.2]
  | vcndmask dst x y low =>
    cases effect 0
    refine held_three alike x y noOperand (unheld x (by simp [Instr.vregs]; tauto)) (unheld y (by simp [Instr.vregs]; tauto))
      (noOperand_free t) (fun a b _ => .vcndmask dst a b low) fun b' alike' x' y' z' same => ⟨_, fun _ => rfl, alike'.set_v dst fun lane on => ?_⟩
    rw [(same lane on).1, (same lane on).2.1, mask alike']
  | vcmp op dst x y =>
    cases effect 0
    refine held_three alike x y noOperand (unheld x (by simp [Instr.vregs]; tauto)) (unheld y (by simp [Instr.vregs]; tauto))
      (noOperand_free t) (fun a b _ => .vcmp op dst a b) fun b' alike' x' y' z' same =>
        ⟨_, fun _ => rfl, alike'.set_mask dst (congrArg BitVec.ofFnLE (funext fun lane => ?_))⟩
    rw [alike'.exec]
    cases on : a.exec[lane] with
    | false => rfl
    | true => rw [(same lane on).1, (same lane on).2.1]
  | addCarry subtract dst carryOut x y carryIn =>
    cases effect 0
    refine held_three alike x y noOperand (unheld x (by simp [Instr.vregs]; tauto)) (unheld y (by simp [Instr.vregs]; tauto))
      (noOperand_free t) (fun a b _ => .addCarry subtract dst carryOut a b carryIn) fun b' alike' x' y' z' same => ?_
    have carry : b'.carry carryIn = a.carry carryIn := Regs.carry_congr fun index _ => by rw [alike'.scalar]
    refine ⟨_, fun _ => rfl, (alike'.set_v dst fun lane on => ?_).set_mask carryOut (congrArg BitVec.ofFnLE (funext fun lane => ?_))⟩
    · dsimp only
      rw [(same lane on).1, (same lane on).2.1, carry]
    · dsimp only
      rw [alike'.exec]
      cases on : a.exec[lane] with
      | false => rfl
      | true => rw [(same lane on).1, (same lane on).2.1, carry]
  | shift64 op dst amount value =>
    cases effect 0
    have freeAmount := unheld amount (by simp [Instr.vregs]; tauto)
    obtain ⟨b₁, run₁, alike₁, read₁, -⟩ := held_run alike 0 (by omega) amount freeAmount
    rw [Nat.add_zero] at run₁ read₁
    have finish : ∀ {final : Regs}, (∃ b', Run (alignedShift t op dst (held t amount).2 value) b₁ b' ∧ Alike t final b') →
        ∃ b', Run (encodableInstr t (.shift64 op dst amount value)) b b' ∧ Alike t final b' :=
      fun ⟨b', run', alike'⟩ => ⟨b', run₁.append run', alike'⟩
    refine finish ?_
    have wide : ∀ lane, b₁.vsrc64 lane value = a.vsrc64 lane value := by
      intro lane
      cases value with
      | scalar source =>
        cases source with
        | reg low => exact mask alike₁ low
        | lit => rfl
      | vgpr low =>
        simp only [Regs.vsrc64]
        rw [alike₁.vector low fun k small here => free k small (by simp [Instr.vregs, Instr.srcRegs64, here]),
          alike₁.vector (low + 1) fun k small here => free k small (by simp [Instr.vregs, Instr.srcRegs64, here])]
    have single : ∃ b', Run [.shift64 op dst (held t amount).2 value] b₁ b' ∧ Alike t (a.setAll
        [.v dst a.exec (Vector.ofFn fun lane => (op.eval (a.vsrc lane amount) (a.vsrc64 lane value)).extractLsb' 0 32),
          .v (dst + 1) a.exec (Vector.ofFn fun lane => (op.eval (a.vsrc lane amount) (a.vsrc64 lane value)).extractLsb' 32 32)])
        b' := by
      refine ⟨_, run_single fun _ => rfl, (alike₁.set_v dst fun lane on => ?_).set_v (dst + 1) fun lane on => ?_⟩ <;>
        dsimp only <;> rw [read₁ lane on, wide]
    cases value with
    | scalar => exact single
    | vgpr low =>
      by_cases even : dst % 2 = 0 ∧ low % 2 = 0
      · rw [alignedShift, ite_eq_left even]
        exact single
      · rw [alignedShift, ite_eq_right even]
        have lowFree : ∀ k < 6, t + k ≠ low ∧ t + k ≠ low + 1 ∧ t + k ≠ dst ∧ t + k ≠ dst + 1 := fun k small =>
          ⟨fun here => free k small (by simp [Instr.vregs, Instr.srcRegs64, here]),
            fun here => free k small (by simp [Instr.vregs, Instr.srcRegs64, here]),
            fun here => free k small (by simp [Instr.vregs, here]), fun here => free k small (by simp [Instr.vregs, here])⟩
        exact shifted_pair alike₁ op dst low amount freeAmount lowFree read₁
  | fop1 target op dst x =>
    cases effect 0
    refine held_three alike x.source noOperand noOperand (unheld x.source (by simp [Instr.vregs]; tauto)) (noOperand_free t)
      (noOperand_free t) (fun a _ _ => .fop1 target op dst ⟨a, x.negative⟩) fun b' alike' x' y' z' same =>
        ⟨_, fun _ => rfl, alike'.set_v dst fun lane on => ?_⟩
    simp only [Regs.fsrc, (same lane on).1]
  | fop2 target op dst x y =>
    cases effect 0
    refine held_three alike x.source y.source noOperand (unheld x.source (by simp [Instr.vregs]; tauto))
      (unheld y.source (by simp [Instr.vregs]; tauto)) (noOperand_free t)
      (fun a b _ => .fop2 target op dst ⟨a, x.negative⟩ ⟨b, y.negative⟩) fun b' alike' x' y' z' same =>
        ⟨_, fun _ => rfl, alike'.set_v dst fun lane on => ?_⟩
    simp only [Regs.fsrc, (same lane on).1, (same lane on).2.1]
  | fop3 target op dst x y z =>
    cases effect 0
    refine held_three alike x.source y.source z.source (unheld x.source (by simp [Instr.vregs]; tauto))
      (unheld y.source (by simp [Instr.vregs]; tauto)) (unheld z.source (by simp [Instr.vregs]; tauto))
      (fun a b c => .fop3 target op dst ⟨a, x.negative⟩ ⟨b, y.negative⟩ ⟨c, z.negative⟩) fun b' alike' x' y' z' same =>
        ⟨_, fun _ => rfl, alike'.set_v dst fun lane on => ?_⟩
    simp only [Regs.fsrc, (same lane on).1, (same lane on).2.1, (same lane on).2.2]
  | _ => exact plain

theorem encodable_direct (t : Nat) (even : t % 2 = 0) (first : Instr) : ∀ instr ∈ encodableInstr t first, DirectOperands instr := by
  have moves : ∀ (instr : Instr) (k : Nat) (source : VSrc), instr ∈ (held k source).1 → DirectOperands instr :=
    fun instr k source inside => by
      unfold held at inside
      split at inside
      · cases inside
      · rw [List.mem_singleton.mp inside]
        trivial
  have three : ∀ (x y z : VSrc) (last : VSrc → VSrc → VSrc → Instr),
      DirectOperands (last (held t x).2 (held (t + 1) y).2 (held (t + 2) z).2) → ∀ instr ∈ withHeld t x y z last, DirectOperands instr := by
    intro x y z last good instr member
    simp only [withHeld, List.mem_append, List.mem_singleton] at member
    rcases member with h | h | h | rfl
    · exact moves _ _ _ h
    · exact moves _ _ _ h
    · exact moves _ _ _ h
    · exact good
  have good := held_direct
  have shift : ∀ op dst amount value, ∀ instr ∈ encodableInstr t (.shift64 op dst amount value), DirectOperands instr := by
    intro op dst amount value instr member
    rcases List.mem_append.mp member with h | h
    · exact moves _ _ _ h
    · cases value with
      | scalar =>
        rw [List.mem_singleton.mp h]
        exact ⟨good _ _, nofun⟩
      | vgpr low =>
        simp only [alignedShift] at h
        split at h
        · rename_i both
          rw [List.mem_singleton.mp h]
          refine ⟨good _ _, fun low' same => ?_⟩
          cases same
          exact both
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl | rfl | rfl | rfl
          · trivial
          · trivial
          · refine ⟨good _ _, fun low' same => ?_⟩
            injection same with same
            have sum : (t + 4) % 2 = 0 := by omega
            exact ⟨sum, same ▸ sum⟩
          · trivial
          · trivial
  cases first <;> first
    | exact shift _ _ _ _
    | (simp only [encodableInstr]
       refine three _ _ _ _ ?_
       simp only [DirectOperands, good, and_self])
    | (intro instr member
       rw [List.mem_singleton.mp member]
       trivial)

theorem encodable_expected : EncodableExpected := by
  intro t code r r' even run free
  refine ⟨?_, fun instr member => ?_⟩
  · have all : ∀ b, Alike t r b → ∃ b', Run (encodable t code) b b' ∧ Alike t r' b' := by
      induction run with
      | nil => exact fun b alike => ⟨b, .nil b, alike⟩
      | cons effect _ step =>
        intro b alike
        obtain ⟨b₁, run₁, alike₁⟩ := encodable_step alike (free _ List.mem_cons_self) effect
        obtain ⟨b₂, run₂, alike₂⟩ := step (fun instr member => free instr (.tail _ member)) b₁ alike₁
        exact ⟨b₂, run₁.append run₂, alike₂⟩
    obtain ⟨r'', run', alike⟩ := all r ⟨rfl, rfl, fun _ _ => rfl⟩
    exact ⟨r'', run', ⟨fun index outside => alike.vector index fun k small here => outside (List.mem_map.mpr ⟨k, List.mem_range.mpr small, here⟩),
      fun index _ => by rw [alike.scalar]⟩, alike.scc⟩
  · obtain ⟨first, -, inside⟩ := List.mem_flatMap.mp member
    exact encodable_direct t even first instr inside

end AMDGPU.Lowering.Rows
