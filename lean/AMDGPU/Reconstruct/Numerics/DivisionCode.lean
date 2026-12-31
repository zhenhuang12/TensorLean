import AMDGPU.Reconstruct.Numerics.DivisionCodeSpec
import AMDGPU.Reconstruct.Numerics.BwdPreprocessDot

namespace AMDGPU.Reconstruct.Numerics.AttnReciprocal

open BwdPreprocess (run view view_set)

private def one : VSrc := .scalar (.lit 0x3f800000)
private def source (reg : VReg) (negative : Bool := false) : FSrc := ⟨.vgpr reg, negative⟩

theorem code_eq : code = [
    .divScale .gfx950 66 0 (.vgpr 0) (.vgpr 0) one, .approx .gfx950 .rcp 67 (.vgpr 66),
    .divScale .gfx950 68 106 one (.vgpr 0) one, .smov 0 (.lit 0x80), .waitcnt none true,
    .sop2 .mulI32 1 (.reg 7) (.reg 19), .fop3 .gfx950 .fma 69 (source 66 true) (source 67) ⟨one, false⟩,
    .fop3 .gfx950 .fma 67 (source 69) (source 67) (source 67), .fop2 .gfx950 .mul 69 (source 68) (source 67),
    .fop3 .gfx950 .fma 70 (source 66 true) (source 69) (source 68),
    .fop3 .gfx950 .fma 69 (source 70) (source 67) (source 69),
    .fop3 .gfx950 .fma 66 (source 66 true) (source 69) (source 68),
    .divFmas .gfx950 66 (.vgpr 66) (.vgpr 67) (.vgpr 69),
    .divFixup .gfx950 0 (.vgpr 66) (.vgpr 0) one] := by decide +kernel

/-- What the block needs of a state: `EXEC`, the scale mask, and the registers of one lane. -/
structure LaneState (regs : Regs) (lane : Fin 64) (mask scaled : Bool) (state : VReg → Word) :
    Prop where
  exec : regs.exec[lane] = mask
  scale : regs.mask vccReg lane = scaled
  regs : view regs lane = state

theorem LaneState.vector {regs : Regs} {lane : Fin 64} {scaled : Bool} {state : VReg → Word}
    (h : LaneState regs lane true scaled state) (dst : VReg) (value : Fin 64 → Word) :
    LaneState (regs.set (.v dst regs.exec (Vector.ofFn value))) lane true scaled
      (Function.update state dst (value lane)) :=
  ⟨h.exec, h.scale, by rw [view_set _ _ _ _ h.exec, h.regs]; simp⟩

theorem LaneState.scalar {regs : Regs} {lane : Fin 64} {mask scaled : Bool} {state : VReg → Word}
    (h : LaneState regs lane mask scaled state) (dst : SReg) (value : Word) (other : Nat.lt dst 100) :
    LaneState (regs.set (.s dst value)) lane mask scaled state := by
  have keep (reg : SReg) (high : Nat.le 100 reg) :
      (regs.set (.s dst value)).pair reg = regs.pair reg := by
    simp only [Regs.pair, Regs.set]
    have different : Nat.lt dst reg := Nat.lt_of_lt_of_le other high
    rw [Function.update_of_ne (Nat.ne_of_gt (Nat.lt_succ_of_lt different)),
      Function.update_of_ne (Nat.ne_of_gt different)]
  refine ⟨?_, ?_, h.regs⟩
  · rw [← h.exec]; simp only [Regs.exec, keep execReg (Nat.le_of_ble_eq_true rfl)]
  · rw [← h.scale]; simp only [Regs.mask, keep vccReg (Nat.le_of_ble_eq_true rfl)]

theorem LaneState.vcc {regs : Regs} {lane : Fin 64} {mask scaled : Bool} {state : VReg → Word}
    (h : LaneState regs lane mask scaled state) (value : BitVec 64) :
    LaneState ((writeS64 vccReg value).foldl Regs.set regs) lane mask (value.getLsbD lane) state := by
  refine ⟨?_, ?_, h.regs⟩
  · rw [← h.exec]; rfl
  · simp only [Regs.mask, Regs.pair, writeS64, List.foldl, Regs.set, Function.update_self]
    rw [Function.update_of_ne (by decide), Function.update_self]
    congr 1
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_append]
    by_cases low : i < 32
    · simp [low]
    · simp [low, show i - 32 < 32 by omega, show 32 + (i - 32) = i by omega]

/-- One vector instruction of the block, in the lane. -/
theorem LaneState.step {instr : Instr} {rest : List Instr} {regs after : Regs} {lane : Fin 64}
    {scaled : Bool} {state : VReg → Word} {dst : VReg} {value : Fin 64 → Word} {pc : Nat}
    (h : LaneState regs lane true scaled state) (ran : run (instr :: rest) regs = some after)
    (effect : instr.effect regs 0 = .regs [.v dst regs.exec (Vector.ofFn value)] pc) {result : Word}
    (computes : value lane = result) :
    ∃ next, run rest next = some after ∧
      LaneState next lane true scaled (Function.update state dst result) := by
  simp only [run, effect] at ran
  exact ⟨_, ran, computes ▸ h.vector dst value⟩

theorem LaneState.vgpr {regs : Regs} {lane : Fin 64} {mask scaled : Bool} {state : VReg → Word}
    (h : LaneState regs lane mask scaled state) (reg : VReg) (negative : Bool) :
    regs.fsrc .gfx950 lane (source reg negative) = if negative then F32.negate .gfx950 (state reg) else state reg := by
  rw [← h.regs]; rfl

theorem LaneState.vector_source {regs : Regs} {lane : Fin 64} {mask scaled : Bool}
    {state : VReg → Word} (h : LaneState regs lane mask scaled state) (reg : VReg) :
    regs.vsrc lane (.vgpr reg) = state reg := by
  rw [← h.regs]; rfl

/-- `v_div_scale` writes a mask besides its result. -/
theorem LaneState.divScale {rest : List Instr} {regs after : Regs} {lane : Fin 64} {scaled : Bool}
    {state : VReg → Word} {dst : VReg} {mask : SReg} {value denominator numerator : VSrc}
    (h : LaneState regs lane true scaled state)
    (ran : run (.divScale .gfx950 dst mask value denominator numerator :: rest) regs = some after)
    (place : Nat.lt (mask + 1) 100 ∨ mask = vccReg) :
    ∃ next, run rest next = some after ∧
      LaneState next lane true
        (if mask = vccReg then (F32.divScale .gfx950 (regs.vsrc lane value)
          (regs.vsrc lane denominator) (regs.vsrc lane numerator)).2 else scaled)
        (Function.update state dst (F32.divScale .gfx950 (regs.vsrc lane value)
          (regs.vsrc lane denominator) (regs.vsrc lane numerator)).1) := by
  have first := h.vector dst fun lane => (F32.divScale .gfx950 (regs.vsrc lane value)
    (regs.vsrc lane denominator) (regs.vsrc lane numerator)).1
  refine ⟨_, ran, ?_⟩
  rcases place with low | rfl
  · have different : mask ≠ vccReg := by
      rintro rfl
      exact absurd low (Nat.not_lt.mpr (Nat.le_of_ble_eq_true rfl))
    rw [ite_eq_right different]
    exact (first.scalar _ _ (Nat.lt_of_succ_lt low)).scalar _ _ low
  · have written := first.vcc (BitVec.ofFnLE fun lane : Fin 64 => regs.exec[lane] &&
      (F32.divScale .gfx950 (regs.vsrc lane value) (regs.vsrc lane denominator)
        (regs.vsrc lane numerator)).2)
    rw [ite_eq_left rfl]
    rw [BitVec.getLsbD_ofFnLE] at written
    simp only [lane.isLt, dite_true, Fin.eta, h.exec, Bool.true_and] at written
    exact written

theorem vsrc_one (regs : Regs) (lane : Fin 64) : regs.vsrc lane one = 0x3f800000 := rfl
theorem fsrc_one (regs : Regs) (lane : Fin 64) : regs.fsrc .gfx950 lane ⟨one, false⟩ = 0x3f800000 := rfl

/-- The scalar instructions scheduled into the block. -/
theorem LaneState.scalars {rest : List Instr} {regs after : Regs} {lane : Fin 64} {scaled : Bool}
    {state : VReg → Word} (h : LaneState regs lane true scaled state)
    (ran : run (.smov 0 (.lit 0x80) :: .waitcnt none true :: .sop2 .mulI32 1 (.reg 7) (.reg 19) ::
      rest) regs = some after) :
    ∃ next, run rest next = some after ∧ LaneState next lane true scaled state := by
  have moved := h.scalar 0 0x80 (Nat.le_of_ble_eq_true rfl)
  have multiplied := moved.scalar 1 (SOp2.mulI32.eval ((regs.set (.s 0 0x80)).ssrc (.reg 7))
    ((regs.set (.s 0 0x80)).ssrc (.reg 19))) (Nat.le_of_ble_eq_true rfl)
  exact ⟨_, ran, ⟨multiplied.exec, multiplied.scale, multiplied.regs⟩⟩

/-- Rewrite the operands of an instruction to values of the lane. -/
local macro "operands" state:term : tactic =>
  `(tactic| (simp only [($state).vgpr, ($state).vector_source, vsrc_one, fsrc_one, FOp3.eval,
      FOp2.eval]; rfl))

theorem lane_result {regs after : Regs} (ran : run code regs = some after) (lane : Fin 64)
    (active : regs.exec[lane] = true) :
    (after.vgpr 0)[lane] = divisionSequence .gfx950 0x3f800000 (regs.vgpr 0)[lane] := by
  rw [code_eq] at ran
  have start : LaneState regs lane true (regs.mask vccReg lane) (view regs lane) :=
    ⟨active, rfl, rfl⟩
  obtain ⟨_, ran, s⟩ := start.divScale ran (.inl (Nat.le_of_ble_eq_true rfl))
  obtain ⟨_, ran, s₂⟩ := s.step ran rfl (by operands s)
  obtain ⟨_, ran, s₃⟩ := s₂.divScale ran (.inr rfl)
  obtain ⟨_, ran, s₄⟩ := s₃.scalars ran
  obtain ⟨_, ran, s₅⟩ := s₄.step ran rfl (by operands s₄)
  obtain ⟨_, ran, s₆⟩ := s₅.step ran rfl (by operands s₅)
  obtain ⟨_, ran, s₇⟩ := s₆.step ran rfl (by operands s₆)
  obtain ⟨_, ran, s₈⟩ := s₇.step ran rfl (by operands s₇)
  obtain ⟨_, ran, s₉⟩ := s₈.step ran rfl (by operands s₈)
  obtain ⟨_, ran, s₁₀⟩ := s₉.step ran rfl (by operands s₉)
  obtain ⟨_, ran, s₁₁⟩ := s₁₀.step ran rfl rfl
  obtain ⟨_, ran, s₁₂⟩ := s₁₁.step ran rfl (by operands s₁₁)
  cases Option.some.inj ran
  have result := congrFun s₁₂.regs 0
  have scaleMask : (106 : SReg) = vccReg := rfl
  simp only [start.vector_source, s₂.vector_source, s₁₀.vector_source, s₁₀.scale, vsrc_one, scaleMask, ite_true,
    Function.update_apply, OfNat.ofNat_eq_ofNat, Nat.reduceEqDiff, ite_false, ApproxOp.eval,
    Bool.false_eq_true] at result
  exact result

theorem code_expected : CodeExpected := by
  refine ⟨by decide +kernel, by decide +kernel, fun regs => ?_⟩
  have total : ∃ after, run code regs = some after ∧ after.exec = regs.exec := by
    rw [code_eq]
    exact ⟨_, rfl, rfl⟩
  obtain ⟨after, ran, exec⟩ := total
  exact ⟨after, ran, exec, lane_result ran⟩

end AMDGPU.Reconstruct.Numerics.AttnReciprocal
