import AMDGPU.Lowering.Instr.ExactDivide

/-! The instructions of `div.f64` compute `F64.exactQuotient`. -/

namespace AMDGPU.Lowering.Rows

/-- What a part of straight code leaves in the lanes that run and in those that do not. -/
def LanesLeave (code : List Instr) (r : Regs) (vregs sregs : List Nat) (active : Regs → Fin 64 → Prop) : Prop :=
  ∃ r', Run code r r' ∧ (∀ lane : Fin 64, r.exec[lane] = true → active r' lane) ∧
    (∀ lane : Fin 64, r.exec[lane] = false → ∀ index, (r'.vgpr index)[lane] = (r.vgpr index)[lane]) ∧ Keeps r r' vregs sregs

def normalizeSteps (target : Target) (into power temp a : Nat) : List LaneStep :=
  [.one (.vop3 .bfeU32 power (.vgpr (a + 1)) (.scalar (.lit 20)) (.scalar (.lit 11))) power
      fun view => F64.exponentWord (view.word (a + 1)),
    .one (.vop2 .subU32 temp (.scalar (.lit 0x3ff)) (.vgpr power)) temp fun view => 0x3ff - view.word power,
    .two (.f64Ldexp target into ⟨.vgpr a, false⟩ (.vgpr temp)) into fun view => F64.ldexp target (view.pair a) (view.word temp),
    .one (.vop3 .bfeU32 temp (.vgpr (into + 1)) (.scalar (.lit 20)) (.scalar (.lit 11))) temp
      fun view => F64.exponentWord (view.word (into + 1)),
    .one (.vop2 .addU32 power (.vgpr power) (.vgpr temp)) power fun view => view.word power + view.word temp,
    .one (.vop2 .subU32 temp (.scalar (.lit 0x3ff)) (.vgpr temp)) temp fun view => 0x3ff - view.word temp,
    .two (.f64Ldexp target into ⟨.vgpr into, false⟩ (.vgpr temp)) into fun view => F64.ldexp target (view.pair into) (view.word temp)]

set_option maxHeartbeats 1000000 in
theorem normalize_code (target : Target) (into power temp a : Nat) (r : Regs) (apart : power + 1 < temp ∨ power + 1 = temp)
    (after : temp + 2 ≤ into) (operand : a + 2 ≤ power) :
    LanesLeave (normalizeCode target into power temp a) r [into, into + 1, power, temp] [] fun r' lane =>
      r'.vsrc64 lane (.vgpr into) = F64.normalized target (r.vsrc64 lane (.vgpr a)) ∧
      (r'.vgpr power)[lane] = F64.binary target (r.vsrc64 lane (.vgpr a)) := by
  obtain ⟨r', run, active, idle, keeps⟩ := lanes_plain (normalizeSteps target into power temp a) (by
    simp only [normalizeSteps, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩) rfl r
  have n₁ : a ≠ power ∧ a ≠ temp ∧ a ≠ into ∧ a ≠ into + 1 ∧ a + 1 ≠ power ∧ a + 1 ≠ temp ∧ power ≠ temp ∧ power ≠ into ∧
      power ≠ into + 1 ∧ temp ≠ into ∧ temp ≠ into + 1 ∧ into ≠ temp ∧ into + 1 ≠ temp ∧ into ≠ power ∧ into + 1 ≠ power ∧
      temp ≠ power := by omega
  refine ⟨r', run, fun lane on => ?_, idle, keeps.mono ?_ (by simp [normalizeSteps, LaneStep.pairs])⟩
  · have view := active lane on
    have first := congrArg (fun view => view.pair into) view
    have second := congrArg (fun view => view.word power) view
    refine ⟨first.trans ?_, second.trans ?_⟩ <;>
      simp only [normalizeSteps, runLanes, List.foldl, LaneStep.apply, LaneView.pair, n₁, ite_true, ite_false, ne_eq,
        Nat.add_eq_left, Nat.left_eq_add, one_ne_zero, pair_code]
    · change _ = F64.centred target (F64.centred target ((r.vgpr (a + 1))[lane] ++ (r.vgpr a)[lane]))
      have part := (pair_parts (r.vgpr (a + 1))[lane] (r.vgpr a)[lane]).2
      generalize hx : ((r.vgpr (a + 1))[lane] ++ (r.vgpr a)[lane] : Double) = x at part
      unfold F64.centred
      rw [part]
      subst hx
      rfl
    · change _ = F64.binary target ((r.vgpr (a + 1))[lane] ++ (r.vgpr a)[lane])
      have part := (pair_parts (r.vgpr (a + 1))[lane] (r.vgpr a)[lane]).2
      generalize hx : ((r.vgpr (a + 1))[lane] ++ (r.vgpr a)[lane] : Double) = x at part
      unfold F64.binary F64.centred
      rw [part]
      subst hx
      rfl
  · intro index member
    simp only [normalizeSteps, List.flatMap_cons, List.flatMap_nil, LaneStep.words, List.append_nil, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at member ⊢
    omega

def magnitudeSteps (temp : Nat) : List LaneStep :=
  [.one (.vop1 .mov (temp + 20) (.vgpr (temp + 4))) (temp + 20) fun view => view.word (temp + 4),
    .one (.vop2 .and (temp + 21) (.scalar (.lit 0x7fffffff)) (.vgpr (temp + 5))) (temp + 21) fun view => 0x7fffffff &&& view.word (temp + 5),
    .one (.vop1 .mov (temp + 22) (.vgpr (temp + 6))) (temp + 22) fun view => view.word (temp + 6),
    .one (.vop2 .and (temp + 23) (.scalar (.lit 0x7fffffff)) (.vgpr (temp + 7))) (temp + 23) fun view => 0x7fffffff &&& view.word (temp + 7),
    .one (.vop2 .subU32 temp (.vgpr temp) (.vgpr (temp + 1))) temp fun view => view.word temp - view.word (temp + 1)]

theorem magnitude_pair (high low : Word) : ((0x7fffffff &&& high) ++ low : Double) = (high ++ low) &&& 0x7fffffffffffffff := by
  apply BitVec.eq_of_getLsbD_eq
  intro i inside
  rw [BitVec.getLsbD_and, BitVec.getLsbD_append, BitVec.getLsbD_append]
  have mask : (0x7fffffffffffffff : Double).getLsbD i = decide (i < 63) := by
    rw [show (0x7fffffffffffffff : Double) = BitVec.ofNat 64 (2 ^ 63 - 1) by decide, BitVec.getLsbD_ofNat,
      Nat.testBit_two_pow_sub_one]
    simp [inside]
  have mask' : (0x7fffffff : Word).getLsbD (i - 32) = decide (i - 32 < 31) := by
    rw [show (0x7fffffff : Word) = BitVec.ofNat 32 (2 ^ 31 - 1) by decide, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
    simp [show i - 32 < 32 by omega]
  rw [mask, BitVec.getLsbD_and, mask']
  split_ifs with lower
  · simp [show i < 63 by omega]
  · rw [Bool.and_comm]
    congr 1
    exact decide_eq_decide.mpr (by omega)

theorem exact_magnitude_code (temp : Nat) (r : Regs) :
    LanesLeave ((magnitudeSteps temp).map LaneStep.instr) r [temp + 20, temp + 21, temp + 22, temp + 23, temp] [] fun r' lane =>
      r'.vsrc64 lane (.vgpr (temp + 20)) = r.vsrc64 lane (.vgpr (temp + 4)) &&& 0x7fffffffffffffff ∧
      r'.vsrc64 lane (.vgpr (temp + 22)) = r.vsrc64 lane (.vgpr (temp + 6)) &&& 0x7fffffffffffffff ∧
      (r'.vgpr temp)[lane] = (r.vgpr temp)[lane] - (r.vgpr (temp + 1))[lane] := by
  obtain ⟨r', run, active, idle, keeps⟩ := lanes_plain (magnitudeSteps temp) (by
    simp only [magnitudeSteps, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩) rfl r
  refine ⟨r', run, fun lane on => ?_, idle, keeps.mono ?_ (by simp [magnitudeSteps, LaneStep.pairs])⟩
  · have view := active lane on
    have first := congrArg (fun view => view.pair (temp + 20)) view
    have second := congrArg (fun view => view.pair (temp + 22)) view
    have third := congrArg (fun view => view.word temp) view
    refine ⟨first.trans ?_, second.trans ?_, third.trans ?_⟩ <;>
      simp only [magnitudeSteps, runLanes, List.foldl, LaneStep.apply, LaneView.pair, ite_true, ite_false, Nat.add_assoc,
        Nat.reduceAdd, Nat.add_left_cancel_iff, Nat.reduceEqDiff, Nat.add_eq_left, Nat.left_eq_add, OfNat.ofNat_ne_zero, one_ne_zero]
    · exact magnitude_pair _ _
    · exact magnitude_pair _ _
    · rfl
  · intro index member
    simp only [magnitudeSteps, List.flatMap_cons, List.flatMap_nil, LaneStep.words, List.append_nil, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at member ⊢
    omega

/-- One refinement of the reciprocal in `temp + 2`. -/
def refineSteps (target : Target) (temp : Nat) : List LaneStep :=
  [.two (.f64 target .fma (temp + 6) ⟨.vgpr temp, true⟩ ⟨.vgpr (temp + 2), false⟩ ⟨.scalar (.lit 0x3ff0000000000000), false⟩) (temp + 6)
      fun view => F64Op.fma.eval target (view.pair temp ^^^ 0x8000000000000000) (view.pair (temp + 2)) 0x3ff0000000000000,
    .two (.f64 target .fma (temp + 2) ⟨.vgpr (temp + 6), false⟩ ⟨.vgpr (temp + 2), false⟩ ⟨.vgpr (temp + 2), false⟩) (temp + 2)
      fun view => F64Op.fma.eval target (view.pair (temp + 6)) (view.pair (temp + 2)) (view.pair (temp + 2))]

def sequenceSteps (target : Target) (temp p : Nat) : List LaneStep :=
  [.both (.f64Scale target temp p ⟨.vgpr (temp + 14), false⟩ ⟨.vgpr (temp + 14), false⟩ ⟨.vgpr (temp + 12), false⟩) temp p
      fun view => F64.divScale target (view.pair (temp + 14)) (view.pair (temp + 14)) (view.pair (temp + 12)),
    .two (.f64 target .add (temp + 2) ⟨.vgpr temp, false⟩ ⟨.scalar (.lit 0x3ff0000000000000), true⟩ ⟨.scalar (.lit 0), false⟩) (temp + 2)
      fun view => F64Op.add.eval target (view.pair temp) (0x3ff0000000000000 ^^^ 0x8000000000000000) 0,
    .two (.f64 target .fma (temp + 2) ⟨.vgpr (temp + 2), false⟩ ⟨.scalar (.lit 0x3fe0000000000000), true⟩
        ⟨.scalar (.lit 0x3ff0000000000000), false⟩) (temp + 2)
      fun view => F64Op.fma.eval target (view.pair (temp + 2)) (0x3fe0000000000000 ^^^ 0x8000000000000000) 0x3ff0000000000000] ++
  (refineSteps target temp ++ refineSteps target temp ++ refineSteps target temp ++ refineSteps target temp ++ refineSteps target temp) ++
  [.both (.f64Scale target (temp + 4) vccReg ⟨.vgpr (temp + 12), false⟩ ⟨.vgpr (temp + 14), false⟩ ⟨.vgpr (temp + 12), false⟩) (temp + 4) vccReg
      fun view => F64.divScale target (view.pair (temp + 12)) (view.pair (temp + 14)) (view.pair (temp + 12)),
    .two (.f64 target .mul (temp + 8) ⟨.vgpr (temp + 4), false⟩ ⟨.vgpr (temp + 2), false⟩ ⟨.scalar (.lit 0), false⟩) (temp + 8)
      fun view => F64Op.mul.eval target (view.pair (temp + 4)) (view.pair (temp + 2)) 0,
    .two (.f64 target .fma (temp + 6) ⟨.vgpr temp, true⟩ ⟨.vgpr (temp + 8), false⟩ ⟨.vgpr (temp + 4), false⟩) (temp + 6)
      fun view => F64Op.fma.eval target (view.pair temp ^^^ 0x8000000000000000) (view.pair (temp + 8)) (view.pair (temp + 4)),
    .two (.f64Fmas target (temp + 6) ⟨.vgpr (temp + 6), false⟩ ⟨.vgpr (temp + 2), false⟩ ⟨.vgpr (temp + 8), false⟩) (temp + 6)
      fun view => (F64Op.divFmas (view.bit vccReg)).eval target (view.pair (temp + 6)) (view.pair (temp + 2)) (view.pair (temp + 8)),
    .two (.f64 target .divFixup (temp + 6) ⟨.vgpr (temp + 6), false⟩ ⟨.vgpr (temp + 14), false⟩ ⟨.vgpr (temp + 12), false⟩) (temp + 6)
      fun view => F64Op.divFixup.eval target (view.pair (temp + 6)) (view.pair (temp + 14)) (view.pair (temp + 12))]

theorem apart_vcc (p : Nat) (free : p + 2 ≤ vccReg) : Apart [p, vccReg] := by
  have vcc : @Eq ℕ vccReg 106 := rfl
  have exec : @Eq ℕ execReg 126 := rfl
  refine ⟨fun low member => ?_, fun x hx y hy different => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
    omega

theorem sequence_code (target : Target) (temp p : Nat) (r : Regs) (free : p + 2 ≤ vccReg) :
    LanesLeave (sequenceCode target temp p) r ((List.range 10).map (temp + ·)) [p, p + 1, vccReg, vccReg + 1] fun r' lane =>
      r'.vsrc64 lane (.vgpr (temp + 6)) =
        F64.divisionFrom target (F64.reciprocalStart target) (r.vsrc64 lane (.vgpr (temp + 12))) (r.vsrc64 lane (.vgpr (temp + 14))) := by
  obtain ⟨r', run, active, idle, keeps⟩ := lanes_run [p, vccReg] (apart_vcc p free) (sequenceSteps target temp p) (by
    simp only [sequenceSteps, refineSteps, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, LaneStep.pairs, false_imp_iff, implies_true, and_true, true_or, or_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fmas_valid target _ (by simp) _ _ _ _, ?_⟩ <;>
      exact fun _ _ => rfl) r
  have minusOne : (0x3ff0000000000000 ^^^ 0x8000000000000000 : Double) = 0xbff0000000000000 := by decide
  have minusHalf : (0x3fe0000000000000 ^^^ 0x8000000000000000 : Double) = 0xbfe0000000000000 := by decide
  refine ⟨r', run, fun lane on => ?_, idle, keeps.mono ?_ ?_⟩
  · refine (congrArg (fun view => view.pair (temp + 6)) (active lane on)).trans ?_
    simp only [sequenceSteps, refineSteps, List.cons_append, List.nil_append, runLanes, List.foldl, LaneStep.apply, LaneView.pair,
      minusOne, minusHalf, ite_true, ite_false, Nat.add_assoc, Nat.reduceAdd, Nat.add_left_cancel_iff, Nat.reduceEqDiff, Nat.add_eq_left, Nat.left_eq_add, OfNat.ofNat_ne_zero,
      one_ne_zero, pair_code]
    rfl
  · intro index member
    simp only [sequenceSteps, refineSteps, List.cons_append, List.nil_append, List.flatMap_cons, List.flatMap_nil, LaneStep.words,
      List.append_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member
    rw [mem_block]
    omega
  · intro index member
    simp only [sequenceSteps, refineSteps, List.flatMap_cons, List.flatMap_nil, LaneStep.pairs, List.append_nil, List.nil_append,
      List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at member ⊢
    omega

/-- The last part of `F64.exactQuotient`. `u` and `v` are the magnitudes of `n` and `d`. -/
def nearestQuotient (target : Target) (n d u v estimate : Double) (power : Word) : Double :=
  let shift := VOp2.minI32.eval (1074 + power) (if F64.less u v then 53 else 52)
  let whole := F64Op.rndne.eval target (F64.ldexp target estimate shift) 0 0
  let rest := F64Op.fma.eval target (v ^^^ 0x8000000000000000) whole (F64.ldexp target u shift)
  let half := F64.ldexp target v (-1)
  let up : Word := if F64.less half rest then 0x3ff00000 else 0
  let step : Word := if F64.less rest (half ^^^ 0x8000000000000000) then 0xbff00000 else up
  let moved := F64Op.add.eval target whole (step ++ (0 : Word)) 0
  F64.ldexp target (F64Op.divFixup.eval target moved d n) (power - shift)

def nearestSteps (target : Target) (dst temp p : Nat) : List LaneStep :=
  [.flag (.vcmpLtF64 p ⟨.vgpr (temp + 20), false⟩ ⟨.vgpr (temp + 22), false⟩) p fun view => F64.less (view.pair (temp + 20)) (view.pair (temp + 22)),
    .one (.vcndmask (temp + 1) (.scalar (.lit 52)) (.scalar (.lit 53)) p) (temp + 1) fun view => if view.bit p then 53 else 52,
    .one (.vop2 .addU32 (temp + 2) (.scalar (.lit 1074)) (.vgpr temp)) (temp + 2) fun view => 1074 + view.word temp,
    .one (.vop2 .minI32 (temp + 1) (.vgpr (temp + 2)) (.vgpr (temp + 1))) (temp + 1)
      fun view => VOp2.minI32.eval (view.word (temp + 2)) (view.word (temp + 1)),
    .two (.f64Ldexp target (temp + 14) ⟨.vgpr (temp + 14), false⟩ (.vgpr (temp + 1))) (temp + 14)
      fun view => F64.ldexp target (view.pair (temp + 14)) (view.word (temp + 1)),
    .two (.f64 target .rndne (temp + 14) ⟨.vgpr (temp + 14), false⟩ ⟨.scalar (.lit 0), false⟩ ⟨.scalar (.lit 0), false⟩) (temp + 14)
      fun view => F64Op.rndne.eval target (view.pair (temp + 14)) 0 0,
    .two (.f64Ldexp target (temp + 16) ⟨.vgpr (temp + 20), false⟩ (.vgpr (temp + 1))) (temp + 16)
      fun view => F64.ldexp target (view.pair (temp + 20)) (view.word (temp + 1)),
    .two (.f64 target .fma (temp + 16) ⟨.vgpr (temp + 22), true⟩ ⟨.vgpr (temp + 14), false⟩ ⟨.vgpr (temp + 16), false⟩) (temp + 16)
      fun view => F64Op.fma.eval target (view.pair (temp + 22) ^^^ 0x8000000000000000) (view.pair (temp + 14)) (view.pair (temp + 16)),
    .two (.f64Ldexp target (temp + 18) ⟨.vgpr (temp + 22), false⟩ (.scalar (.lit (-1)))) (temp + 18)
      fun view => F64.ldexp target (view.pair (temp + 22)) (-1),
    .flag (.vcmpLtF64 p ⟨.vgpr (temp + 18), false⟩ ⟨.vgpr (temp + 16), false⟩) p fun view => F64.less (view.pair (temp + 18)) (view.pair (temp + 16)),
    .one (.vcndmask (temp + 13) (.scalar (.lit 0)) (.scalar (.lit 0x3ff00000)) p) (temp + 13) fun view => if view.bit p then 0x3ff00000 else 0,
    .flag (.vcmpLtF64 p ⟨.vgpr (temp + 16), false⟩ ⟨.vgpr (temp + 18), true⟩) p
      fun view => F64.less (view.pair (temp + 16)) (view.pair (temp + 18) ^^^ 0x8000000000000000),
    .one (.vcndmask (temp + 13) (.vgpr (temp + 13)) (.scalar (.lit 0xbff00000)) p) (temp + 13)
      fun view => if view.bit p then 0xbff00000 else view.word (temp + 13),
    .one (.vop1 .mov (temp + 12) (.scalar (.lit 0))) (temp + 12) fun _ => 0,
    .two (.f64 target .add (temp + 14) ⟨.vgpr (temp + 14), false⟩ ⟨.vgpr (temp + 12), false⟩ ⟨.scalar (.lit 0), false⟩) (temp + 14)
      fun view => F64Op.add.eval target (view.pair (temp + 14)) (view.pair (temp + 12)) 0,
    .two (.f64 target .divFixup (temp + 14) ⟨.vgpr (temp + 14), false⟩ ⟨.vgpr (temp + 6), false⟩ ⟨.vgpr (temp + 4), false⟩) (temp + 14)
      fun view => F64Op.divFixup.eval target (view.pair (temp + 14)) (view.pair (temp + 6)) (view.pair (temp + 4)),
    .one (.vop2 .subU32 temp (.vgpr temp) (.vgpr (temp + 1))) temp fun view => view.word temp - view.word (temp + 1),
    .two (.f64Ldexp target dst ⟨.vgpr (temp + 14), false⟩ (.vgpr temp)) dst fun view => F64.ldexp target (view.pair (temp + 14)) (view.word temp)]

set_option maxHeartbeats 1600000 in
theorem nearest_code (target : Target) (dst temp p : Nat) (r : Regs) (free : p + 2 ≤ execReg) :
    LanesLeave (nearestCode target dst temp p) r ([dst, dst + 1] ++ (List.range 24).map (temp + ·)) [p, p + 1] fun r' lane =>
      r'.vsrc64 lane (.vgpr dst) = nearestQuotient target (r.vsrc64 lane (.vgpr (temp + 4))) (r.vsrc64 lane (.vgpr (temp + 6)))
        (r.vsrc64 lane (.vgpr (temp + 20))) (r.vsrc64 lane (.vgpr (temp + 22))) (r.vsrc64 lane (.vgpr (temp + 14))) (r.vgpr temp)[lane] := by
  have bit (r : Regs) (lane : Fin 64) : (viewOf r [p] lane).bit p = r.mask p lane := by simp [viewOf]
  obtain ⟨r', run, active, idle, keeps⟩ := lanes_run [p] ⟨by simp; omega, by simp⟩ (nearestSteps target dst temp p) (by
    simp only [nearestSteps, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, LaneStep.pairs,
      false_imp_iff, implies_true, and_true]
    refine ⟨?_, select_valid _ _ _ _ _ (fun r lane => ?_), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, select_valid _ _ _ _ _ (fun r lane => ?_), ?_,
      select_valid _ _ _ _ _ (fun r lane => ?_), ?_, ?_, ?_, ?_, ?_⟩
    all_goals first
      | exact fun _ _ => rfl
      | (rw [bit]; rfl)) r
  refine ⟨r', run, fun lane on => ?_, idle, keeps.mono ?_ ?_⟩
  · refine (congrArg (fun view => view.pair dst) (active lane on)).trans ?_
    simp only [nearestSteps, runLanes, List.foldl, LaneStep.apply, LaneView.pair, ite_true, ite_false, Nat.add_assoc,
      Nat.reduceAdd, Nat.add_left_cancel_iff, Nat.reduceEqDiff, Nat.add_eq_left, Nat.left_eq_add, OfNat.ofNat_ne_zero,
      one_ne_zero, pair_code]
    rfl
  · intro index member
    simp only [nearestSteps, List.flatMap_cons, List.flatMap_nil, LaneStep.words, List.append_nil, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false, List.nil_append] at member
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_block]
    omega
  · intro index member
    simp only [nearestSteps, List.flatMap_cons, List.flatMap_nil, LaneStep.pairs, List.append_nil, List.nil_append,
      List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at member ⊢
    omega

theorem exact_divide_expected : ExactDivideExpected := by
  intro target dst a b temp p r free left right out
  have vcc : @Eq ℕ vccReg 106 := rfl
  have exec : @Eq ℕ execReg 126 := rfl
  have pairKept {r r' : Regs} {v s : List Nat} (keeps : Keeps r r' v s) (first : Nat) (low : first ∉ v) (high : first + 1 ∉ v) (lane : Fin 64) :
      r'.vsrc64 lane (.vgpr first) = r.vsrc64 lane (.vgpr first) := by simp only [Regs.vsrc64, keeps.1 _ low, keeps.1 _ high]
  have below : ∀ index ∈ [p, p + 1, vccReg, vccReg + 1], index < execReg := fun index member => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    omega
  obtain ⟨r₁, run₁, on₁, off₁, keeps₁⟩ := normalize_code target (temp + 4) temp (temp + 2) a r (by omega) (by omega) (by omega)
  obtain ⟨r₂, run₂, on₂, off₂, keeps₂⟩ : LanesLeave (normalizeCode target (temp + 6) (temp + 1) (temp + 2) b) r₁ [temp + 6, temp + 7, temp + 1, temp + 2] [] _ :=
    normalize_code target (temp + 6) (temp + 1) (temp + 2) b r₁ (by omega) (by omega) (by omega)
  obtain ⟨r₃, run₃, on₃, off₃, keeps₃⟩ := exact_magnitude_code temp r₂
  obtain ⟨r₄, run₄, on₄, off₄, keeps₄⟩ := sequence_code target (temp + 8) p r₃ free
  obtain ⟨r₅, run₅, on₅, off₅, keeps₅⟩ := nearest_code target dst temp p r₄ (by omega)
  have e₁ : r₁.exec = r.exec := keeps₁.sameExec (by simp)
  have e₂ : r₂.exec = r.exec := (keeps₂.sameExec (by simp)).trans e₁
  have e₃ : r₃.exec = r.exec := (keeps₃.sameExec (by simp)).trans e₂
  have e₄ : r₄.exec = r.exec := (keeps₄.sameExec below).trans e₃
  refine ⟨r₅, run₁.append (run₂.append (run₃.append (run₄.append run₅))), fun lane on => ?_, fun lane off => ?_,
    ((((keeps₁.append keeps₂).append keeps₃).append keeps₄).append keeps₅).mono ?_ ?_⟩
  · have n₁ := on₁ lane on
    have n₂ := on₂ lane (by rw [e₁]; exact on)
    have n₃ := on₃ lane (by rw [e₂]; exact on)
    have n₄ := on₄ lane (by rw [e₃]; exact on)
    have n₅ := on₅ lane (by rw [e₄]; exact on)
    rw [← F64.exact_quotient_expected target _ _]
    refine congrArg F64.decode (n₅.trans ?_)
    have block (k : Nat) (h : k < 8 ∨ 18 ≤ k) : temp + k ∉ (List.range 10).map (temp + 8 + ·) := by rw [mem_block]; omega
    have kept₄ (k : Nat) (h : k + 1 < 8 ∨ 18 ≤ k) := pairKept keeps₄ (temp + k) (block k (by omega)) (block (k + 1) (by omega)) lane
    have four : r₄.vsrc64 lane (.vgpr (temp + 4)) = F64.normalized target (r.vsrc64 lane (.vgpr a)) := by
      rw [kept₄ 4 (by omega), pairKept keeps₃ (temp + 4) (by simp) (by simp; omega), pairKept keeps₂ (temp + 4) (by simp) (by simp), n₁.1]
    have operand : r₁.vsrc64 lane (.vgpr b) = r.vsrc64 lane (.vgpr b) := pairKept keeps₁ b (by simp; omega) (by simp; omega) lane
    have six : r₄.vsrc64 lane (.vgpr (temp + 6)) = F64.normalized target (r.vsrc64 lane (.vgpr b)) := by
      rw [kept₄ 6 (by omega), pairKept keeps₃ (temp + 6) (by simp) (by simp; omega), n₂.1, operand]
    have twenty : r₃.vsrc64 lane (.vgpr (temp + 20)) = F64.normalized target (r.vsrc64 lane (.vgpr a)) &&& 0x7fffffffffffffff := by
      rw [n₃.1, pairKept keeps₂ (temp + 4) (by simp) (by simp), n₁.1]
    have more : r₃.vsrc64 lane (.vgpr (temp + 22)) = F64.normalized target (r.vsrc64 lane (.vgpr b)) &&& 0x7fffffffffffffff := by
      rw [n₃.2.1, n₂.1, operand]
    have power : (r₄.vgpr temp)[lane] = F64.binary target (r.vsrc64 lane (.vgpr a)) - F64.binary target (r.vsrc64 lane (.vgpr b)) := by
      rw [keeps₄.1 temp (block 0 (by omega)), n₃.2.2, keeps₂.1 temp (by simp), n₁.2, n₂.2, operand]
    have n₄ : r₄.vsrc64 lane (.vgpr (temp + 14)) = F64.divisionFrom target (F64.reciprocalStart target) (r₃.vsrc64 lane (.vgpr (temp + 20)))
        (r₃.vsrc64 lane (.vgpr (temp + 22))) := n₄
    rw [four, six, kept₄ 20 (by omega), kept₄ 22 (by omega), n₄, twenty, more, power]
    rfl
  · have same (index : Nat) : (r₅.vgpr index)[lane] = (r.vgpr index)[lane] := by
      rw [off₅ lane (by rw [e₄]; exact off), off₄ lane (by rw [e₃]; exact off), off₃ lane (by rw [e₂]; exact off),
        off₂ lane (by rw [e₁]; exact off), off₁ lane off]
    simp only [Regs.vsrc64, same]
  · intro index member
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_block] at member ⊢
    omega
  · intro index member
    simp only [List.nil_append, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member ⊢
    omega

end AMDGPU.Lowering.Rows
