import AMDGPU.Lowering.Instr.ExactDivideRow
import AMDGPU.Lowering.Instr.OnceSides
import AMDGPU.Lowering.Instr.PairRows

/-! Proofs for the rows that round the exact result once. -/

namespace AMDGPU.Lowering.Rows

open F32 (signed)

/-! ### Steps -/

def onceSumSteps (target : Target) (temp p : Nat) : List LaneStep :=
  let read (register : Nat) : FSrc64 := ⟨.vgpr register, false⟩
  let minus (register : Nat) : FSrc64 := ⟨.vgpr register, true⟩
  let zero : FSrc64 := ⟨.scalar (.lit 0), false⟩
  let none_ : VSrc := .scalar (.lit 0)
  let one : VSrc := .scalar (.lit 1)
  [.two (.f64 target .mul (temp + 8) (read temp) (read (temp + 8)) zero) (temp + 8)
      fun view => F64Op.mul.eval target (view.pair temp) (view.pair (temp + 8)) 0,
    .two (.f64 target .add temp (read (temp + 8)) (read (temp + 10)) zero) temp
      fun view => F64Op.add.eval target (view.pair (temp + 8)) (view.pair (temp + 10)) 0,
    .two (.f64 target .add (temp + 2) (read temp) (minus (temp + 10)) zero) (temp + 2)
      fun view => F64Op.add.eval target (view.pair temp) (view.pair (temp + 10) ^^^ 0x8000000000000000) 0,
    .two (.f64 target .add (temp + 4) (read temp) (minus (temp + 8)) zero) (temp + 4)
      fun view => F64Op.add.eval target (view.pair temp) (view.pair (temp + 8) ^^^ 0x8000000000000000) 0,
    .flag (.vcmpLtF64 p (read (temp + 2)) (read (temp + 8))) p fun view => F64.less (view.pair (temp + 2)) (view.pair (temp + 8)),
    .one (.vcndmask (temp + 12) none_ one p) (temp + 12) fun view => if view.bit p then 1 else 0,
    .flag (.vcmpLtF64 p (read (temp + 4)) (read (temp + 10))) p fun view => F64.less (view.pair (temp + 4)) (view.pair (temp + 10)),
    .one (.vcndmask (temp + 12) (.vgpr (temp + 12)) one p) (temp + 12) fun view => if view.bit p then 1 else view.word (temp + 12),
    .flag (.vcmpLtF64 p (read (temp + 8)) (read (temp + 2))) p fun view => F64.less (view.pair (temp + 8)) (view.pair (temp + 2)),
    .one (.vcndmask (temp + 13) none_ one p) (temp + 13) fun view => if view.bit p then 1 else 0,
    .flag (.vcmpLtF64 p (read (temp + 10)) (read (temp + 4))) p fun view => F64.less (view.pair (temp + 10)) (view.pair (temp + 4)),
    .one (.vcndmask (temp + 13) (.vgpr (temp + 13)) one p) (temp + 13) fun view => if view.bit p then 1 else view.word (temp + 13)]

theorem either_bit (a b : Bool) : (if b then 1 else if a then 1 else 0 : Word) = if a || b then 1 else 0 := by
  cases a <;> cases b <;> rfl

set_option maxHeartbeats 1600000 in
theorem sum_code (target : Target) (temp p : Nat) (r : Regs) (free : p + 2 ≤ execReg) :
    LanesLeave ((onceSumSteps target temp p).map LaneStep.instr) r ((List.range 14).map (temp + ·)) [p, p + 1] fun r' lane =>
      let product := F64Op.mul.eval target (r.vsrc64 lane (.vgpr temp)) (r.vsrc64 lane (.vgpr (temp + 8))) 0
      let other := r.vsrc64 lane (.vgpr (temp + 10))
      r'.vsrc64 lane (.vgpr temp) = F64Op.add.eval target product other 0 ∧
      (r'.vgpr (temp + 12))[lane] = (if sumAbove target product other then 1 else 0) ∧
      (r'.vgpr (temp + 13))[lane] = (if sumBelow target product other then 1 else 0) := by
  have bit (r : Regs) (lane : Fin 64) : (viewOf r [p] lane).bit p = r.mask p lane := by simp [viewOf]
  obtain ⟨r', run, active, idle, keeps⟩ := lanes_run [p] ⟨by simp; omega, by simp⟩ (onceSumSteps target temp p) (by
    simp only [onceSumSteps, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, LaneStep.pairs,
      false_imp_iff, implies_true, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, select_valid _ _ _ _ _ (fun r lane => ?_), ?_, select_valid _ _ _ _ _ (fun r lane => ?_), ?_,
      select_valid _ _ _ _ _ (fun r lane => ?_), ?_, select_valid _ _ _ _ _ (fun r lane => ?_)⟩
    all_goals first
      | exact fun _ _ => rfl
      | (rw [bit]; rfl)) r
  refine ⟨r', run, fun lane on => ?_, idle, keeps.mono ?_ ?_⟩
  · have view := active lane on
    have first := congrArg (fun view => view.pair temp) view
    have second := congrArg (fun view => view.word (temp + 12)) view
    have third := congrArg (fun view => view.word (temp + 13)) view
    refine ⟨first.trans ?_, second.trans ?_, third.trans ?_⟩ <;>
      simp only [onceSumSteps, runLanes, List.foldl, LaneStep.apply, LaneView.pair, ite_true, ite_false, Nat.add_assoc,
        Nat.reduceAdd, Nat.add_left_cancel_iff, Nat.reduceEqDiff, Nat.add_eq_left, Nat.left_eq_add, OfNat.ofNat_ne_zero,
        OfNat.zero_ne_ofNat, zero_ne_one, one_ne_zero, pair_code, either_bit]
    all_goals rfl
  · intro index member
    simp only [onceSumSteps, List.flatMap_cons, List.flatMap_nil, LaneStep.words, List.append_nil, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false, List.nil_append] at member
    rw [mem_block]
    omega
  · intro index member
    simp only [onceSumSteps, List.flatMap_cons, List.flatMap_nil, LaneStep.pairs, List.append_nil, List.nil_append,
      List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at member ⊢
    omega

def stickySteps (temp p : Nat) : List LaneStep :=
  [.flag (.vcmp (.i32 .lt) p (.vgpr (temp + 5)) (.scalar (.lit 0))) p fun view => (VCmp.i32 .lt).eval (view.word (temp + 5)) 0,
    .one (.vcndmask (temp + 4) (.vgpr (temp + 13)) (.vgpr (temp + 12)) p) (temp + 4)
      fun view => if view.bit p then view.word (temp + 12) else view.word (temp + 13),
    .one (.vop2 .subU32 (temp + 5) (.vgpr (temp + 5)) (.vgpr (temp + 4))) (temp + 5) fun view => view.word (temp + 5) - view.word (temp + 4),
    .one (.vop2 .or (temp + 4) (.vgpr (temp + 12)) (.vgpr (temp + 13))) (temp + 4) fun view => view.word (temp + 12) ||| view.word (temp + 13),
    .one (.vop2 .or (temp + 5) (.vgpr (temp + 5)) (.vgpr (temp + 4))) (temp + 5) fun view => view.word (temp + 5) ||| view.word (temp + 4)]

theorem negative_word (word : Word) : (VCmp.i32 .lt).eval word 0 = word.getLsbD 31 := by
  change word.slt 0#32 = _
  rw [BitVec.slt_zero_eq_msb, BitVec.msb_eq_getLsbD_last]

theorem sticky_code (temp p : Nat) (r : Regs) (free : p + 2 ≤ execReg) :
    LanesLeave (stickyCode temp p) r [temp + 4, temp + 5] [p, p + 1] fun r' lane => ∀ above below : Bool,
      (r.vgpr (temp + 12))[lane] = (if above then 1 else 0) → (r.vgpr (temp + 13))[lane] = (if below then 1 else 0) →
      (r'.vgpr (temp + 5))[lane] = F32.sticky (r.vgpr (temp + 5))[lane] above below := by
  have bit (r : Regs) (lane : Fin 64) : (viewOf r [p] lane).bit p = r.mask p lane := by simp [viewOf]
  obtain ⟨r', run, active, idle, keeps⟩ := lanes_run [p] ⟨by simp; omega, by simp⟩ (stickySteps temp p) (by
    simp only [stickySteps, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, LaneStep.pairs,
      false_imp_iff, implies_true, and_true]
    refine ⟨?_, select_valid _ _ _ _ _ (fun r lane => ?_), ?_, ?_, ?_⟩
    all_goals first
      | exact fun _ _ => rfl
      | (rw [bit]; rfl)) r
  refine ⟨r', run, fun lane on above below high low => ?_, idle, keeps.mono ?_ ?_⟩
  · refine (congrArg (fun view => view.word (temp + 5)) (active lane on)).trans ?_
    simp only [stickySteps, runLanes, List.foldl, LaneStep.apply, ite_true, ite_false, Nat.add_left_cancel_iff, Nat.reduceEqDiff, negative_word]
    have high' : (viewOf r [p] lane).word (temp + 12) = if above then 1 else 0 := high
    have low' : (viewOf r [p] lane).word (temp + 13) = if below then 1 else 0 := low
    rw [high', low']
    change (r.vgpr (temp + 5))[lane] - (if (r.vgpr (temp + 5))[lane].getLsbD 31 then _ else _) ||| _ = _
    rw [F32.sticky]
    generalize (r.vgpr (temp + 5))[lane].getLsbD 31 = negative
    cases negative <;> cases above <;> cases below <;> rfl
  · intro index member
    simp only [stickySteps, List.flatMap_cons, List.flatMap_nil, LaneStep.words, List.append_nil, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false, List.nil_append] at member ⊢
    omega
  · intro index member
    simp only [stickySteps, List.flatMap_cons, List.flatMap_nil, LaneStep.pairs, List.append_nil, List.mem_cons,
      List.not_mem_nil, or_false] at member ⊢
    omega

/-! ### One element -/

theorem word_nonneg (word : Word) (s : Bool) (m : ℚ) (value : F32.decode word = .finite s m) : 0 ≤ m := (F32.finite_nonneg value).1

theorem store_once {element : Element} (short : element = .f16 ∨ element = .bf16) {word value : Word} (rounds : element.Rounds word value)
    {exact : Value} (same : element.roundOnce (F32.decode word) = element.roundOnce exact) : element.HoldsOnce exact value := by
  rcases short with rfl | rfl
  · exact Eq.trans rounds same
  · exact (F32.rounds_once_bf16 rounds).trans same

set_option maxHeartbeats 1600000 in
theorem fused_once (target : Target) (element : Element) (short : element = .f16 ∨ element = .bf16) (sat : Bool) (dst : Nat) (a b c : VSrc)
    (temp p : Nat) (r : Regs) (free : p + 4 ≤ execReg) (dstApart : dst < temp ∨ temp + 14 ≤ dst)
    (apart : ∀ source ∈ [a, b, c], ∀ index : Nat, source = .vgpr index → index < temp ∨ temp + 14 ≤ index) :
    TypedResult (fusedOnce target element sat dst a b c temp p) r dst ((List.range 14).map (temp + ·)) ((List.range 4).map (p + ·))
      fun lane value => element.Once sat (.fma (element.value (r.vsrc lane a) 0) (element.value (r.vsrc lane b) 0) (element.value (r.vsrc lane c) 0)) value := by
  have wide : element ≠ .f64 := by rcases short with rfl | rfl <;> nofun
  have exec_ : @Eq ℕ execReg 126 := rfl
  have pairKept {r r' : Regs} {v s : List Nat} (keeps : Keeps r r' v s) (first : Nat) (low : first ∉ v) (high : first + 1 ∉ v) (lane : Fin 64) :
      r'.vsrc64 lane (.vgpr first) = r.vsrc64 lane (.vgpr first) := by simp only [Regs.vsrc64, keeps.1 _ low, keeps.1 _ high]
  have below : ∀ index ∈ [p, p + 1], index < execReg := fun index member => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    omega
  obtain ⟨r₁, run₁, on₁, keeps₁⟩ := widen_element target element temp a (.scalar (.lit 0)) r nofun
  obtain ⟨r₂, run₂, on₂, keeps₂⟩ := widen_element target element (temp + 8) b (.scalar (.lit 0)) r₁ nofun
  obtain ⟨r₃, run₃, on₃, keeps₃⟩ := widen_element target element (temp + 10) c (.scalar (.lit 0)) r₂ nofun
  obtain ⟨r₄, run₄, on₄, -, keeps₄⟩ := sum_code target temp p r₃ (by omega)
  obtain ⟨r₅, run₅, on₅, keeps₅⟩ := round_odd target temp p r₄ (by omega)
  obtain ⟨r₆, run₆, on₆, -, keeps₆⟩ := sticky_code temp p r₅ (by omega)
  have e₁ : r₁.exec = r.exec := keeps₁.sameExec (by simp)
  have e₂ : r₂.exec = r.exec := (keeps₂.sameExec (by simp)).trans e₁
  have e₃ : r₃.exec = r.exec := (keeps₃.sameExec (by simp)).trans e₂
  have e₄ : r₄.exec = r.exec := (keeps₄.sameExec below).trans e₃
  have e₅ : r₅.exec = r.exec := (keeps₅.sameExec below).trans e₄
  have e₆ : r₆.exec = r.exec := (keeps₆.sameExec below).trans e₅
  have source₁ : ∀ source ∈ [a, b, c], ∀ lane, r₁.vsrc lane source = r.vsrc lane source := fun source member lane =>
    keeps₁.sameSource source (fun index same inside => by
      have := apart source member index same
      simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
      omega) (by simp) lane
  have source₂ : ∀ source ∈ [a, b, c], ∀ lane, r₂.vsrc lane source = r.vsrc lane source := fun source member lane =>
    (keeps₂.sameSource source (fun index same inside => by
      have := apart source member index same
      simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
      omega) (by simp) lane).trans (source₁ source member lane)
  -- The code of every active lane stands for the exact result.
  have near : ∀ lane : Fin 64, r.exec[lane] = true → Near element
      (Exact.fma (element.value (r.vsrc lane a) 0) (element.value (r.vsrc lane b) 0) (element.value (r.vsrc lane c) 0)).value
      (F32.decode (r₆.vgpr (temp + 5))[lane]) := by
    intro lane on
    obtain ⟨sum, above, under⟩ := on₄ lane (by rw [e₃]; exact on)
    have first : F64.decode (r₃.vsrc64 lane (.vgpr temp)) = element.value (r.vsrc lane a) 0 := by
      rw [pairKept keeps₃ temp (by simp <;> omega) (by simp <;> omega), pairKept keeps₂ temp (by simp <;> omega) (by simp <;> omega)]
      exact on₁ lane on
    have second : F64.decode (r₃.vsrc64 lane (.vgpr (temp + 8))) = element.value (r.vsrc lane b) 0 := by
      rw [pairKept keeps₃ (temp + 8) (by simp) (by simp), ← source₁ b (by simp) lane]
      exact on₂ lane (by rw [e₁]; exact on)
    have third : F64.decode (r₃.vsrc64 lane (.vgpr (temp + 10))) = element.value (r.vsrc lane c) 0 := by
      rw [← source₂ c (by simp) lane]
      exact on₃ lane (by rw [e₂]; exact on)
    obtain ⟨add, mul, -⟩ := F64.double_expected
    obtain ⟨exact_, bounded⟩ := product_exact short (r.vsrc lane a) (r.vsrc lane b)
    have product := mul target (r₃.vsrc64 lane (.vgpr temp)) (r₃.vsrc64 lane (.vgpr (temp + 8))) 0
    rw [first, second, exact_] at product
    generalize F64Op.mul.eval target (r₃.vsrc64 lane (.vgpr temp)) (r₃.vsrc64 lane (.vgpr (temp + 8))) 0 = x at sum above under product
    generalize r₃.vsrc64 lane (.vgpr (temp + 10)) = y at sum above under third
    have total := add target x y 0
    have nonneg (word : Word) (s : Bool) (m : ℚ) (value : element.value word 0 = .finite s m) : 0 ≤ m := by
      obtain ⟨n, k, -, -, -, rfl⟩ := word_element wide value
      positivity
    have fused : Exact.add (F64.decode x) (F64.decode y) =
        .fma (element.value (r.vsrc lane a) 0) (element.value (r.vsrc lane b) 0) (element.value (r.vsrc lane c) 0) := by
      rw [product, third]
      exact fused_sum _ _ _ (nonneg _) (nonneg _)
    obtain ⟨numbers, others⟩ := sum_sides target (x := x) (y := y) (fun s m value => bounded s m (product.symm.trans value)) (fun s m value => by
      obtain ⟨n, k, count, low, high, same⟩ := short_element short (third.symm.trans value)
      exact bounded_of (by omega) (by omega) (by omega) same)
    have code := on₆ lane (by rw [e₅]; exact on) (sumAbove target x y) (sumBelow target x y)
      (by rw [keeps₅.1 (temp + 12) (by rw [mem_block]; omega)]; exact above) (by rw [keeps₅.1 (temp + 13) (by rw [mem_block]; omega)]; exact under)
    rw [code, on₅ lane (by rw [e₄]; exact on), ← fused]
    refine sticky_near target _ _ element short _ _ _ ?_ numbers others
    rw [← total, ← sum]
    rfl
  obtain ⟨r₇, run₇, on₇, keeps₇⟩ : ∃ r₇, Run (if sat then
        [.fop2 target .max (temp + 5) ⟨.vgpr (temp + 5), false⟩ ⟨.scalar (.lit 0), false⟩,
          .fop2 target .min (temp + 5) ⟨.vgpr (temp + 5), false⟩ ⟨.scalar (.lit 0x3f800000), false⟩] else []) r₆ r₇ ∧
      (∀ lane : Fin 64, r.exec[lane] = true → ∃ exact : Value,
        (if sat then Clamped (Exact.fma (element.value (r.vsrc lane a) 0) (element.value (r.vsrc lane b) 0) (element.value (r.vsrc lane c) 0)).value exact
          else exact = (Exact.fma (element.value (r.vsrc lane a) 0) (element.value (r.vsrc lane b) 0) (element.value (r.vsrc lane c) 0)).value) ∧
        element.roundOnce (F32.decode (r₇.vgpr (temp + 5))[lane]) = element.roundOnce exact) ∧
      Keeps r₆ r₇ [temp + 5] [] := by
    cases sat with
    | false => exact ⟨r₆, .nil _, fun lane on => ⟨_, rfl, (near lane on).same⟩, (Keeps.refl _).mono (by simp) (by simp)⟩
    | true =>
      obtain ⟨r₇, word, run, writes, clamps, keeps⟩ := float_saturate_expected target (temp + 5) (.vgpr (temp + 5)) r₆
      refine ⟨r₇, run, fun lane on => ?_, keeps⟩
      rw [writes.active lane (by rw [e₆]; exact on)]
      exact near_clamped (near lane on) (word_nonneg _) (clamps lane)
  have e₇ : r₇.exec = r.exec := (keeps₇.sameExec (by simp)).trans e₆
  obtain ⟨r₈, value, run₈, writes₈, rounds, keeps₈⟩ := store_element target element wide dst (temp + 5) (temp + 6) p r₇ free (by omega) (by omega)
  have before := (((((keeps₁.append keeps₂).append keeps₃).append keeps₄).append keeps₅).append keeps₆).append keeps₇
  refine ⟨r₈, value, run₁.append (run₂.append (run₃.append (run₄.append (run₅.append (run₆.append (run₇.append run₈)))))),
    fun lane => ?_, fun lane on => ?_, (before.append keeps₈).mono ?_ ?_⟩
  · rw [writes₈ lane, e₇, before.1 dst (by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_block]
      omega)]
  · obtain ⟨exact, clamped, same⟩ := on₇ lane on
    exact ⟨exact, clamped, store_once short (rounds lane) same⟩
  · intro index member
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or, mem_block] at member ⊢
    omega
  · intro index member
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or, mem_block] at member ⊢
    omega

set_option maxHeartbeats 800000 in
theorem divided_once (target : Target) (element : Element) (wide : element ≠ .f64) (sat : Bool) (dst : Nat) (a b : VSrc)
    (temp p : Nat) (r : Regs) (accurate : ApproximateDouble (device target)) (free : p + 4 ≤ vccReg) (dstApart : dst < temp ∨ temp + 28 ≤ dst)
    (apart : ∀ index : Nat, b = .vgpr index → index < temp ∨ temp + 28 ≤ index) :
    TypedResult (dividedOnce target element sat dst a b temp p) r dst ((List.range 28).map (temp + ·))
      ([vccReg, vccReg + 1] ++ (List.range 4).map (p + ·))
      fun lane value => element.Once sat (F64.exactDivision (element.value (r.vsrc lane a) 0) (element.value (r.vsrc lane b) 0)) value := by
  have vcc : @Eq ℕ vccReg 106 := rfl
  have exec_ : @Eq ℕ execReg 126 := rfl
  have below : ∀ index ∈ [p, p + 1, vccReg, vccReg + 1], index < execReg := fun index member => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    omega
  obtain ⟨r₁, run₁, on₁, keeps₁⟩ := widen_element target element temp a (.scalar (.lit 0)) r nofun
  obtain ⟨r₂, run₂, on₂, keeps₂⟩ := widen_element target element (temp + 2) b (.scalar (.lit 0)) r₁ nofun
  obtain ⟨r₃, run₃, on₃, -, keeps₃⟩ := exact_divide_expected target temp temp (temp + 2) (temp + 4) p r₂ (by omega) (by omega) (by omega)
    (by omega) accurate
  have e₁ : r₁.exec = r.exec := keeps₁.sameExec (by simp)
  have e₂ : r₂.exec = r.exec := (keeps₂.sameExec (by simp)).trans e₁
  have e₃ : r₃.exec = r.exec := (keeps₃.sameExec below).trans e₂
  have operand (lane : Fin 64) : r₁.vsrc lane b = r.vsrc lane b := keeps₁.sameSource b (fun index same inside => by
    have := apart index same
    simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
    omega) (by simp) lane
  have near : ∀ lane : Fin 64, r.exec[lane] = true → Near element
      (F64.exactDivision (element.value (r.vsrc lane a) 0) (element.value (r.vsrc lane b) 0)).value (F64.decode (r₃.vsrc64 lane (.vgpr temp))) := by
    intro lane on
    have first : F64.decode (r₂.vsrc64 lane (.vgpr temp)) = element.value (r.vsrc lane a) 0 :=
      (pairValue_keeps keeps₂ temp (by simp <;> omega) (by simp <;> omega) lane).trans (on₁ lane on)
    have second : F64.decode (r₂.vsrc64 lane (.vgpr (temp + 2))) = element.value (r.vsrc lane b) 0 :=
      (on₂ lane (by rw [e₁]; exact on)).trans (by rw [operand]; rfl)
    rw [on₃ lane (by rw [e₂]; exact on), first, second]
    exact quotient_near element wide _ _
  obtain ⟨r₄, run₄, on₄, keeps₄⟩ : ∃ r₄, Run (if sat then saturateDouble temp p else []) r₃ r₄ ∧
      (∀ lane : Fin 64, r.exec[lane] = true → ∃ exact : Value,
        (if sat then Clamped (F64.exactDivision (element.value (r.vsrc lane a) 0) (element.value (r.vsrc lane b) 0)).value exact
          else exact = (F64.exactDivision (element.value (r.vsrc lane a) 0) (element.value (r.vsrc lane b) 0)).value) ∧
        element.roundOnce (F64.decode (r₄.vsrc64 lane (.vgpr temp))) = element.roundOnce exact) ∧
      Keeps r₃ r₄ [temp, temp + 1] [p, p + 1] := by
    cases sat with
    | false => exact ⟨r₃, .nil _, fun lane on => ⟨_, rfl, (near lane on).same⟩, (Keeps.refl _).mono (by simp) (by simp)⟩
    | true =>
      obtain ⟨r₄, run, clamps, keeps⟩ := saturate_double temp p r₃ (by omega)
      exact ⟨r₄, run, fun lane on => near_clamped (near lane on) (fun _ _ => F64.finite_nonneg) (clamps lane (by rw [e₃]; exact on)), keeps⟩
  have e₄ : r₄.exec = r.exec := (keeps₄.sameExec fun index member => below index (by simp only [List.mem_cons, List.not_mem_nil, or_false] at member ⊢; omega)).trans e₃
  obtain ⟨r₅, value, run₅, writes₅, holds, keeps₅⟩ := narrow_once_expected target element dst temp p r₄ wide (by omega) (by omega)
  have before := ((keeps₁.append keeps₂).append keeps₃).append keeps₄
  refine ⟨r₅, value, run₁.append (run₂.append (run₃.append (run₄.append run₅))), fun lane => ?_, fun lane on => ?_, (before.append keeps₅).mono ?_ ?_⟩
  · rw [writes₅ lane, e₄, before.1 dst (by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_block]
      omega)]
  · obtain ⟨exact, clamped, same⟩ := on₄ lane on
    refine ⟨exact, clamped, (holds_once_iff element wide _ _).mpr ?_⟩
    exact ((holds_once_iff element wide _ _).mp (holds lane (by rw [e₄]; exact on))).trans same
  · intro index member
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or, mem_block] at member ⊢
    omega
  · intro index member
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or, mem_block] at member ⊢
    omega

/-! ### Rows -/

theorem constant_short {element : Element} (short : element = .f16 ∨ element = .bf16) (constant : FusedConstant) :
    element.value (element.constant constant).1 0 = constant.value := by
  rw [← constant_value element constant]
  rcases short with rfl | rfl <;> rfl

theorem once_row_expected : OnceRowExpected := by
  intro op target element sat temp p covers free accurate dst sources r count outside vector scalar
  have vcc : @Eq ℕ vccReg 106 := rfl
  have exec_ : @Eq ℕ execReg 126 := rfl
  rw [mem_block] at outside
  have vector (index : Nat) (member : VSrc.vgpr index ∈ sources) : index < temp ∨ temp + 28 ≤ index := by
    have := vector index member
    rw [mem_block] at this
    omega
  cases op with
  | div =>
    have wide : element ≠ .f64 := by rcases covers with rfl | rfl | ⟨-, rfl⟩ <;> nofun
    match sources, count with
    | [a, b], _ =>
      exact divided_once target element wide sat dst a b temp p r (accurate rfl) free (by omega) fun index same => vector index (by simp [same])
  | fused op =>
    have short : element = .f16 ∨ element = .bf16 := by
      rcases covers with h | h | ⟨h, -⟩
      · exact .inl h
      · exact .inr h
      · cases h
    have run (a b c : VSrc) (apart : ∀ source ∈ [a, b, c], ∀ index : Nat, source = .vgpr index → index < temp ∨ temp + 28 ≤ index) :=
      fused_once target element short sat dst a b c temp p r (by omega) (by omega) fun source member index same => by
        have := apart source member index same
        omega
    have widen {code : List Instr} {result : Fin 64 → Word → Prop}
        (typed : TypedResult code r dst ((List.range 14).map (temp + ·)) ((List.range 4).map (p + ·)) result) :
        TypedResult code r dst ((List.range 28).map (temp + ·)) ([vccReg, vccReg + 1] ++ (List.range 4).map (p + ·)) result := by
      obtain ⟨r', value, run, writes, holds, keeps⟩ := typed
      exact ⟨r', value, run, writes, holds, keeps.mono
        (List.cons_subset_cons _ (List.map_subset _ (List.range_subset.mpr (by decide)))) (List.subset_append_right _ _)⟩
    have rewrite {code : List Instr} {first second : Fin 64 → Exact} (same : ∀ lane, first lane = second lane)
        (typed : TypedResult code r dst ((List.range 28).map (temp + ·)) ([vccReg, vccReg + 1] ++ (List.range 4).map (p + ·))
          fun lane value => element.Once sat (first lane) value) :
        TypedResult code r dst ((List.range 28).map (temp + ·)) ([vccReg, vccReg + 1] ++ (List.range 4).map (p + ·))
          fun lane value => element.Once sat (second lane) value := by
      rwa [show first = second from funext same] at typed
    have constant (c : FusedConstant) (lane : Fin 64) : element.value (r.vsrc lane (.scalar (.lit (element.constant c).1))) 0 = c.value :=
      constant_short short c
    cases op with
    | fma =>
      match sources, count with
      | [a, b, c], _ => exact widen (run a b c fun source member index same => vector index (same ▸ member))
    | add =>
      match sources, count with
      | [a, b], _ =>
        refine rewrite (fun lane => ?_) (widen (run a (.scalar (.lit (element.constant .one).1)) b fun source member index same => by
          subst same; exact vector index (by simpa using member)))
        rw [constant]
        exact fused_exact .add _ _ .nan
    | sub =>
      match sources, count with
      | [a, b], _ =>
        refine rewrite (fun lane => ?_) (widen (run b (.scalar (.lit (element.constant .minusOne).1)) a fun source member index same => by
          subst same; exact vector index (by simpa [or_comm] using member)))
        rw [constant]
        exact fused_exact .sub _ _ .nan
    | mul =>
      match sources, count with
      | [a, b], _ =>
        refine rewrite (fun lane => ?_) (widen (run a b (.scalar (.lit (element.constant .minusZero).1)) fun source member index same => by
          subst same; exact vector index (by simpa using member)))
        rw [constant]
        exact fused_exact .mul _ _ .nan

theorem pair_divide_expected : PairDivideExpected := by
  intro target sat dst hold temp p a b r accurate free hold₁ dstApart vector scalar
  have vcc : @Eq ℕ vccReg 106 := rfl
  have exec_ : @Eq ℕ execReg 126 := rfl
  obtain ⟨r', low, high, run, writesLow, writesHigh, values, keeps⟩ := pair_row_expected _ _ _ _ _
    (once_row_expected .div target .f32 sat temp p (.inr (.inr ⟨rfl, rfl⟩)) free fun _ => accurate)
    (fun index member => by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_block] at member
      omega)
    dst hold [a.1, b.1] [a.2, b.2] r rfl rfl (by rw [mem_block]; omega) (by rw [mem_block]; omega) (by rw [mem_block]; omega)
    (by rw [mem_block]; omega) (by omega)
    (fun index member => by
      have := vector index (by simpa using member)
      rw [mem_block]
      omega)
    (fun index member => scalar index (by simpa using member))
  refine ⟨r', low, high, run, writesLow, writesHigh, fun lane on upper => ?_, keeps⟩
  cases upper
  · exact (values lane on).1
  · exact (values lane on).2

/-! ### Two halves -/

theorem short_once (element : Element) (short : element = .f16 ∨ element = .bf16) (sat : Bool) (result : Exact) (a b : Word)
    (same : half a false = half b false) (once : element.Once sat result a) : element.Once sat result b := by
  obtain ⟨exact, clamped, holds⟩ := once
  refine ⟨exact, clamped, ?_⟩
  rcases short with rfl | rfl <;> simpa only [Element.HoldsOnce, same] using holds

/-- One of the three shifts. -/
theorem shift_step (dst : Nat) (source : VSrc) (r : Regs) :
    ∃ r', Run [.vop2 .lshrrev dst (.scalar (.lit 16)) source] r r' ∧
      (∀ lane : Fin 64, r.exec[lane] = true → (r'.vgpr dst)[lane] = r.vsrc lane source >>> 16) ∧ Keeps r r' [dst] [] := by
  obtain ⟨r', run, writes, keeps⟩ := vector_step (r := r) (instr := .vop2 .lshrrev dst (.scalar (.lit 16)) source)
    (value := fun lane => r.vsrc lane source >>> 16) fun _ => rfl
  exact ⟨r', run, fun lane on => writes.active lane on, keeps⟩

theorem packed_once_expected : PackedOnceExpected := by
  intro op target element sat dst hold temp p sources r short free accurate count order dstApart vector scalar
  have vcc : @Eq ℕ vccReg 106 := rfl
  have exec_ : @Eq ℕ execReg 126 := rfl
  have row := once_row_expected op target element sat temp p (by rcases short with h | h <;> simp [OnceOp.Covers, h]) free accurate
  have sregs : ∀ index : Nat, index ∈ [vccReg, vccReg + 1] ++ (List.range 4).map (p + ·) → index < execReg := fun index member => by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_block] at member
    omega
  obtain ⟨r₁, run₁, shift₁, keeps₁⟩ := shift_step (hold + 2) (sources.getD 0 (.scalar (.lit 0))) r
  obtain ⟨r₂, run₂, shift₂, keeps₂⟩ := shift_step (hold + 3) (sources.getD 1 (.scalar (.lit 0))) r₁
  obtain ⟨r₃, run₃, shift₃, keeps₃⟩ := shift_step (hold + 4) (sources.getD 2 (.scalar (.lit 0))) r₂
  have e₁ : r₁.exec = r.exec := keeps₁.sameExec (by simp)
  have e₂ : r₂.exec = r.exec := (keeps₂.sameExec (by simp)).trans e₁
  have e₃ : r₃.exec = r.exec := (keeps₃.sameExec (by simp)).trans e₂
  have kept {q : Regs} {v : List Nat} (keeps : Keeps r q v []) (inside : ∀ index ∈ v, hold ≤ index ∧ index < temp + 28) (source : VSrc)
      (member : source ∈ sources) (lane : Fin 64) : q.vsrc lane source = r.vsrc lane source :=
    keeps.sameSource source (fun index same here => by
      have := inside index here
      have := vector index (same ▸ member)
      omega) (by simp) lane
  have kept₁ := kept keeps₁ (by simp; omega)
  have kept₂ := kept ((keeps₁.append keeps₂).mono (fun _ => id) (by simp)) (by simp; omega)
  have kept₃ := kept (((keeps₁.append keeps₂).append keeps₃).mono (fun _ => id) (by simp)) (by simp; omega)
  obtain ⟨r₄, low, run₄, writes₄, holds₄, keeps₄⟩ := row hold sources r₃ count (by rw [mem_block]; omega)
    (fun index member => by have := vector index member; rw [mem_block]; omega) scalar
  have e₄ : r₄.exec = r.exec := (keeps₄.sameExec sregs).trans e₃
  set shifted := ((List.range 3).map (VSrc.vgpr <| hold + 2 + ·)).take sources.length with uppers
  have arity : op.arity = 2 ∨ op.arity = 3 := by rcases op with (_ | _ | _ | _) | _ <;> simp [OnceOp.arity]
  have members : ∀ source ∈ shifted, ∃ k : Nat, k < 3 ∧ source = .vgpr (hold + 2 + k) := fun source member => by
    obtain ⟨k, small, same⟩ := List.mem_map.mp (List.mem_of_mem_take member)
    exact ⟨k, List.mem_range.mp small, same.symm⟩
  obtain ⟨r₅, high, run₅, writes₅, holds₅, keeps₅⟩ := row (hold + 1) shifted r₄ (by rw [uppers, List.length_take]; simp; omega)
    (by rw [mem_block]; omega)
    (fun index member => by
      obtain ⟨k, small, same⟩ := members _ member
      have same : index = hold + 2 + k := VSrc.vgpr.inj same
      rw [mem_block]; omega)
    (fun index member => by
      obtain ⟨k, small, same⟩ := members _ member
      cases same)
  have e₅ : r₅.exec = r.exec := (keeps₅.sameExec sregs).trans e₄
  obtain ⟨r₆, run₆, writes₆, keeps₆⟩ := vector_step (r := r₅) (instr := .vop2 .and hold (.scalar (.lit 0xffff)) (.vgpr hold))
    (value := fun lane => VOp2.and.eval 0xffff (r₅.vgpr hold)[lane]) fun _ => rfl
  have e₆ : r₆.exec = r.exec := (keeps₆.sameExec (by simp)).trans e₅
  obtain ⟨r₇, run₇, writes₇, keeps₇⟩ := vector_step (r := r₆)
    (instr := .vop3 .lshlOr dst (.vgpr (hold + 1)) (.scalar (.lit 16)) (.vgpr hold))
    (value := fun lane => VOp3.lshlOr.eval (r₆.vgpr (hold + 1))[lane] 16 (r₆.vgpr hold)[lane]) fun _ => rfl
  have before := ((((keeps₁.append keeps₂).append keeps₃).append keeps₄).append keeps₅).append keeps₆
  have result : ∀ lane : Fin 64, r.exec[lane] = true → (r₇.vgpr dst)[lane] = VOp3.lshlOr.eval (high lane) 16 (VOp2.and.eval 0xffff (low lane)) := by
    intro lane on
    rw [writes₇.active lane (by rw [e₆]; exact on), keeps₆.1 (hold + 1) (by simp), writes₅.active lane (by rw [e₄]; exact on),
      writes₆.active lane (by rw [e₅]; exact on), keeps₅.1 hold (by rw [List.mem_cons, mem_block]; omega),
      writes₄.active lane (by rw [e₃]; exact on)]
  have firstShift (lane : Fin 64) (on : r.exec[lane] = true) : r₄.vsrc lane (.vgpr (hold + 2)) = r.vsrc lane (sources.getD 0 (.scalar (.lit 0))) >>> 16 := by
    change (r₄.vgpr (hold + 2))[lane] = _
    rw [keeps₄.1 (hold + 2) (by rw [List.mem_cons, mem_block]; omega), keeps₃.1 (hold + 2) (by simp), keeps₂.1 (hold + 2) (by simp), shift₁ lane on]
  have secondShift (lane : Fin 64) (on : r.exec[lane] = true) : r₄.vsrc lane (.vgpr (hold + 3)) = r₁.vsrc lane (sources.getD 1 (.scalar (.lit 0))) >>> 16 := by
    change (r₄.vgpr (hold + 3))[lane] = _
    rw [keeps₄.1 (hold + 3) (by rw [List.mem_cons, mem_block]; omega), keeps₃.1 (hold + 3) (by simp), shift₂ lane (by rw [e₁]; exact on)]
  have thirdShift (lane : Fin 64) (on : r.exec[lane] = true) : r₄.vsrc lane (.vgpr (hold + 4)) = r₂.vsrc lane (sources.getD 2 (.scalar (.lit 0))) >>> 16 := by
    change (r₄.vgpr (hold + 4))[lane] = _
    rw [keeps₄.1 (hold + 4) (by rw [List.mem_cons, mem_block]; omega), shift₃ lane (by rw [e₂]; exact on)]
  have shiftedWords (lane : Fin 64) (on : r.exec[lane] = true) : shifted.map (r₄.vsrc lane) = sources.map fun source => r.vsrc lane source >>> 16 := by
    have first := firstShift lane on
    have second := secondShift lane on
    have third := thirdShift lane on
    rcases arity with two | three
    · obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp (count.trans two)
      replace second : _ = r₁.vsrc lane b >>> 16 := second
      rw [kept₁ b (by simp) lane] at second
      change [_, _] = [_, _]
      exact congrArg₂ (fun x y => [x, y]) first second
    · obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.mp (count.trans three)
      replace second : _ = r₁.vsrc lane b >>> 16 := second
      rw [kept₁ b (by simp) lane] at second
      replace third : _ = r₂.vsrc lane c >>> 16 := third
      rw [kept₂ c (by simp) lane] at third
      change [_, _, _] = [_, _, _]
      exact congrArg₂ List.cons first (congrArg₂ (fun x y => [x, y]) second third)
  refine ⟨r₇, fun lane => (r₇.vgpr dst)[lane], run₁.append (run₂.append (run₃.append (run₄.append (run₅.append (run₆.append run₇))))),
    fun lane => ?_, fun lane on upper => ?_, (before.append keeps₇).mono ?_ ?_⟩
  · cases on : r.exec[lane] with
    | true => rfl
    | false =>
      have := writes₇ lane
      rw [e₆, on, before.1 dst fun member => by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_block] at member
        omega] at this
      exact this
  · obtain ⟨joinedLow, joinedHigh⟩ := joined_halves (low lane) (high lane)
    simp only [result lane on]
    cases upper with
    | false =>
      have holds : element.Once sat (op.exact ((sources.map (r₃.vsrc lane)).map (element.value · 0))) (low lane) := holds₄ lane (by rw [e₃]; exact on)
      rw [List.map_congr_left fun source member => kept₃ source member lane, List.map_map] at holds
      exact short_once element short sat _ _ _ joinedLow.symm holds
    | true =>
      have holds : element.Once sat (op.exact ((shifted.map (r₄.vsrc lane)).map (element.value · 0))) (high lane) := holds₅ lane (by rw [e₄]; exact on)
      rw [shiftedWords lane on, List.map_map] at holds
      exact short_once element short sat _ _ _ joinedHigh.symm holds
  · intro index member
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_block] at member ⊢
    omega
  · intro index member
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or, mem_block] at member ⊢
    omega

end AMDGPU.Lowering.Rows
