import AMDGPU.Lowering.Instr.ClusterRowsSpec
import AMDGPU.Lowering.Instr.Divide
import AMDGPU.Lowering.Instr.LaneSteps
import AMDGPU.Lowering.Instr.LaunchRows

/-! Proofs for the cluster registers. -/

namespace AMDGPU.Lowering.Rows

theorem shift_range (c : Nat) (two : 2 ≤ c) : 0 < quotientShift c ∧ c ≤ 2 ^ quotientShift c ∧ 2 ^ quotientShift c < 2 * c := by
  rw [quotientShift, ite_eq_right (by omega)]
  have some_ : c - 1 ≠ 0 := by omega
  have low := Nat.log2_self_le some_
  have high := @Nat.lt_log2_self (c - 1)
  rw [Nat.pow_succ] at high ⊢
  omega

/-- Division by the factor is exact below `2 ^ 32`. -/
theorem factor_quotient (c n : Nat) (two : 2 ≤ c) (small : c < 2 ^ 32) (range : n < 2 ^ 32) :
    (quotientFactor c).toNat = (2 ^ (32 + quotientShift c) + c - 1) / c - 2 ^ 32 ∧
      ((n - n * (quotientFactor c).toNat / 2 ^ 32) / 2 + n * (quotientFactor c).toNat / 2 ^ 32) / 2 ^ (quotientShift c - 1) = n / c ∧
      n * (quotientFactor c).toNat / 2 ^ 32 ≤ n := by
  obtain ⟨some_, above, below⟩ := shift_range c two
  obtain ⟨s, shift⟩ : ∃ s, quotientShift c = s + 1 := ⟨_, (Nat.sub_add_cancel some_).symm⟩
  rw [quotientFactor]
  rw [shift] at above below ⊢
  rw [Nat.add_sub_cancel]
  generalize power : 2 ^ (s + 1) = P at above below
  have whole : 2 ^ (32 + (s + 1)) = 2 ^ 32 * P := by rw [Nat.pow_add, power]
  have half : P = 2 * 2 ^ s := by rw [← power, Nat.pow_succ]; omega
  rw [whole]
  generalize factor : (2 ^ 32 * P + c - 1) / c = M
  have positive : 0 < c := by omega
  have lower : 2 ^ 32 * P ≤ c * M := by
    have := Nat.lt_div_mul_add (a := 2 ^ 32 * P + c - 1) positive
    rw [factor, Nat.mul_comm M c] at this
    omega
  have upper : c * M ≤ 2 ^ 32 * P + c - 1 := by
    rw [← factor]
    exact Nat.mul_div_le _ _
  have least : 2 ^ 32 ≤ M := by
    by_contra less
    have : c * M ≤ c * (2 ^ 32 - 1) := Nat.mul_le_mul_left _ (by omega)
    have : 2 ^ 32 * c ≤ 2 ^ 32 * P := Nat.mul_le_mul_left _ above
    omega
  have most : M < 2 ^ 33 := by
    by_contra more
    have : c * 2 ^ 33 ≤ c * M := Nat.mul_le_mul_left _ (by omega)
    omega
  have value : (BitVec.ofNat 32 (M - 2 ^ 32)).toNat = M - 2 ^ 32 := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  rw [value]
  obtain ⟨m, rfl⟩ : ∃ m, M = 2 ^ 32 + m := ⟨M - 2 ^ 32, by omega⟩
  rw [Nat.add_sub_cancel_left]
  have fewer : n * m / 2 ^ 32 ≤ n := by
    refine Nat.div_le_of_le_mul ?_
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_right _ (by omega)
  refine ⟨rfl, ?_, fewer⟩
  have sum : (n - n * m / 2 ^ 32) / 2 + n * m / 2 ^ 32 = (n + n * m / 2 ^ 32) / 2 := by omega
  have product : n + n * m / 2 ^ 32 = n * (2 ^ 32 + m) / 2 ^ 32 := by
    rw [Nat.mul_add, Nat.add_comm (n * 2 ^ 32), Nat.add_mul_div_right _ _ (by omega), Nat.add_comm]
  rw [sum, Nat.div_div_eq_div_mul, ← half, product, Nat.div_div_eq_div_mul]
  generalize total : 2 ^ 32 + m = M at *
  have split := Nat.div_add_mod n c
  have rest := Nat.mod_lt n positive
  generalize n / c = q at *
  generalize n % c = e at *
  refine Nat.div_eq_of_lt_le ?_ ?_
  · calc q * (2 ^ 32 * P) ≤ q * (c * M) := Nat.mul_le_mul_left _ lower
      _ = c * q * M := by ring
      _ ≤ n * M := Nat.mul_le_mul_right _ (by omega)
  · refine Nat.lt_of_mul_lt_mul_left (a := c) ?_
    have first : c * (n * M) ≤ n * (2 ^ 32 * P + c - 1) := by
      calc c * (n * M) = n * (c * M) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ upper
    have second : n * (c - 1) < 2 ^ 32 * P :=
      calc n * (c - 1) ≤ 2 ^ 32 * (c - 1) := Nat.mul_le_mul_right _ (by omega)
        _ < 2 ^ 32 * P := by omega
    have third : n * (2 ^ 32 * P + c - 1) = n * (2 ^ 32 * P) + n * (c - 1) := by
      rw [Nat.add_sub_assoc (by omega), Nat.mul_add]
    have fourth : (n + 1) * (2 ^ 32 * P) ≤ c * (q + 1) * (2 ^ 32 * P) := Nat.mul_le_mul_right _ (by
      rw [Nat.mul_add]
      omega)
    rw [Nat.add_mul, Nat.one_mul] at fourth
    rw [← Nat.mul_assoc c (q + 1)]
    omega

/-- What `divideConstant` computes for `c` from 2 on. -/
def quotientWord (c : Nat) (n : Word) : Word :=
  VOp2.lshrrev.eval (BitVec.ofNat 32 (quotientShift c - 1))
    (VOp2.lshrrev.eval 1 (n - VOp2.mulHiU32.eval (quotientFactor c) n) + VOp2.mulHiU32.eval (quotientFactor c) n)

theorem shifted_word (amount word : Word) (small : amount.toNat < 32) :
    (VOp2.lshrrev.eval amount word).toNat = word.toNat / 2 ^ amount.toNat := by
  change (word >>> (amount.toNat % 32)).toNat = _
  rw [Nat.mod_eq_of_lt small, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem quotient_word (c : Nat) (n : Word) (two : 2 ≤ c) (small : c < 2 ^ 32) : (quotientWord c n).toNat = n.toNat / c := by
  obtain ⟨-, exact_, fewer⟩ := factor_quotient c n.toNat two small n.isLt
  obtain ⟨-, -, below⟩ := shift_range c two
  have high : (VOp2.mulHiU32.eval (quotientFactor c) n).toNat = n.toNat * (quotientFactor c).toNat / 2 ^ 32 := by
    rw [Nat.mul_comm]
    exact (Ops.wide_multiply_expected (quotientFactor c) n).1
  have inside : (VOp2.mulHiU32.eval (quotientFactor c) n).toNat ≤ n.toNat := by rw [high]; exact fewer
  rw [quotientWord]
  revert high inside
  generalize VOp2.mulHiU32.eval (quotientFactor c) n = h
  intro high inside
  have least : quotientShift c - 1 < 32 := by
    by_contra more
    have : 2 ^ 33 ≤ 2 ^ quotientShift c := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have amount : (BitVec.ofNat 32 (quotientShift c - 1)).toNat = quotientShift c - 1 := by
    rw [BitVec.toNat_ofNat]
    omega
  have bound := n.isLt
  have half : (VOp2.lshrrev.eval 1 (n - h)).toNat = (n.toNat - h.toNat) / 2 := by
    rw [shifted_word 1 _ (by decide), BitVec.toNat_sub_of_le inside]
    rfl
  rw [shifted_word _ _ (by omega), amount, BitVec.toNat_add, half, ← exact_, ← high]
  congr 1
  exact Nat.mod_eq_of_lt (by omega)

def clusterSteps (c t : Nat) : List LaneStep :=
  if c ≤ 1 then [.one (.vop1 .mov (t + 1) (.vgpr t)) (t + 1) fun view => view.word t]
  else [.one (.vop1 .mov (t + 2) (.scalar (.lit (quotientFactor c)))) (t + 2) fun _ => quotientFactor c,
    .one (.vop2 .mulHiU32 (t + 2) (.vgpr (t + 2)) (.vgpr t)) (t + 2) fun view => VOp2.mulHiU32.eval (view.word (t + 2)) (view.word t),
    .one (.vop2 .subU32 (t + 3) (.vgpr t) (.vgpr (t + 2))) (t + 3) fun view => view.word t - view.word (t + 2),
    .one (.vop2 .lshrrev (t + 3) (.scalar (.lit 1)) (.vgpr (t + 3))) (t + 3) fun view => VOp2.lshrrev.eval 1 (view.word (t + 3)),
    .one (.vop2 .addU32 (t + 3) (.vgpr (t + 3)) (.vgpr (t + 2))) (t + 3) fun view => view.word (t + 3) + view.word (t + 2),
    .one (.vop2 .lshrrev (t + 1) (.scalar (.lit (BitVec.ofNat 32 (quotientShift c - 1)))) (.vgpr (t + 3))) (t + 1)
      fun view => VOp2.lshrrev.eval (BitVec.ofNat 32 (quotientShift c - 1)) (view.word (t + 3))]

theorem divide_constant (c t : Nat) (some_ : 0 < c) (small : c < 2 ^ 32) (r : Regs) :
    ∃ r', Run (divideConstant c t) r r' ∧
      (∀ lane : Fin 64, r.exec[lane] = true → (r'.vgpr (t + 1))[lane].toNat = (r.vgpr t)[lane].toNat / c) ∧
      (∀ lane : Fin 64, r.exec[lane] = false → ∀ index, (r'.vgpr index)[lane] = (r.vgpr index)[lane]) ∧
      Keeps r r' [t + 1, t + 2, t + 3] [] := by
  by_cases one : c ≤ 1
  · obtain rfl : c = 1 := by omega
    obtain ⟨r', run, active, off, keeps⟩ := lanes_plain (clusterSteps 1 t) (by
      simp only [clusterSteps, Nat.le_refl, ite_true, List.mem_singleton, forall_eq]
      exact fun _ _ => rfl) rfl r
    refine ⟨r', run, fun lane on => ?_, off, keeps.mono (by simp [clusterSteps, LaneStep.words]) (by simp [clusterSteps, LaneStep.pairs])⟩
    have := congrArg (fun view => view.word (t + 1)) (active lane on)
    rw [Nat.div_one]
    refine congrArg BitVec.toNat (this.trans ?_)
    simp [clusterSteps, runLanes, LaneStep.apply, viewOf]
  · obtain ⟨r', run, active, off, keeps⟩ := lanes_plain (clusterSteps c t) (by
      simp only [clusterSteps, one, ite_false, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩)
      (by simp [clusterSteps, one, LaneStep.pairs]) r
    have code : (clusterSteps c t).map LaneStep.instr = divideConstant c t := by
      simp only [clusterSteps, divideConstant, one, ite_false]
      rfl
    refine ⟨r', code ▸ run, fun lane on => ?_, off,
      keeps.mono (by simp [clusterSteps, one, LaneStep.words]) (by simp [clusterSteps, one, LaneStep.pairs])⟩
    have := congrArg (fun view => view.word (t + 1)) (active lane on)
    have value : (r'.vgpr (t + 1))[lane] = quotientWord c (r.vgpr t)[lane] := by
      refine this.trans ?_
      simp [clusterSteps, one, runLanes, LaneStep.apply, viewOf, quotientWord]
    rw [value]
    exact quotient_word c _ (by omega) small

/-- A word that is below a constant is its own remainder. -/
theorem remainder_constant (c t : Nat) (some_ : 0 < c) (small : c < 2 ^ 32) (r : Regs) :
    ∃ r', Run (remainderConstant c t) r r' ∧
      (∀ lane : Fin 64, r.exec[lane] = true → (r'.vgpr (t + 1))[lane].toNat = (r.vgpr t)[lane].toNat % c) ∧
      Keeps r r' [t + 1, t + 2, t + 3] [] := by
  obtain ⟨r₁, run₁, quotient, -, keeps₁⟩ := divide_constant c t some_ small r
  have exec : r₁.exec = r.exec := keeps₁.sameExec (by simp)
  obtain ⟨r₂, run₂, active, -, keeps₂⟩ := lanes_plain
    [.one (.vop1 .mov (t + 2) (.scalar (.lit (BitVec.ofNat 32 c)))) (t + 2) fun _ => BitVec.ofNat 32 c,
      .one (.vop2 .mulLoU32 (t + 2) (.vgpr (t + 2)) (.vgpr (t + 1))) (t + 2) fun view => view.word (t + 2) * view.word (t + 1),
      .one (.vop2 .subU32 (t + 1) (.vgpr t) (.vgpr (t + 2))) (t + 1) fun view => view.word t - view.word (t + 2)] (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩) rfl r₁
  refine ⟨r₂, run₁.append run₂, fun lane on => ?_, (keeps₁.append keeps₂).mono ?_ (by simp [LaneStep.pairs])⟩
  · have value : (r₂.vgpr (t + 1))[lane] = (r₁.vgpr t)[lane] - BitVec.ofNat 32 c * (r₁.vgpr (t + 1))[lane] := by
      refine (congrArg (fun view => view.word (t + 1)) (active lane (by rw [exec]; exact on))).trans ?_
      simp [runLanes, LaneStep.apply, viewOf]
    rw [value, keeps₁.1 t (by simp)]
    have quotient := quotient lane on
    generalize (r₁.vgpr (t + 1))[lane] = q at quotient ⊢
    generalize (r.vgpr t)[lane] = n at quotient ⊢
    have split := Nat.div_add_mod n.toNat c
    have := n.isLt
    rw [← quotient] at split
    have product : (BitVec.ofNat 32 c * q).toNat = c * q.toNat := by
      rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
      exact Nat.mod_eq_of_lt (by omega)
    rw [BitVec.toNat_sub_of_le (by change _ ≤ n.toNat; omega), product]
    omega
  · simp [LaneStep.words]

theorem cluster_rank_expected : ClusterRankExpected := by
  rintro ⟨x, y, z⟩ ⟨p, q, s⟩ ⟨someX, someY, someZ, -⟩
  have a := Nat.mod_lt p someX
  have b := Nat.mod_lt q someY
  have c := Nat.mod_lt s someZ
  simp only [ClusterRegister.value, GridAxis.of] at a b c ⊢
  generalize p % x = a' at *
  generalize q % y = b' at *
  generalize s % z = c' at *
  have inner : (a' + x * (b' + y * c')) / x = b' + y * c' := by
    rw [Nat.add_mul_div_left _ _ someX, Nat.div_eq_of_lt a, Nat.zero_add]
  refine ⟨?_, ?_, ?_, ?_, fun one => ⟨?_, fun axis => ?_⟩⟩
  · have : b' + y * c' + 1 ≤ y * z := by
      have : y * (c' + 1) ≤ y * z := Nat.mul_le_mul_left _ c
      rw [Nat.mul_add] at this
      omega
    have := Nat.mul_le_mul_left x this
    rw [Nat.mul_add] at this
    rw [Nat.mul_assoc]
    omega
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a]
  · rw [inner, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b]
  · rw [← Nat.div_div_eq_div_mul, inner, Nat.add_mul_div_left _ _ someY, Nat.div_eq_of_lt b, Nat.zero_add]
  · cases one
    omega
  · cases one
    cases axis <;> exact Nat.div_one _

theorem join_ranks (x y dst t : Nat) (r : Regs) :
    ∃ r', Run [.vop1 .mov (t + 2) (.scalar (.lit (BitVec.ofNat 32 y))),
          .vop2 .mulLoU32 (t + 9) (.vgpr (t + 2)) (.vgpr (t + 9)),
          .vop2 .addU32 (t + 5) (.vgpr (t + 5)) (.vgpr (t + 9)),
          .vop1 .mov (t + 2) (.scalar (.lit (BitVec.ofNat 32 x))),
          .vop2 .mulLoU32 (t + 5) (.vgpr (t + 2)) (.vgpr (t + 5)),
          .vop2 .addU32 dst (.vgpr (t + 1)) (.vgpr (t + 5))] r r' ∧
      (∀ lane : Fin 64, r.exec[lane] = true → (r'.vgpr dst)[lane] = (r.vgpr (t + 1))[lane] +
        BitVec.ofNat 32 x * ((r.vgpr (t + 5))[lane] + BitVec.ofNat 32 y * (r.vgpr (t + 9))[lane])) ∧
      (∀ lane : Fin 64, r.exec[lane] = false → ∀ index, (r'.vgpr index)[lane] = (r.vgpr index)[lane]) ∧
      Keeps r r' [t + 2, t + 9, t + 5, t + 2, t + 5, dst] [] := by
  obtain ⟨r', run, active, off, keeps⟩ := lanes_plain
    [.one (.vop1 .mov (t + 2) (.scalar (.lit (BitVec.ofNat 32 y)))) (t + 2) fun _ => BitVec.ofNat 32 y,
      .one (.vop2 .mulLoU32 (t + 9) (.vgpr (t + 2)) (.vgpr (t + 9))) (t + 9) fun view => view.word (t + 2) * view.word (t + 9),
      .one (.vop2 .addU32 (t + 5) (.vgpr (t + 5)) (.vgpr (t + 9))) (t + 5) fun view => view.word (t + 5) + view.word (t + 9),
      .one (.vop1 .mov (t + 2) (.scalar (.lit (BitVec.ofNat 32 x)))) (t + 2) fun _ => BitVec.ofNat 32 x,
      .one (.vop2 .mulLoU32 (t + 5) (.vgpr (t + 2)) (.vgpr (t + 5))) (t + 5) fun view => view.word (t + 2) * view.word (t + 5),
      .one (.vop2 .addU32 dst (.vgpr (t + 1)) (.vgpr (t + 5))) dst fun view => view.word (t + 1) + view.word (t + 5)] (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩) rfl r
  refine ⟨r', run, fun lane on => ?_, off, keeps⟩
  refine (congrArg (fun view => view.word dst) (active lane on)).trans ?_
  simp [runLanes, LaneStep.apply, viewOf]

theorem rank_word (x y : Nat) (a b c : Word) (fits : a.toNat + x * (b.toNat + y * c.toNat) < 2 ^ 32) (smallX : x < 2 ^ 32)
    (smallY : y < 2 ^ 32) (some_ : 0 < x) :
    (a + BitVec.ofNat 32 x * (b + BitVec.ofNat 32 y * c)).toNat = a.toNat + x * (b.toNat + y * c.toNat) := by
  have inner : b.toNat + y * c.toNat ≤ x * (b.toNat + y * c.toNat) := Nat.le_mul_of_pos_left _ some_
  have first : (BitVec.ofNat 32 y * c).toNat = y * c.toNat := by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt smallY]
    exact Nat.mod_eq_of_lt (by omega)
  have second : (b + BitVec.ofNat 32 y * c).toNat = b.toNat + y * c.toNat := by
    rw [BitVec.toNat_add, first]
    exact Nat.mod_eq_of_lt (by omega)
  have third : (BitVec.ofNat 32 x * (b + BitVec.ofNat 32 y * c)).toNat = x * (b.toNat + y * c.toNat) := by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt smallX, second]
    exact Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_add, third]
  exact Nat.mod_eq_of_lt fits

theorem written {r r' : Regs} {dst : Nat} (off : ∀ lane : Fin 64, r.exec[lane] = false → (r'.vgpr dst)[lane] = (r.vgpr dst)[lane]) :
    Writes r r' dst fun lane => (r'.vgpr dst)[lane] := by
  intro lane
  by_cases on : r.exec[lane] = true
  · rw [ite_eq_left on]
  · rw [ite_eq_right on]
    exact off lane (Bool.eq_false_iff.mpr on)

theorem load_argument_word (r : Regs) (id into value : Nat) (held : (r.sgpr id).toNat = value) : ∃ r' : Regs,
    Run [.vop1 .mov into (.scalar (.reg id))] r r' ∧
      (∀ lane : Fin 64, r.exec[lane] = true → (r'.vgpr into)[lane].toNat = value) ∧ Keeps r r' [into] [] := by
  obtain ⟨r', run, writes, keeps⟩ := vector_step (r := r) (instr := .vop1 .mov into (.scalar (.reg id)))
    (value := fun _ => r.sgpr id) fun _ => rfl
  exact ⟨r', run, fun lane on => by rw [writes.active lane on, held], keeps⟩

/-- The three places inside the cluster, in `v(t+1)`, `v(t+5)` and `v(t+9)`. -/
theorem inner_places (size position : Dim3) (id t : Nat) (sizes : ClusterSize size) (r : Regs)
    (held : ∀ axis : GridAxis, (r.sgpr (id + axis.index)).toNat = axis.of position) : ∃ r' : Regs,
    Run ([.vop1 .mov t (.scalar (.reg (id + GridAxis.index .x)))] ++ ([.vop1 .mov (t + 4) (.scalar (.reg (id + GridAxis.index .y)))] ++
      ([.vop1 .mov (t + 8) (.scalar (.reg (id + GridAxis.index .z)))] ++
        (remainderConstant size.x t ++ (remainderConstant size.y (t + 4) ++ remainderConstant size.z (t + 8)))))) r r' ∧
      (∀ lane : Fin 64, r.exec[lane] = true → (r'.vgpr (t + 1))[lane].toNat = position.x % size.x ∧
        (r'.vgpr (t + 5))[lane].toNat = position.y % size.y ∧ (r'.vgpr (t + 9))[lane].toNat = position.z % size.z) ∧
      Keeps r r' ((List.range 12).map (t + ·)) [] := by
  obtain ⟨someX, someY, someZ, small⟩ := sizes
  have xy : size.x * size.y ≤ size.x * size.y * size.z := Nat.le_mul_of_pos_right _ someZ
  have belowX : size.x < 2 ^ 32 := by have := Nat.le_mul_of_pos_right size.x someY; omega
  have belowY : size.y < 2 ^ 32 := by have := Nat.le_mul_of_pos_left size.y someX; omega
  have belowZ : size.z < 2 ^ 32 := by have := Nat.le_mul_of_pos_left size.z (Nat.mul_pos someX someY); omega
  obtain ⟨r₁, run₁, loadX, keeps₁⟩ := load_argument_word r _ t _ (held .x)
  obtain ⟨r₂, run₂, loadY, keeps₂⟩ := load_argument_word r₁ (id + GridAxis.index .y) (t + 4) _ (by rw [keeps₁.2 _ List.not_mem_nil])
  obtain ⟨r₃, run₃, loadZ, keeps₃⟩ := load_argument_word r₂ (id + GridAxis.index .z) (t + 8) _
    (by rw [keeps₂.2 _ List.not_mem_nil, keeps₁.2 _ List.not_mem_nil])
  obtain ⟨r₄, run₄, innerX, keeps₄⟩ := remainder_constant size.x t someX belowX r₃
  obtain ⟨r₅, run₅, innerY, keeps₅⟩ := remainder_constant size.y (t + 4) someY belowY r₄
  obtain ⟨r₆, run₆, innerZ, keeps₆⟩ := remainder_constant size.z (t + 8) someZ belowZ r₅
  have exec₁ : r₁.exec = r.exec := keeps₁.sameExec (by simp)
  have exec₂ : r₂.exec = r.exec := (keeps₂.sameExec (by simp)).trans exec₁
  have exec₃ : r₃.exec = r.exec := (keeps₃.sameExec (by simp)).trans exec₂
  have exec₄ : r₄.exec = r.exec := (keeps₄.sameExec (by simp)).trans exec₃
  have exec₅ : r₅.exec = r.exec := (keeps₅.sameExec (by simp)).trans exec₄
  refine ⟨r₆, run₁.append (run₂.append (run₃.append (run₄.append (run₅.append run₆)))), fun lane on => ⟨?_, ?_, ?_⟩,
    (keeps₁.append (keeps₂.append (keeps₃.append (keeps₄.append (keeps₅.append keeps₆))))).mono (fun index member => ?_) (by simp)⟩
  · rw [keeps₆.1 (t + 1) (by simp), keeps₅.1 (t + 1) (by simp), innerX lane (by rw [exec₃]; exact on),
      keeps₃.1 t (by simp), keeps₂.1 t (by simp), loadX lane on]
    rfl
  · rw [keeps₆.1 (t + 5) (by simp), innerY lane (by rw [exec₄]; exact on), keeps₄.1 (t + 4) (by simp),
      keeps₃.1 (t + 4) (by simp), loadY lane (by rw [exec₁]; exact on), held .y]
    rfl
  · rw [innerZ lane (by rw [exec₅]; exact on), keeps₅.1 (t + 8) (by simp), keeps₄.1 (t + 8) (by simp),
      loadZ lane (by rw [exec₂]; exact on), held .z]
    rfl
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member
    rw [mem_block]
    omega

theorem rank_row (size position : Dim3) (id dst t : Nat) (sizes : ClusterSize size) (r : Regs) (apart : dst < t ∨ t + 12 ≤ dst)
    (held : ∀ axis : GridAxis, (r.sgpr (id + axis.index)).toNat = axis.of position) :
    TypedResult (ClusterRegister.rank.code size id dst t) r dst ((List.range 12).map (t + ·)) [] fun _ value =>
      value.toNat = ClusterRegister.rank.value size position := by
  have rank := (cluster_rank_expected size position sizes).1
  obtain ⟨r₁, run₁, places, keeps₁⟩ := inner_places size position id t sizes r held
  obtain ⟨r₂, run₂, joined, off, keeps₂⟩ := join_ranks size.x size.y dst t r₁
  have exec : r₁.exec = r.exec := keeps₁.sameExec (by simp)
  refine ⟨r₂, fun lane => (r₂.vgpr dst)[lane], ?_, written fun lane inactive => ?_, fun lane on => ?_,
    (keeps₁.append keeps₂).mono (fun index member => ?_) (by simp)⟩
  · have := run₁.append run₂
    simpa only [ClusterRegister.code, List.append_assoc, List.cons_append, List.nil_append] using this
  · exact (off lane (by rw [exec]; exact inactive) dst).trans
      (congrArg (·[lane]) (keeps₁.1 dst (by rw [mem_block]; omega)))
  · obtain ⟨x, y, z⟩ := places lane on
    obtain ⟨someX, someY, someZ, small⟩ := sizes
    have xy : size.x * size.y ≤ size.x * size.y * size.z := Nat.le_mul_of_pos_right _ someZ
    have belowX : size.x < 2 ^ 32 := by have := Nat.le_mul_of_pos_right size.x someY; omega
    have belowY : size.y < 2 ^ 32 := by have := Nat.le_mul_of_pos_left size.y someX; omega
    change ((r₂.vgpr dst)[lane]).toNat = _
    rw [joined lane (by rw [exec]; exact on),
      rank_word _ _ _ _ _ (by rw [x, y, z]; exact rank.trans small) belowX belowY someX, x, y, z]
    rfl
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_block] at member ⊢
    omega

theorem cluster_register_expected : ClusterRegisterExpected := by
  intro d supported rest g i r size register dst t sizes apart held
  obtain ⟨groupX, groupY, groupZ, -⟩ := Dispatch.identifier_expected d supported rest g i
  obtain ⟨someX, someY, someZ, small⟩ := sizes
  have xy : size.x * size.y ≤ size.x * size.y * size.z := Nat.le_mul_of_pos_right _ someZ
  have belowX : size.x < 2 ^ 32 := by have := Nat.le_mul_of_pos_right size.x someY; omega
  have belowY : size.y < 2 ^ 32 := by have := Nat.le_mul_of_pos_left size.y someX; omega
  have belowZ : size.z < 2 ^ 32 := by have := Nat.le_mul_of_pos_left size.z (Nat.mul_pos someX someY); omega
  have positive : ∀ axis : GridAxis, 0 < axis.of size ∧ axis.of size < 2 ^ 32 := by
    rintro (_ | _ | _)
    · exact ⟨someX, belowX⟩
    · exact ⟨someY, belowY⟩
    · exact ⟨someZ, belowZ⟩
  have number : ∀ axis : GridAxis, (r.sgpr (d.userCount + axis.index)).toNat =
      axis.of (d.grid.position g) := by
    rintro (_ | _ | _)
    · exact (congrArg BitVec.toNat (held 0 (by decide : 0 < 3))).trans groupX
    · exact (congrArg BitVec.toNat (held 1 (by decide : 1 < 3))).trans groupY
    · exact (congrArg BitVec.toNat (held 2 (by decide : 2 < 3))).trans groupZ
  have load : ∀ (axis : GridAxis) (q : Regs) (into : Nat), q.sgpr = r.sgpr → ∃ q' : Regs,
      Run [.vop1 .mov into (.scalar (.reg (d.userCount + axis.index)))] q q' ∧
      (∀ lane : Fin 64, q.exec[lane] = true → (q'.vgpr into)[lane].toNat = axis.of (d.grid.position g)) ∧
      Keeps q q' [into] [] := by
    intro axis q into same
    obtain ⟨q', run, writes, keeps⟩ := vector_step (r := q)
      (instr := .vop1 .mov into (.scalar (.reg (d.userCount + axis.index))))
      (value := fun _ => q.sgpr (d.userCount + axis.index)) fun _ => rfl
    refine ⟨q', run, fun lane on => ?_, keeps⟩
    rw [writes.active lane on, same]
    exact number axis
  have constant : ∀ value : Nat, value < 2 ^ 32 → TypedResult [.vop1 .mov dst (.scalar (.lit (BitVec.ofNat 32 value)))] r dst
      ((List.range 12).map (t + ·)) [] fun _ word => word.toNat = value := by
    intro value fits
    obtain ⟨r', run, writes, keeps⟩ := vector_step (r := r) (instr := .vop1 .mov dst (.scalar (.lit (BitVec.ofNat 32 value))))
      (value := fun _ => BitVec.ofNat 32 value) fun _ => rfl
    refine ⟨r', _, run, writes, fun _ _ => ?_, keeps.mono (by simp) (by simp)⟩
    change (BitVec.ofNat 32 value).toNat = value
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt fits
  have axisRow : ∀ (axis : GridAxis) (part : List Instr) (value : Nat),
      (∀ q : Regs, ∃ q', Run part q q' ∧ (∀ lane : Fin 64, q.exec[lane] = true → (q.vgpr t)[lane].toNat = axis.of (d.grid.position g) →
        (q'.vgpr (t + 1))[lane].toNat = value) ∧ Keeps q q' [t + 1, t + 2, t + 3] []) →
      TypedResult (.vop1 .mov t (.scalar (.reg (d.userCount + axis.index))) ::
        (part ++ [.vop1 .mov dst (.vgpr (t + 1))])) r dst ((List.range 12).map (t + ·)) [] fun _ word => word.toNat = value := by
    intro axis part value step
    obtain ⟨r₁, run₁, loaded, keeps₁⟩ := load axis r t rfl
    obtain ⟨r₂, run₂, result, keeps₂⟩ := step r₁
    obtain ⟨r₃, run₃, writes, keeps₃⟩ := vector_step (r := r₂) (instr := .vop1 .mov dst (.vgpr (t + 1)))
      (value := fun lane => (r₂.vgpr (t + 1))[lane]) fun _ => rfl
    have exec₁ : r₁.exec = r.exec := keeps₁.sameExec (by simp)
    have exec₂ : r₂.exec = r.exec := (keeps₂.sameExec (by simp)).trans exec₁
    have before : r₂.vgpr dst = r.vgpr dst := (keeps₁.append keeps₂).1 dst (by simp; omega)
    refine ⟨r₃, fun lane => (r₂.vgpr (t + 1))[lane], run₁.append (run₂.append run₃), fun lane => ?_, fun lane on => ?_,
      (keeps₁.append (keeps₂.append keeps₃)).mono ?_ (by simp)⟩
    · rw [writes lane, exec₂, before]
    · exact result lane (by rw [exec₁]; exact on) (loaded lane on)
    · intro index member
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_block] at member ⊢
      omega
  cases register with
  | ranks => exact constant _ small
  | extent axis => exact constant _ (positive axis).2
  | cluster axis =>
    refine axisRow axis _ _ fun q => ?_
    obtain ⟨q', run, value, -, keeps⟩ := divide_constant (axis.of size) t (positive axis).1 (positive axis).2 q
    exact ⟨q', run, fun lane on from_ => by rw [value lane on, from_]; rfl, keeps⟩
  | inner axis =>
    refine axisRow axis _ _ fun q => ?_
    obtain ⟨q', run, value, keeps⟩ := remainder_constant (axis.of size) t (positive axis).1 (positive axis).2 q
    exact ⟨q', run, fun lane on from_ => by rw [value lane on, from_]; rfl, keeps⟩
  | rank => exact rank_row size (d.grid.position g) d.userCount dst t ⟨someX, someY, someZ, small⟩ r apart number

variable {Group : Type} [DecidableEq Group] {waves : Nat}

theorem cluster_count_expected : ClusterCountExpected Group waves := by
  intro program g i own start d abi axis offset c dst t s base legal listed aligned free some_ small apart r pointer held
  refine (extent_register_expected program g i own start d abi (.blockCount axis) offset t s base legal listed aligned free pointer
    held).append fun mid _ done => ?_
  obtain ⟨active, off, same, keeps⟩ := done
  have exec : (mid.wave g i).regs.exec = r.exec := keeps.sameExec (by simp; omega)
  obtain ⟨r₁, run₁, value, -, keeps₁⟩ := divide_constant c t some_ small (mid.wave g i).regs
  obtain ⟨r₂, run₂, writes, keeps₂⟩ := vector_step (r := r₁) (instr := .vop1 .mov dst (.vgpr (t + 1)))
    (value := fun lane => (r₁.vgpr (t + 1))[lane]) fun _ => rfl
  have exec₁ : r₁.exec = r.exec := (keeps₁.sameExec (by simp)).trans exec
  have both := keeps.append (keeps₁.append keeps₂)
  refine (Performs.run (run₁.append run₂)).weaken fun m _ after => ?_
  rw [after.regs]
  refine ⟨fun lane on => ?_, fun lane off' => ?_, fun space byte mine => (after.same space byte mine).trans (same space byte mine), both.mono ?_ (by simp)⟩
  · rw [writes.active lane (by rw [exec₁]; exact on), value lane (by rw [exec]; exact on), active lane on]
    rfl
  · rw [writes.inactive keeps₂ lane (by rw [exec₁]; exact off') dst, keeps₁.1 dst (by simp; omega), keeps.1 dst (by simp; omega)]
  · intro index member
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_block] at member ⊢
    omega

end AMDGPU.Lowering.Rows
