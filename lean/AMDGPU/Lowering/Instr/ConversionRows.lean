import AMDGPU.Lowering.Instr.FloatRows

/-! Proofs for `.sat` by the clamp modifier and for conversions between floats and integers. -/

namespace AMDGPU.Lowering.Rows

open F32 (decode order number? signed)
open Spec.Numerics (FloatFormat)

/-! ### `.sat` -/

theorem order_signed_number (value : Word) (s : Bool) (m : ℚ) (h : decode value = .finite s m) :
    order (decode value) = some ((signed s m : ℚ) : WithTop ℚ) := by rw [h]; rfl

theorem negative_order (bits : Word) (p : WithBot (WithTop ℚ)) (h : order (decode bits) = some p)
    (sign : bits.getLsbD 31 = true) : p ≤ (((0 : ℚ) : WithTop ℚ) : WithBot (WithTop ℚ)) := by
  simp only [F32.decode, sign] at h
  split_ifs at h with top fraction small
  · cases h
    exact bot_le
  · cases h
  · obtain rfl := Option.some.inj h
    refine WithBot.coe_le_coe.mpr (WithTop.coe_le_coe.mpr ?_)
    simp only [signed, ite_true, Left.neg_nonpos_iff]
    positivity
  · obtain rfl := Option.some.inj h
    refine WithBot.coe_le_coe.mpr (WithTop.coe_le_coe.mpr ?_)
    simp only [signed, ite_true, Left.neg_nonpos_iff]
    positivity

theorem positive_order (bits : Word) (p : WithBot (WithTop ℚ)) (h : order (decode bits) = some p)
    (sign : bits.getLsbD 31 = false) : (((0 : ℚ) : WithTop ℚ) : WithBot (WithTop ℚ)) ≤ p := by
  simp only [F32.decode, sign] at h
  split_ifs at h with top fraction small
  · cases h
    exact le_top
  · cases h
  · obtain rfl := Option.some.inj h
    refine WithBot.coe_le_coe.mpr (WithTop.coe_le_coe.mpr ?_)
    simp only [signed, Bool.false_eq_true, ite_false]
    positivity
  · obtain rfl := Option.some.inj h
    refine WithBot.coe_le_coe.mpr (WithTop.coe_le_coe.mpr ?_)
    simp only [signed, Bool.false_eq_true, ite_false]
    positivity

theorem clamp_saturated (exact : Word) : Saturated exact (F32.clamp exact) := by
  refine ⟨fun p h => ?_, fun nan => by simp [F32.clamp, F32.isNaN, nan]⟩
  have number : F32.isNaN exact = false := by
    rw [F32.isNaN, decide_eq_false_iff_not]
    intro nan
    rw [nan] at h
    cases h
  have zeroOne : (((0 : ℚ) : WithTop ℚ) : WithBot (WithTop ℚ)) ≤ ((1 : ℚ) : WithTop ℚ) :=
    WithBot.coe_le_coe.mpr (WithTop.coe_le_coe.mpr (by norm_num))
  have below := (F32.compare_expected 0x3f800000 exact).1
  unfold F32.clamp
  rw [number, Bool.false_or]
  cases sign : exact.getLsbD 31 with
  | true =>
    rw [ite_eq_left rfl, zero_order, sup_eq_right.mpr (negative_order exact p h sign), inf_eq_left.mpr zeroOne]
  | false =>
    have low := positive_order exact p h sign
    simp only [Bool.false_eq_true, ite_false]
    split_ifs with large
    · obtain ⟨q, p', one, same, less⟩ := below.mp large
      cases one_order.symm.trans one
      cases h.symm.trans same
      rw [one_order, sup_eq_left.mpr low, inf_eq_right.mpr less.le]
    · have small : p ≤ (((1 : ℚ) : WithTop ℚ) : WithBot (WithTop ℚ)) :=
        not_lt.mp fun less => large (below.mpr ⟨_, p, one_order, h, less⟩)
      rw [h, sup_eq_left.mpr low, inf_eq_left.mpr small]

theorem float_clamp_expected : FloatClampExpected := by
  intro target dst a b c r
  refine ⟨fun op => ?_, float_result (fun _ => rfl) fun lane =>
    ⟨_, F32.fma_expected target _ _ _, clamp_saturated _⟩⟩
  cases op with
  | add => exact float_result (fun _ => rfl) fun lane => ⟨_, F32.add_expected target _ _, clamp_saturated _⟩
  | sub =>
    refine float_result (fun _ => rfl) fun lane =>
      ⟨F32.add target (r.vsrc lane a) (F32.negate target (r.vsrc lane b)), ?_, clamp_saturated _⟩
    simp only [FloatBinary.Result]
    rw [F32.add_expected, F32.decode_negate]
  | mul => exact float_result (fun _ => rfl) fun lane => ⟨_, F32.mul_expected target _ _, clamp_saturated _⟩
  | min => exact float_result (fun _ => rfl) fun lane =>
      ⟨_, fun p q first second => min_eval_order target _ _ p q first second, clamp_saturated _⟩
  | max => exact float_result (fun _ => rfl) fun lane =>
      ⟨_, fun p q first second => ((F32.max_expected target _ _).1 p q first second).1, clamp_saturated _⟩

/-! ### Numbers of the format -/

/-- Rounding does not move a short significand on the grid. -/
theorem round_grid (n : ℕ) (k : ℤ) (short : n ≤ 2 ^ 24) (grid : -126 ≤ k) (s : Bool) :
    FloatFormat.fp32.round (signed s (n * 2 ^ (k - 23))) = signed s (n * 2 ^ (k - 23)) := by
  have positive : FloatFormat.fp32.round ((n : ℚ) * 2 ^ (k - 23)) = n * 2 ^ (k - 23) := by
    rcases Nat.eq_zero_or_pos n with rfl | pos
    · simp only [Nat.cast_zero, zero_mul]
      exact Rounding.roundTo_zero _ _
    · have large : (0 : ℚ) < n * 2 ^ (k - 23) := by positivity
      obtain ⟨m, -, value, -⟩ := Rounding.normalize (mbits := 23) (emin := -126) large short grid rfl
      refine Rounding.roundTo_of_multiple (n := m) ?_
      have spacing : Spec.Numerics.ulp 24 (-126) ((n : ℚ) * 2 ^ (k - 23)) =
          2 ^ (max (Int.log 2 ((n : ℚ) * 2 ^ (k - 23))) (-126) - 23) := by
        rw [Spec.Numerics.ulp, abs_of_pos large]
        congr 1
      change _ = Spec.Numerics.ulp 24 (-126) _ * _
      rw [spacing]
      exact value.trans (mul_comm _ _)
  cases s
  · exact positive
  · change FloatFormat.fp32.round (-_) = -_
    exact (Rounding.roundTo_neg ..).trans (congrArg Neg.neg positive)

theorem number_grid (bits : Word) (x : ℚ) (h : number? bits = some x) :
    ∃ (s : Bool) (n : ℕ) (k : ℤ), n < 2 ^ 24 ∧ -126 ≤ k ∧ k ≤ 127 ∧ x = signed s (n * 2 ^ (k - 23)) := by
  obtain ⟨s, m, value, rfl⟩ := F32.number?_eq_some h
  have exponent := (bits.extractLsb' 23 8).isLt
  have fraction := (bits.extractLsb' 0 23).isLt
  simp only [F32.decode] at value
  split_ifs at value with top inf small
  · cases value
    exact ⟨bits.getLsbD 31, (bits.extractLsb' 0 23).toNat, -126, by omega, le_rfl, by omega, rfl⟩
  · cases value
    refine ⟨bits.getLsbD 31, (bits.extractLsb' 0 23).toNat + 2 ^ 23, (bits.extractLsb' 23 8).toNat - 127, by omega, by omega,
      by omega, ?_⟩
    push_cast
    congr 3
    omega

theorem grid_finite (n : ℕ) (k : ℤ) (short : n < 2 ^ 24) (low : -126 ≤ k) (high : k ≤ 127) (s : Bool) :
    F32.NoOverflow (signed s (n * 2 ^ (k - 23))) := by
  apply (F32.noOverflow_expected _).mpr
  rw [round_grid n k short.le low s]
  have nonneg : (0 : ℚ) ≤ n * 2 ^ (k - 23) := by positivity
  have size : |signed s ((n : ℚ) * 2 ^ (k - 23))| = n * 2 ^ (k - 23) := by
    cases s
    · exact abs_of_nonneg nonneg
    · exact (abs_neg _).trans (abs_of_nonneg nonneg)
  rw [size, F32.maxFinite_eq]
  have count : (n : ℚ) ≤ 2 ^ 24 - 1 := by
    have : (n : ℚ) + 1 ≤ 2 ^ 24 := by exact_mod_cast short
    linarith
  have power : (2 : ℚ) ^ (k - 23) ≤ 2 ^ (104 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  exact mul_le_mul count power (by positivity) (by norm_num)

/-! ### Rounding to integers -/

theorem takes_near (mode : IntegerRound) (x : ℚ) (z : ℤ) (takes : mode.Takes x z) : |x - z| ≤ 1 := by
  cases mode with
  | nearest => exact takes.1.trans (by norm_num)
  | zero =>
    obtain ⟨small, near, same⟩ := takes
    rcases le_total 0 x with pos | neg
    · rcases le_total 0 (z : ℚ) with zpos | zneg
      · rw [abs_of_nonneg pos, abs_of_nonneg zpos] at *
        rw [abs_le]
        constructor <;> linarith
      · rw [abs_of_nonneg pos, abs_of_nonpos zneg] at *
        have : x * z = 0 := le_antisymm (mul_nonpos_of_nonneg_of_nonpos pos zneg) same
        rcases mul_eq_zero.mp this with zero | zero <;> rw [abs_le] <;> constructor <;> linarith
    · rcases le_total 0 (z : ℚ) with zpos | zneg
      · rw [abs_of_nonpos neg, abs_of_nonneg zpos] at *
        have : x * z = 0 := le_antisymm (mul_nonpos_of_nonpos_of_nonneg neg zpos) same
        rcases mul_eq_zero.mp this with zero | zero <;> rw [abs_le] <;> constructor <;> linarith
      · rw [abs_of_nonpos neg, abs_of_nonpos zneg] at *
        rw [abs_le]
        constructor <;> linarith
  | down =>
    obtain ⟨low, high⟩ := takes
    rw [abs_le]
    constructor <;> linarith
  | up =>
    obtain ⟨low, high⟩ := takes
    rw [abs_le]
    constructor <;> linarith

def IntegerRound.round : IntegerRound → ℚ → ℤ
  | .nearest => F32.nearestEven
  | .zero => fun value => if value < 0 then ⌈value⌉ else ⌊value⌋
  | .down => Int.floor
  | .up => Int.ceil

theorem round_takes (mode : IntegerRound) (x : ℚ) : mode.Takes x (mode.round x) := by
  have low := Int.floor_le x
  have high := Int.lt_floor_add_one x
  have up := Int.le_ceil x
  have near := Int.ceil_lt_add_one x
  cases mode with
  | down => exact ⟨low, high⟩
  | up => exact ⟨up, near⟩
  | zero =>
    simp only [IntegerRound.Takes, IntegerRound.round]
    split_ifs with negative
    · have nonpos : (⌈x⌉ : ℚ) ≤ 0 := by exact_mod_cast Int.ceil_le.mpr (by simpa using negative.le)
      rw [abs_of_neg negative, abs_of_nonpos nonpos]
      exact ⟨by linarith, by linarith, mul_nonneg_of_nonpos_of_nonpos negative.le nonpos⟩
    · have positive : 0 ≤ x := not_lt.mp negative
      have nonneg : (0 : ℚ) ≤ ⌊x⌋ := by exact_mod_cast Int.floor_nonneg.mpr positive
      rw [abs_of_nonneg positive, abs_of_nonneg nonneg]
      exact ⟨low, high, mul_nonneg positive nonneg⟩
  | nearest =>
    simp only [IntegerRound.Takes, IntegerRound.round, F32.nearestEven]
    split_ifs with choice
    · rw [abs_of_nonneg (by linarith)]
      rcases choice with less | ⟨tie, even⟩
      · exact ⟨less.le, fun same => absurd same less.ne⟩
      · exact ⟨tie.le, fun _ => even⟩
    · rw [not_or, not_lt, not_and] at choice
      push_cast
      rw [abs_of_nonpos (by linarith)]
      refine ⟨by linarith [choice.1], fun same => ?_⟩
      have odd := choice.2 (by linarith)
      omega

/-- The integer near a number of the format is in the format. -/
theorem integral_grid (mode : IntegerRound) (bits : Word) (x : ℚ) (h : number? bits = some x) :
    FloatFormat.fp32.round (mode.round x : ℚ) = (mode.round x : ℚ) ∧ F32.NoOverflow (mode.round x : ℚ) := by
  obtain ⟨s, n, k, short, low, high, value⟩ := number_grid bits x h
  have near := takes_near mode x _ (round_takes mode x)
  rcases le_or_gt 23 k with whole | part
  · obtain ⟨X, integer⟩ : ∃ X : ℤ, x = X := by
      refine ⟨if s then -(n * 2 ^ (k - 23).toNat : ℕ) else (n * 2 ^ (k - 23).toNat : ℕ), ?_⟩
      have power : (2 : ℚ) ^ (k - 23) = ((2 ^ (k - 23).toNat : ℕ) : ℚ) := by
        rw [Nat.cast_pow, ← zpow_natCast, Int.toNat_of_nonneg (by omega)]
        rfl
      rw [value, power]
      cases s <;> simp [signed]
    have same : (mode.round x : ℚ) = x := by
      rw [integer]
      have floor : ⌊(X : ℚ)⌋ = X := Int.floor_intCast X
      have ceil : ⌈(X : ℚ)⌉ = X := Int.ceil_intCast X
      cases mode <;> simp [IntegerRound.round, F32.nearestEven]
    rw [same, value]
    exact ⟨round_grid n k short.le low s, grid_finite n k short low high s⟩
  · have small : |x| ≤ 2 ^ 23 := by
      have power : (2 : ℚ) ^ (k - 23) ≤ 2 ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      have count : (n : ℚ) ≤ 2 ^ 24 := by exact_mod_cast short.le
      have product : (n : ℚ) * 2 ^ (k - 23) ≤ 2 ^ 24 * 2 ^ (-1 : ℤ) :=
        mul_le_mul count power (by positivity) (by norm_num)
      have nonneg : (0 : ℚ) ≤ n * 2 ^ (k - 23) := by positivity
      have size : |x| = n * 2 ^ (k - 23) := by
        rw [value]
        cases s
        · exact abs_of_nonneg nonneg
        · exact (abs_neg _).trans (abs_of_nonneg nonneg)
      rw [size]
      refine product.trans ?_
      norm_num
    generalize mode.round x = z at near ⊢
    have bound : z.natAbs < 2 ^ 24 := by
      have : |(z : ℚ)| ≤ 2 ^ 23 + 1 := by
        have := abs_sub_abs_le_abs_sub (z : ℚ) x
        rw [abs_sub_comm] at near
        linarith
      have cast : ((z.natAbs : ℕ) : ℚ) = |(z : ℚ)| := by
        rw [Nat.cast_natAbs, Int.cast_abs]
      have : ((z.natAbs : ℕ) : ℚ) ≤ ((2 ^ 23 + 1 : ℕ) : ℚ) := by rw [cast]; exact_mod_cast this
      have := Nat.cast_le.mp this
      omega
    have form : (z : ℚ) = signed (decide (z < 0)) ((z.natAbs : ℕ) * 2 ^ ((23 : ℤ) - 23)) := by
      rw [Nat.cast_natAbs, Int.cast_abs]
      by_cases negative : z < 0
      · have : (z : ℚ) < 0 := by exact_mod_cast negative
        simp [signed, negative, abs_of_neg this]
      · have : (0 : ℚ) ≤ z := by exact_mod_cast not_lt.mp negative
        simp [signed, negative, abs_of_nonneg this]
    rw [form]
    exact ⟨round_grid _ 23 bound.le (by omega) _, grid_finite _ 23 bound (by omega) (by omega) _⟩

theorem integral_eval (target : Target) (mode : IntegerRound) (bits : Word) :
    (∀ x, number? bits = some x → number? (mode.opcode.eval target bits) = some (mode.round x : ℚ)) ∧
    (∀ negative, decode bits = .inf negative → decode (mode.opcode.eval target bits) = .inf negative) ∧
    (decode bits = .nan → decode (mode.opcode.eval target bits) = .nan) := by
  have form : ∃ op, mode.opcode.eval target bits = F32.toIntegral target op mode.round bits := by
    cases mode <;> exact ⟨_, rfl⟩
  obtain ⟨op, eval⟩ := form
  have value : decode (mode.opcode.eval target bits) = decode (match decode bits with
      | .finite negative magnitude => F32.ofExact (mode.round (signed negative magnitude)) negative
      | _ => bits) := by
    rw [eval]
    exact F32.decode_withNaN ..
  refine ⟨fun x h => ?_, fun negative h => ?_, fun h => ?_⟩
  · obtain ⟨s, m, finite, same⟩ := F32.number?_eq_some h
    rw [finite] at value
    simp only [← same] at value
    obtain ⟨exact, fits⟩ := integral_grid mode bits x h
    rw [F32.number?_of_rounded (value.trans (F32.decode_ofExact _ _)) fits, exact]
  · rw [value, h]
    exact h
  · rw [value, h]
    exact h

theorem float_integral_expected : FloatIntegralExpected := by
  intro target mode dst a r
  refine float_result (fun _ => rfl) fun lane => ?_
  obtain ⟨finite, infinite, nan⟩ := integral_eval target mode (r.vsrc lane a)
  exact ⟨fun x h => ⟨mode.round x, round_takes mode x, finite x h⟩, infinite, nan⟩

theorem to_integer (low high : ℤ) (bits : Word) (z : ℤ) (h : number? bits = some (z : ℚ)) :
    F32.toInteger low high bits = BitVec.ofInt 32 (max low (min high z)) := by
  obtain ⟨s, m, finite, same⟩ := F32.number?_eq_some h
  have whole : (if s then -⌊m⌋ else ⌊m⌋) = z := by
    cases s
    · have : m = z := same.symm
      simp [this]
    · have : m = ((-z : ℤ) : ℚ) := by
        simp only [signed, ite_true] at same
        push_cast
        linarith
      simp only [ite_true]
      rw [this, Int.floor_intCast]
      omega
  simp only [F32.toInteger, finite, whole]

theorem float_to_integer_expected : FloatToIntegerExpected := by
  intro target mode signed dst a r low high
  obtain ⟨r₁, run₁, writes₁, keeps₁⟩ := vector_step (r := r) (instr := .fop1 target mode.opcode dst ⟨a, false⟩)
    (value := fun lane => mode.opcode.eval target (r.vsrc lane a)) fun _ => rfl
  let convert : FOp1 := if signed then .cvtI32F32 else .cvtU32F32
  obtain ⟨r₂, run₂, writes₂, keeps₂⟩ := vector_step (r := r₁) (instr := .fop1 target convert dst ⟨.vgpr dst, false⟩)
    (value := fun lane => convert.eval target (r₁.vgpr dst)[lane]) fun _ => rfl
  have same : r₁.exec = r.exec := keeps₁.sameExec (by simp)
  have eval : ∀ bits, convert.eval target bits = F32.toInteger low high bits := fun bits => by
    cases signed <;> rfl
  refine ⟨r₂, fun lane => convert.eval target (mode.opcode.eval target (r.vsrc lane a)), run₁.append run₂,
    fun lane => ?_, fun lane => ?_, (keeps₁.append keeps₂).mono (by simp) (by simp)⟩
  · cases active : r.exec[lane] with
    | true =>
      simp only [ite_true]
      rw [writes₂.active lane (by rw [same]; exact active), writes₁.active lane active]
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      rw [writes₂.inactive keeps₂ lane (by rw [same]; exact active), writes₁.inactive keeps₁ lane active]
  · obtain ⟨finite, infinite, nan⟩ := integral_eval target mode (r.vsrc lane a)
    simp only [eval]
    refine ⟨fun x h => ⟨mode.round x, round_takes mode x, to_integer _ _ _ _ (finite x h)⟩, fun negative h => ?_,
      fun h => ?_⟩
    · simp only [F32.toInteger, infinite negative h]
    · simp only [F32.toInteger, nan h]

theorem integer_to_float_expected : IntegerToFloatExpected := by
  intro target signed dst a r
  have fits : ∀ z : ℤ, |z| ≤ 2 ^ 32 → number? (F32.ofInt z) = some (FloatFormat.fp32.round (z : ℚ)) := by
    intro z small
    refine F32.number?_of_rounded (F32.decode_ofExact _ _) ?_
    unfold F32.NoOverflow
    rw [F32.maxFinite_eq]
    have : |(z : ℚ)| ≤ 2 ^ 32 := by exact_mod_cast small
    refine this.trans_lt ?_
    norm_num
  cases signed
  · refine float_result (fun _ => rfl) fun lane => fits _ ?_
    have := (r.vsrc lane a).isLt
    rw [abs_of_nonneg (by omega)]
    omega
  · refine float_result (fun _ => rfl) fun lane => fits _ ?_
    have := (r.vsrc lane a).isLt
    have := toInt_cases (r.vsrc lane a)
    change |(r.vsrc lane a).toInt| ≤ _
    rw [abs_le]
    split_ifs at this <;> constructor <;> omega

end AMDGPU.Lowering.Rows
