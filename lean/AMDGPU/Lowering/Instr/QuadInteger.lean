import AMDGPU.Lowering.Instr.QuadFloat
import AMDGPU.Lowering.Instr.DoubleIntegers
import AMDGPU.Lowering.Instr.DoubleOrder

/-! Proofs for conversions from floats to 128-bit integers. -/

namespace AMDGPU.Lowering.Rows

open AMDGPU.Rounding
open F32 (signed)

/-! ### The words of a whole number -/

/-- A natural number with at most 53 bits between its first and its last one. -/
def Short (m : ℕ) : Prop := ∃ n j : ℕ, n < 2 ^ 53 ∧ m = n * 2 ^ j

theorem Short.mod {m : ℕ} (short : Short m) (c : ℕ) : Short (m % 2 ^ c) := by
  obtain ⟨n, j, small, rfl⟩ := short
  rcases le_total j c with inside | above
  · refine ⟨n % 2 ^ (c - j), j, (Nat.mod_le _ _).trans_lt small, ?_⟩
    rw [show 2 ^ c = 2 ^ (c - j) * 2 ^ j by rw [← pow_add]; congr 1; omega, Nat.mul_mod_mul_right]
  · refine ⟨0, 0, by norm_num, ?_⟩
    rw [show 2 ^ j = 2 ^ (j - c) * 2 ^ c by rw [← pow_add]; congr 1; omega, ← Nat.mul_assoc, Nat.mul_mod_left]
    simp

theorem Short.exactly {m : ℕ} (short : Short m) (small : m < 2 ^ 128) {c : ℕ} (few : c ≤ 96) :
    F64.Exactly ((m : ℚ) * 2 ^ (-(c : ℤ))) := by
  obtain ⟨n, j, count, same⟩ := short
  have form : (m : ℚ) * 2 ^ (-(c : ℤ)) = signed false ((n : ℚ) * 2 ^ ((j : ℤ) - c + 52 - 52)) := by
    rw [same, show (j : ℤ) - c + 52 - 52 = j + -c by ring, zpow_add₀ two_ne_zero, zpow_natCast]
    simp only [signed, Bool.false_eq_true, ite_false]
    push_cast
    ring
  have size : (m : ℚ) * 2 ^ (-(c : ℤ)) ≤ 2 ^ (1000 : ℤ) := by
    have first : (m : ℚ) ≤ 2 ^ (128 : ℤ) := by exact_mod_cast small.le
    calc _ ≤ (2 : ℚ) ^ (128 : ℤ) * 2 ^ (0 : ℤ) := mul_le_mul first (F64.two_le (by omega)) (by positivity) (by positivity)
      _ ≤ _ := by rw [F64.two_join]; exact F64.two_le (by norm_num)
  rw [form] at size ⊢
  exact F64.exactly_grid false n _ count.le (by omega) (F64.fits_of_size size)

theorem round_exactly {x : ℚ} (exact : F64.Exactly x) (size : |x| ≤ 2 ^ (1022 : ℤ)) : F64.format.round x = x := by
  obtain ⟨t, m, finite, same⟩ := exact false
  obtain ⟨s, n, finite', same'⟩ := F64.rounded_number size false
  rw [finite] at finite'
  cases finite'
  rw [← same', same]

theorem floor_power (m c : ℕ) : ⌊(m : ℚ) * 2 ^ (-(c : ℤ))⌋ = ((m / 2 ^ c : ℕ) : ℤ) := by
  have positive : (0 : ℚ) < 2 ^ c := by positivity
  rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, Int.floor_eq_iff]
  have split := Nat.div_add_mod m (2 ^ c)
  have rest := Nat.mod_lt m (Nat.two_pow_pos c)
  constructor
  · rw [le_div_iff₀ positive]
    exact_mod_cast Nat.div_mul_le_self m (2 ^ c)
  · rw [div_lt_iff₀ positive]
    have : m < (m / 2 ^ c + 1) * 2 ^ c := by rw [Nat.succ_mul, Nat.mul_comm]; omega
    exact_mod_cast this

/-- What `takeWord` computes. -/
def topPart (target : Target) (c : Nat) (code : Double) : Double :=
  F64Op.floor.eval target (F64.ldexp target code (-BitVec.ofNat 32 c)) 0 0

def restPart (target : Target) (c : Nat) (code : Double) : Double :=
  F64Op.fma.eval target (topPart target c code) (negativePower c) code

theorem power_facts {c : ℕ} (which : c = 96 ∨ c = 64 ∨ c = 32) :
    (-BitVec.ofNat 32 c : Word).toInt = -(c : ℤ) ∧ F64.decode (negativePower c) = .finite true (2 ^ c) := by
  rcases which with rfl | rfl | rfl <;> refine ⟨by decide, ?_⟩ <;>
    norm_num [negativePower, F64.decode, F64.exponent, zpow_ofNat]

theorem take_number (target : Target) {c m : ℕ} {code : Double} (which : c = 96 ∨ c = 64 ∨ c = 32) (short : Short m)
    (small : m < 2 ^ 128) (high : m / 2 ^ c < 2 ^ 32) (value : F64.number? code = some (m : ℚ)) :
    F64.toInt false (topPart target c code) = BitVec.ofNat 32 (m / 2 ^ c) ∧
      F64.number? (restPart target c code) = some ((m % 2 ^ c : ℕ) : ℚ) := by
  have few : c ≤ 96 := by omega
  obtain ⟨power, factor⟩ := power_facts which
  have scaled : F64.number? (F64.ldexp target code (-BitVec.ofNat 32 c)) = some ((m : ℚ) * 2 ^ (-(c : ℤ))) := by
    obtain ⟨s, n, finite, same⟩ := F64.number_finite value
    have eval := F64.decode_ldexp target code (-BitVec.ofNat 32 c)
    rw [finite, power] at eval
    simp only [← same] at eval
    exact F64.number_rounded eval (short.exactly small few)
  have top : F64.number? (topPart target c code) = some (((m / 2 ^ c : ℕ) : ℤ) : ℚ) := by
    have := F64.integral_number target .down (b := 0) (c := 0) scaled
    change F64.number? (topPart target c code) = some ((⌊_⌋ : ℤ) : ℚ) at this
    rwa [floor_power] at this
  constructor
  · rw [F64.toInt_eq, F64.toInteger_number _ _ top]
    have : max (integerLow false 32) (min (integerHigh false 32) ((m / 2 ^ c : ℕ) : ℤ)) = ((m / 2 ^ c : ℕ) : ℤ) := by
      simp only [integerLow, integerHigh, Bool.false_eq_true, ite_false]
      generalize m / 2 ^ c = q at high
      rw [min_eq_right (by omega), max_eq_right (by omega)]
    rw [this, BitVec.ofInt_natCast]
  · have exact : (((m / 2 ^ c : ℕ) : ℤ) : ℚ) * signed true (2 ^ c) + m = ((m % 2 ^ c : ℕ) : ℚ) := by
      have split : ((2 ^ c * (m / 2 ^ c) + m % 2 ^ c : ℕ) : ℚ) = m := by rw [Nat.div_add_mod]
      simp only [signed, ite_true, Int.cast_natCast]
      rw [← split]
      generalize m / 2 ^ c = q
      generalize m % 2 ^ c = e
      push_cast
      ring
    have below : m % 2 ^ c < 2 ^ 128 := (Nat.mod_le _ _).trans_lt small
    have size : |((m % 2 ^ c : ℕ) : ℚ)| ≤ 2 ^ (1022 : ℤ) := by
      rw [abs_of_nonneg (by positivity)]
      have first : ((m % 2 ^ c : ℕ) : ℚ) ≤ 2 ^ (128 : ℤ) := by exact_mod_cast below.le
      exact first.trans (F64.two_le (by norm_num))
    have sum := F64.fma_number target top (F64.number_of factor) value (by rw [exact]; exact size)
    rw [exact, round_exactly (by simpa using (short.mod c).exactly below (c := 0) (by norm_num)) size] at sum
    exact sum

theorem take_nan (target : Target) {c : ℕ} {code : Double} (value : F64.decode code = .nan) :
    F64.toInt false (topPart target c code) = 0 ∧ F64.decode (restPart target c code) = .nan := by
  have scaled := F64.decode_ldexp target code (-BitVec.ofNat 32 c)
  rw [value] at scaled
  have top := F64.decode_integral target .down (F64.ldexp target code (-BitVec.ofNat 32 c)) 0 0
  rw [scaled] at top
  change F64.decode (topPart target c code) = .nan at top
  constructor
  · simp only [F64.toInt_eq, F64.toInteger, top]
  · have rest := F64.double_expected.2.2.1 target (topPart target c code) (negativePower c) code
    rw [top, value] at rest
    exact rest

/-- The four words of the magnitude. -/
def magnitudeWords (target : Target) (code : Double) : Word × Word × Word × Word :=
  let first := restPart target 96 code
  let second := restPart target 64 first
  (F64.toInt false (topPart target 96 code), F64.toInt false (topPart target 64 first),
    F64.toInt false (topPart target 32 second), F64.toInt false (restPart target 32 second))

theorem magnitude_number (target : Target) {m : ℕ} {code : Double} (short : Short m) (small : m < 2 ^ 128)
    (value : F64.number? code = some (m : ℚ)) :
    let words := magnitudeWords target code
    words.1.toNat * 2 ^ 96 + words.2.1.toNat * 2 ^ 64 + words.2.2.1.toNat * 2 ^ 32 + words.2.2.2.toNat = m := by
  obtain ⟨top₁, rest₁⟩ := take_number target (.inl rfl) short small (by omega) value
  obtain ⟨top₂, rest₂⟩ := take_number target (.inr (.inl rfl)) (short.mod 96) (by omega) (by omega) rest₁
  obtain ⟨top₃, rest₃⟩ := take_number target (.inr (.inr rfl)) ((short.mod 96).mod 64) (by omega) (by omega) rest₂
  have low : F64.toInt false (restPart target 32 (restPart target 64 (restPart target 96 code))) =
      BitVec.ofNat 32 (m % 2 ^ 96 % 2 ^ 64 % 2 ^ 32) := by
    rw [F64.toInt_eq, F64.toInteger_number _ _ (z := ((m % 2 ^ 96 % 2 ^ 64 % 2 ^ 32 : ℕ) : ℤ)) (by rw [rest₃]; push_cast; rfl)]
    have : max (integerLow false 32) (min (integerHigh false 32) ((m % 2 ^ 96 % 2 ^ 64 % 2 ^ 32 : ℕ) : ℤ)) =
        ((m % 2 ^ 96 % 2 ^ 64 % 2 ^ 32 : ℕ) : ℤ) := by
      simp only [integerLow, integerHigh, Bool.false_eq_true, ite_false]
      omega
    rw [this, BitVec.ofInt_natCast]
  simp only [magnitudeWords, top₁, top₂, top₃, low, BitVec.toNat_ofNat]
  omega

theorem magnitude_nan (target : Target) {code : Double} (value : F64.decode code = .nan) :
    magnitudeWords target code = (0, 0, 0, 0) := by
  obtain ⟨top₁, rest₁⟩ := take_nan target (c := 96) value
  obtain ⟨top₂, rest₂⟩ := take_nan target (c := 64) rest₁
  obtain ⟨top₃, rest₃⟩ := take_nan target (c := 32) rest₂
  have low : F64.toInt false (restPart target 32 (restPart target 64 (restPart target 96 code))) = 0 := by
    simp only [F64.toInt_eq, F64.toInteger, rest₃]
  simp only [magnitudeWords, top₁, top₂, top₃, low]

/-! ### The operand -/

/-- An integral number of binary64 is `Short`. -/
theorem short_integral {code : Double} {z : ℤ} (value : F64.number? code = some (z : ℚ)) : Short z.natAbs := by
  obtain ⟨s, n, k, short, low, same, -⟩ := F64.number_grid value
  have size : |(z : ℚ)| = n * 2 ^ (k - 52) := by
    have nonneg : (0 : ℚ) ≤ n * 2 ^ (k - 52) := by positivity
    rw [same]
    cases s
    · exact abs_of_nonneg nonneg
    · exact (abs_neg _).trans (abs_of_nonneg nonneg)
  have cast : ((z.natAbs : ℕ) : ℚ) = n * 2 ^ (k - 52) := by rw [← size, Nat.cast_natAbs, Int.cast_abs]
  rcases le_or_gt 52 k with whole | part
  · refine ⟨n, (k - 52).toNat, short, ?_⟩
    have power : (2 : ℚ) ^ (k - 52) = ((2 ^ (k - 52).toNat : ℕ) : ℚ) := by
      rw [Nat.cast_pow, ← zpow_natCast, Int.toNat_of_nonneg (by omega)]
      rfl
    rw [power] at cast
    exact_mod_cast cast
  · refine ⟨z.natAbs, 0, ?_, by simp⟩
    have below : ((z.natAbs : ℕ) : ℚ) ≤ n := by
      rw [cast]
      exact mul_le_of_le_one_right (by positivity) (zpow_le_one_of_nonpos₀ (by norm_num) (by omega))
    have : z.natAbs ≤ n := by exact_mod_cast below
    omega

theorem limit_value (signed_ : Bool) : F64.decode (quadLimit signed_) = .finite false (2 ^ (if signed_ then 127 else 128)) := by
  cases signed_ <;> norm_num [quadLimit, F64.decode, F64.exponent, zpow_ofNat]

theorem compare_limit (signed_ : Bool) (code : Double) : F64.compare 6 code (quadLimit signed_) = match F64.decode code with
    | .nan => false
    | .inf negative => !negative
    | .finite s m => decide ((2 : ℚ) ^ (if signed_ then 127 else 128) ≤ signed s m) := by
  have limit := limit_value signed_
  have bits : (6 : BitVec 4).getLsbD 3 = false ∧ (6 : BitVec 4).getLsbD 0 = false ∧ (6 : BitVec 4).getLsbD 2 = true ∧
      (6 : BitVec 4).getLsbD 1 = true := by decide
  unfold F64.compare F64.isNaN F64.less
  rw [limit]
  generalize (2 : ℚ) ^ (if signed_ then 127 else 128) = bound
  cases F64.decode code with
  | nan => simp
  | inf negative => cases negative <;> simp
  | finite s m =>
    simp only [reduceCtorEq, decide_false, Bool.or_self, Bool.false_eq_true, ite_false, bits, decide_eq_true_eq]
    by_cases less : signed s m < signed false bound
    · rw [ite_eq_left less]
      exact (decide_eq_false (not_le.mpr less)).symm
    · rw [ite_eq_right less, ite_self]
      exact (decide_eq_true (not_lt.mp less)).symm

/-! ### Sign and saturation -/

/-- The four words of the result from the words of the magnitude. -/
def quadWord (signed : Bool) (negative large : Bool) (magnitude : ℕ) : ℕ :=
  if signed then
    if large then (if negative then 2 ^ 127 else 2 ^ 127 - 1) else if negative then (2 ^ 128 - magnitude) % 2 ^ 128 else magnitude
  else if negative then 0 else if large then 2 ^ 128 - 1 else magnitude

theorem clamp_quad (signed_ negative : Bool) (z : ℤ) (magnitude : ℕ) (sign : z ≠ 0 → (negative = true ↔ z < 0))
    (size : z.natAbs < 2 ^ (if signed_ then 127 else 128) → magnitude = z.natAbs) {value : BitVec 128}
    (same : value.toNat = quadWord signed_ negative (decide (2 ^ (if signed_ then 127 else 128) ≤ z.natAbs)) magnitude) :
    value = BitVec.ofInt 128 (max (integerLow signed_ 128) (min (integerHigh signed_ 128) z)) := by
  apply BitVec.eq_of_toNat_eq
  rw [same, BitVec.toNat_ofInt]
  by_cases zero : z = 0
  · subst zero
    have none : magnitude = 0 := size (by cases signed_ <;> norm_num)
    subst none
    cases signed_ <;> cases negative <;> norm_num [quadWord, integerLow, integerHigh]
  have sign := sign zero
  cases signed_ <;> cases negative <;>
    simp only [quadWord, integerLow, integerHigh, Bool.false_eq_true, ite_false, ite_true, decide_eq_true_eq, Nat.reduceSub,
      false_iff, true_iff] at * <;>
    (try split_ifs) <;> norm_num at * <;> omega

/-! ### The code -/

theorem pair_word (r : Regs) (lane : Fin 64) (index : Nat) :
    r.vsrc64 lane (.vgpr index) = (r.vgpr (index + 1))[lane] ++ (r.vgpr index)[lane] := rfl

theorem take_run (target : Target) (c temp word : Nat) (apart : temp + 9 < word) (r : Regs) :
    ∃ r', Run (takeWord target c temp word) r r' ∧
      (∀ lane : Fin 64, r.exec[lane] = true →
        (r'.vgpr word)[lane] = F64.toInt false (topPart target c (r.vsrc64 lane (.vgpr (temp + 2)))) ∧
        r'.vsrc64 lane (.vgpr (temp + 2)) = restPart target c (r.vsrc64 lane (.vgpr (temp + 2)))) ∧
      Keeps r r' (word :: (List.range 7).map (temp + 2 + ·)) [] := by
  let steps : List LaneStep := [
    .one (.vop1 .mov (temp + 8) (lit (-BitVec.ofNat 32 c))) (temp + 8) fun _ => -BitVec.ofNat 32 c,
    .two (.f64Ldexp target (temp + 4) (doubleRegister (temp + 2)) (.vgpr (temp + 8))) (temp + 4)
      fun view => F64.ldexp target (view.pair (temp + 2)) (view.word (temp + 8)),
    .two (.f64 target .floor (temp + 4) (doubleRegister (temp + 4)) (doubleLiteral 0) (doubleLiteral 0)) (temp + 4)
      fun view => F64Op.floor.eval target (view.pair (temp + 4)) 0 0,
    .one (.cvtIntF64 false word (doubleRegister (temp + 4))) word fun view => F64.toInt false (view.pair (temp + 4))] ++
    loadDoubleSteps (temp + 6) (negativePower c) ++
    [.two (.f64 target .fma (temp + 2) (doubleRegister (temp + 4)) (doubleRegister (temp + 6)) (doubleRegister (temp + 2))) (temp + 2)
      fun view => F64Op.fma.eval target (view.pair (temp + 4)) (view.pair (temp + 6)) (view.pair (temp + 2))]
  obtain ⟨r', run, active, -, keeps⟩ := lanes_plain steps (by
    simp only [steps, loadDoubleSteps, List.cons_append, List.nil_append, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
      implies_true, and_true]
    exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩) rfl r
  refine ⟨r', run, fun lane on => ?_, keeps.mono (fun index member => ?_) (by simp [steps, loadDoubleSteps, LaneStep.pairs])⟩
  · have view := active lane on
    have start : (viewOf r [] lane).pair (temp + 2) = r.vsrc64 lane (.vgpr (temp + 2)) := rfl
    have first : (r'.vgpr word)[lane] = _ := congrArg (fun view => view.word word) view
    have second : r'.vsrc64 lane (.vgpr (temp + 2)) = _ := congrArg (fun view => view.pair (temp + 2)) view
    have away (k : Nat) (few : k ≤ 9) : word ≠ temp + k ∧ temp + k ≠ word := by omega
    rw [← start]
    simp only [steps, loadDoubleSteps, List.cons_append, List.nil_append, runLanes, List.foldl, LaneStep.apply, LaneView.pair,
      ite_true, ite_false, Nat.add_assoc, Nat.reduceAdd, Nat.add_left_cancel_iff, Nat.reduceEqDiff, pair_code, away 2, away 3,
      away 4, away 5, away 6, away 7, away 8, Nat.reduceLeDiff] at first second
    exact ⟨first, second⟩
  · simp only [steps, loadDoubleSteps, List.cons_append, List.nil_append, List.flatMap_cons, List.flatMap_nil, LaneStep.words,
      List.mem_cons, List.not_mem_nil, or_false] at member
    simp only [List.mem_cons, mem_block]
    omega

/-- What `quadStart` leaves as the magnitude. -/
def magnitudeCode (code : Double) : Double := (VOp2.and.eval 0x7fffffff (code.extractLsb' 32 32)) ++ code.extractLsb' 0 32

theorem start_run (target : Target) (mode : IntegerRound) (signed_ : Bool) (a temp p : Nat) (r : Regs) (free : p + 6 ≤ execReg) :
    ∃ r', Run (quadStart target mode signed_ a temp p) r r' ∧
      (∀ lane : Fin 64, r.exec[lane] = true →
        let whole := mode.opcode64.eval target (r.vsrc64 lane (.vgpr a)) 0 0
        r'.vsrc64 lane (.vgpr (temp + 2)) = magnitudeCode whole ∧
        (r'.vgpr (temp + 9))[lane] = VOp2.ashrrev.eval 31 (whole.extractLsb' 32 32) ∧
        r'.mask p lane = (VCmp.u32 .ne).eval 0 (VOp2.ashrrev.eval 31 (whole.extractLsb' 32 32)) ∧
        r'.mask (p + 2) lane = F64.compare 6 (magnitudeCode whole) (quadLimit signed_)) ∧
      Keeps r r' ((List.range 18).map (temp + ·)) ((List.range 6).map (p + ·)) := by
  let steps : List LaneStep := [
    .two (.f64 target mode.opcode64 temp (doubleRegister a) (doubleLiteral 0) (doubleLiteral 0)) temp
      fun view => mode.opcode64.eval target (view.pair a) 0 0,
    .one (.vop1 .mov (temp + 2) (.vgpr temp)) (temp + 2) fun view => view.word temp,
    .one (.vop2 .and (temp + 3) (lit 0x7fffffff) (.vgpr (temp + 1))) (temp + 3)
      fun view => VOp2.and.eval 0x7fffffff (view.word (temp + 1)),
    .one (.vop2 .ashrrev (temp + 9) (lit 31) (.vgpr (temp + 1))) (temp + 9) fun view => VOp2.ashrrev.eval 31 (view.word (temp + 1)),
    .flag (.vcmp (.u32 .ne) p (lit 0) (.vgpr (temp + 9))) p fun view => (VCmp.u32 .ne).eval 0 (view.word (temp + 9))] ++
    loadDoubleSteps (temp + 6) (quadLimit signed_) ++
    [.flag (.vcmpF64 6 (p + 2) (doubleRegister (temp + 2)) (doubleRegister (temp + 6))) (p + 2)
      fun view => F64.compare 6 (view.pair (temp + 2)) (view.pair (temp + 6))]
  obtain ⟨r', run, active, -, keeps⟩ := lanes_run [p, p + 2] ⟨by simp; omega, by simp⟩ steps (by
    simp only [steps, loadDoubleSteps, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, LaneStep.pairs, false_imp_iff, implies_true, and_true, true_or, or_true]
    exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
      fun _ _ => rfl⟩) r
  refine ⟨r', run, fun lane on => ?_, keeps.mono (fun index member => ?_) (fun index member => ?_)⟩
  · intro whole
    have view := active lane on
    have start : (viewOf r [p, p + 2] lane).pair a = r.vsrc64 lane (.vgpr a) := rfl
    have w₂ : r'.vsrc64 lane (.vgpr (temp + 2)) = _ := congrArg (fun view => view.pair (temp + 2)) view
    have w₉ : (r'.vgpr (temp + 9))[lane] = _ := congrArg (fun view => view.word (temp + 9)) view
    have m₀ : (viewOf r' [p, p + 2] lane).bit p = _ := congrArg (fun view => view.bit p) view
    have m₂ : (viewOf r' [p, p + 2] lane).bit (p + 2) = _ := congrArg (fun view => view.bit (p + 2)) view
    have b₀ : (viewOf r' [p, p + 2] lane).bit p = r'.mask p lane := by simp [viewOf]
    have b₂ : (viewOf r' [p, p + 2] lane).bit (p + 2) = r'.mask (p + 2) lane := by simp [viewOf]
    rw [b₀] at m₀
    rw [b₂] at m₂
    simp only [LaneView.pair] at start
    simp only [steps, loadDoubleSteps, List.cons_append, List.nil_append, runLanes, List.foldl, LaneStep.apply, LaneView.pair,
      ite_true, ite_false, Nat.add_assoc, Nat.reduceAdd, Nat.add_left_cancel_iff, Nat.reduceEqDiff, pair_code, start,
      Nat.left_eq_add, OfNat.ofNat_ne_zero, one_ne_zero] at w₂ w₉ m₀ m₂
    exact ⟨w₂, w₉, m₀, m₂⟩
  · simp only [steps, loadDoubleSteps, List.cons_append, List.nil_append, List.flatMap_cons, List.flatMap_nil, LaneStep.words,
      List.mem_cons, List.not_mem_nil, or_false] at member
    rw [mem_block]
    omega
  · simp only [steps, loadDoubleSteps, List.cons_append, List.nil_append, List.flatMap_cons, List.flatMap_nil, LaneStep.pairs,
      List.mem_cons, List.not_mem_nil, or_false] at member
    rw [mem_block]
    omega

/-- Four selects between registers or constants under the mask `p`. -/
theorem select_four (p d x : Nat) (source : Nat → VSrc) (r : Regs) (apart : d = x ∨ d + 4 ≤ x ∨ x + 4 ≤ d)
    (away : ∀ k : Nat, k < 4 → ∀ index : Nat, source k = .vgpr index → index < d ∨ d + 4 ≤ index) :
    ∃ r', Run [.vcndmask d (.vgpr x) (source 0) p, .vcndmask (d + 1) (.vgpr (x + 1)) (source 1) p,
        .vcndmask (d + 2) (.vgpr (x + 2)) (source 2) p, .vcndmask (d + 3) (.vgpr (x + 3)) (source 3) p] r r' ∧
      (∀ k : Nat, k < 4 → Writes r r' (d + k) fun lane =>
        if r.mask p lane then r.vsrc lane (source k) else (r.vgpr (x + k))[lane]) ∧
      Keeps r r' ((List.range 4).map (d + ·)) [] := by
  have step (r : Regs) (k : Nat) := vector_step (r := r) (instr := .vcndmask (d + k) (.vgpr (x + k)) (source k) p)
    (value := fun lane => if r.mask p lane then r.vsrc lane (source k) else (r.vgpr (x + k))[lane]) fun _ => rfl
  obtain ⟨r₁, run₁, w₁, keeps₁⟩ := step r 0
  obtain ⟨r₂, run₂, w₂, keeps₂⟩ := step r₁ 1
  obtain ⟨r₃, run₃, w₃, keeps₃⟩ := step r₂ 2
  obtain ⟨r₄, run₄, w₄, keeps₄⟩ := step r₃ 3
  have k₁ : Keeps r r₁ [d] [] := keeps₁
  have k₂ : Keeps r r₂ [d, d + 1] [] := k₁.append keeps₂
  have k₃ : Keeps r r₃ [d, d + 1, d + 2] [] := k₂.append keeps₃
  have value {q : Regs} {list : List Nat} (keeps : Keeps r q list []) (k : Nat) (few : k < 4)
      (inside : ∀ index ∈ list, d ≤ index ∧ index < d + k) (lane : Fin 64) :
      (if q.mask p lane then q.vsrc lane (source k) else (q.vgpr (x + k))[lane]) =
        if r.mask p lane then r.vsrc lane (source k) else (r.vgpr (x + k))[lane] := by
    rw [keeps.sameMask p (by simp) (by simp), keeps.sameSource (source k)
      (fun index here member => by have := inside index member; have := away k few index here; omega) (fun _ _ => List.not_mem_nil) lane,
      keeps.1 (x + k) fun member => by have := inside _ member; omega]
  have total : Keeps r r₄ [d, d + 1, d + 2, d + 3] [] := k₃.append keeps₄
  refine ⟨r₄, run₁.append (run₂.append (run₃.append run₄)), fun k few lane => ?_, total.mono ?_ (by simp)⟩
  · have e₁ : r₁.exec = r.exec := k₁.sameExec (by simp)
    have e₂ : r₂.exec = r.exec := k₂.sameExec (by simp)
    have e₃ : r₃.exec = r.exec := k₃.sameExec (by simp)
    obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    · rw [keeps₄.1 _ (by simp), keeps₃.1 _ (by simp), keeps₂.1 _ (by simp)]
      exact w₁ lane
    · rw [keeps₄.1 _ (by simp), keeps₃.1 _ (by simp), w₂ lane, e₁]
      beta_reduce
      rw [value k₁ 1 (by omega) (by simp) lane, k₁.1 (d + 1) (by simp)]
    · rw [keeps₄.1 _ (by simp), w₃ lane, e₂]
      beta_reduce
      rw [value k₂ 2 (by omega) (by simp) lane, k₂.1 (d + 2) (by simp)]
    · rw [w₄ lane, e₃]
      beta_reduce
      rw [value k₃ 3 (by omega) (by simp) lane, k₃.1 (d + 3) (by simp)]
  · intro index member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rw [mem_block]
    omega

theorem finish_quad (signed_ : Bool) (dst temp p : Nat) (r : Regs) (free : p + 6 ≤ execReg)
    (apart : dst + 4 ≤ temp ∨ temp + 18 ≤ dst) :
    ∃ r', Run (quadFinish signed_ dst temp p) r r' ∧
      (∀ k : Nat, k < 4 → ∀ lane : Fin 64, r.exec[lane] = false → (r'.vgpr (dst + k))[lane] = (r.vgpr (dst + k))[lane]) ∧
      (∀ lane : Fin 64, r.exec[lane] = true → (r.vgpr (temp + 9))[lane] = (if r.mask p lane then -1 else 0) →
        number r' lane dst 4 = quadWord signed_ (r.mask p lane) (r.mask (p + 2) lane) (number r lane (temp + 10) 4)) ∧
      Keeps r r' ((List.range 4).map (dst + ·) ++ (List.range 18).map (temp + ·)) ((List.range 6).map (p + ·)) := by
  cases signed_ with
  | true =>
    obtain ⟨r₁, run₁, negated, keeps₁⟩ := negate_where p (temp + 10) (temp + 14) (p + 4) 4 (by omega) (by omega) (by omega) r
    obtain ⟨r₂, run₂, flip, keeps₂⟩ := vector_step (r := r₁) (instr := .vop2 .xor (temp + 8) (lit 0x7fffffff) (.vgpr (temp + 9)))
      (value := fun lane => VOp2.xor.eval 0x7fffffff (r₁.vgpr (temp + 9))[lane]) fun _ => rfl
    obtain ⟨r₃, run₃, turned, keeps₃⟩ := vector_step (r := r₂) (instr := .vop1 .not (temp + 9) (.vgpr (temp + 9)))
      (value := fun lane => ~~~(r₂.vgpr (temp + 9))[lane]) fun _ => rfl
    obtain ⟨r₄, run₄, writes, keeps₄⟩ := select_four (p + 2) dst (temp + 10)
      (fun k => if k = 3 then .vgpr (temp + 8) else .vgpr (temp + 9)) r₃ (by omega) (fun k _ index here => by
        have : temp + 8 = index ∨ temp + 9 = index := by
          split_ifs at here
          · exact .inl (VSrc.vgpr.inj here)
          · exact .inr (VSrc.vgpr.inj here)
        omega)
    have e₁ : r₁.exec = r.exec := keeps₁.sameExec (by simp; omega)
    have e₂ : r₂.exec = r.exec := (keeps₂.sameExec (by simp)).trans e₁
    have e₃ : r₃.exec = r.exec := (keeps₃.sameExec (by simp)).trans e₂
    have total := (keeps₁.append keeps₂).append keeps₃
    refine ⟨r₄, run₁.append (run₂.append (run₃.append run₄)), fun k few lane off => ?_, fun lane on sign => ?_,
      (total.append keeps₄).mono ?_ ?_⟩
    · rw [writes k few lane, e₃, off, ite_eq_right (by simp)]
      rw [total.1 (dst + k) (by simp only [List.mem_append, List.mem_singleton, mem_block]; omega)]
    · have mask : r₃.mask (p + 2) lane = r.mask (p + 2) lane := by
        rw [total.sameMask (p + 2) (by simp) (by simp)]
      have old (k : Nat) (few : k < 4) : (r₃.vgpr (temp + 10 + k))[lane] = (r₁.vgpr (temp + 10 + k))[lane] := by
        rw [keeps₃.1 _ (by simp; omega), keeps₂.1 _ (by simp; omega)]
      have s₁ : (r₁.vgpr (temp + 9))[lane] = (if r.mask p lane then -1 else 0) := by
        rw [keeps₁.1 _ (by simp only [List.mem_append, mem_block]; omega), sign]
      have low : (r₃.vgpr (temp + 9))[lane] = ~~~(if r.mask p lane then -1 else 0 : Word) := by
        rw [turned.active lane (by rw [e₂]; exact on), keeps₂.1 _ (by simp), s₁]
      have high : (r₃.vgpr (temp + 8))[lane] = VOp2.xor.eval 0x7fffffff (if r.mask p lane then -1 else 0 : Word) := by
        rw [keeps₃.1 _ (by simp), flip.active lane (by rw [e₁]; exact on), s₁]
      have word (k : Nat) (few : k < 4) := (writes k few).active lane (by rw [e₃]; exact on)
      have n := negated lane on
      have w₀ := word 0 (by omega)
      have w₁ := word 1 (by omega)
      have w₂ := word 2 (by omega)
      have w₃ := word 3 (by omega)
      simp only [mask, old, Nat.reduceEqDiff, ite_false, ite_true, Nat.reduceLT, Nat.ofNat_pos, Nat.one_lt_ofNat,
        OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat] at w₀ w₁ w₂ w₃
      change (r₄.vgpr dst)[lane] = if _ then (r₃.vgpr (temp + 9))[lane] else (r₁.vgpr (temp + 10))[lane] at w₀
      change _ = if _ then (r₃.vgpr (temp + 9))[lane] else _ at w₁
      change _ = if _ then (r₃.vgpr (temp + 9))[lane] else _ at w₂
      change _ = if _ then (r₃.vgpr (temp + 8))[lane] else _ at w₃
      rw [low] at w₀ w₁ w₂
      rw [high] at w₃
      rw [number_four, w₀, w₁, w₂, w₃]
      cases r.mask (p + 2) lane with
      | true =>
        simp only [ite_true, quadWord]
        cases r.mask p lane <;> decide
      | false =>
        simp only [Bool.false_eq_true, ite_false, quadWord, ite_true]
        rw [number_four] at n
        exact n
    · intro index member
      simp only [List.mem_append, List.mem_singleton, mem_block] at member ⊢
      omega
    · intro index member
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_block] at member ⊢
      omega
  | false =>
    obtain ⟨r₁, run₁, filled, keeps₁⟩ := select_four (p + 2) (temp + 10) (temp + 10) (fun _ => lit (-1)) r (by omega)
      (fun _ _ _ here => by cases here)
    obtain ⟨r₂, run₂, writes, keeps₂⟩ := select_four p dst (temp + 10) (fun _ => lit 0) r₁ (by omega)
      (fun _ _ _ here => by cases here)
    have e₁ : r₁.exec = r.exec := keeps₁.sameExec (by simp)
    refine ⟨r₂, run₁.append run₂, fun k few lane off => ?_, fun lane on sign => ?_, (keeps₁.append keeps₂).mono ?_ (by simp)⟩
    · rw [writes k few lane, e₁, off, ite_eq_right (by simp), keeps₁.1 (dst + k) (by rw [mem_block]; omega)]
    · have mask : r₁.mask p lane = r.mask p lane := by rw [keeps₁.sameMask p (by simp) (by simp)]
      have word (k : Nat) (few : k < 4) : (r₂.vgpr (dst + k))[lane] = if r.mask p lane then 0 else
          if r.mask (p + 2) lane then -1 else (r.vgpr (temp + 10 + k))[lane] := by
        rw [(writes k few).active lane (by rw [e₁]; exact on), (filled k few).active lane on, mask]
        rfl
      have w₀ := word 0 (by omega)
      rw [Nat.add_zero, Nat.add_zero] at w₀
      rw [number_four, number_four, w₀, word 1 (by omega), word 2 (by omega), word 3 (by omega)]
      cases r.mask p lane <;> cases r.mask (p + 2) lane <;>
        simp only [Bool.false_eq_true, ite_false, ite_true, quadWord] <;> decide
    · intro index member
      simp only [List.mem_append, mem_block] at member ⊢
      omega

/-! ### All of the code -/

theorem join_four (w₃ w₂ w₁ w₀ : Word) : (w₃ ++ w₂ ++ w₁ ++ w₀ : BitVec 128).toNat =
    w₃.toNat * 2 ^ 96 + w₂.toNat * 2 ^ 64 + w₁.toNat * 2 ^ 32 + w₀.toNat := by
  rw [BitVec.toNat_append, BitVec.toNat_append, BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt w₂.isLt,
    ← Nat.shiftLeft_add_eq_or_of_lt w₁.isLt, ← Nat.shiftLeft_add_eq_or_of_lt w₀.isLt, Nat.shiftLeft_eq, Nat.shiftLeft_eq,
    Nat.shiftLeft_eq]
  ring

theorem part_four (w₃ w₂ w₁ w₀ : Word) :
    (w₃ ++ w₂ ++ w₁ ++ w₀ : BitVec 128).extractLsb' (32 * 0) 32 = w₀ ∧ (w₃ ++ w₂ ++ w₁ ++ w₀ : BitVec 128).extractLsb' (32 * 1) 32 = w₁ ∧
      (w₃ ++ w₂ ++ w₁ ++ w₀ : BitVec 128).extractLsb' (32 * 2) 32 = w₂ ∧
      (w₃ ++ w₂ ++ w₁ ++ w₀ : BitVec 128).extractLsb' (32 * 3) 32 = w₃ := by
  have := w₃.isLt
  have := w₂.isLt
  have := w₁.isLt
  have := w₀.isLt
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply BitVec.eq_of_toNat_eq <;> rw [BitVec.extractLsb'_toNat, join_four, Nat.shiftRight_eq_div_pow] <;>
    norm_num <;> omega

theorem magnitude_code (code : Double) : magnitudeCode code = code &&& 0x7fffffffffffffff := by
  refine Eq.trans ?_ (congrArg (· &&& 0x7fffffffffffffff) (pair_code code))
  beta_reduce
  rw [show (0x7fffffffffffffff : Double) = (0x7fffffff : Word) ++ (0xffffffff : Word) by decide, BitVec.and_append]
  unfold magnitudeCode
  congr 1
  · exact BitVec.and_comm _ _
  · exact BitVec.and_allOnes.symm

theorem sign_spread (code : Double) : VOp2.ashrrev.eval 31 (code.extractLsb' 32 32) = if code.getLsbD 63 then -1 else 0 := by
  have top : (code.extractLsb' 32 32).msb = code.getLsbD 63 := by
    rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_extractLsb']
    rfl
  rw [← top]
  generalize code.extractLsb' 32 32 = word
  change word.sshiftRight (31 % 32) = _
  apply BitVec.eq_of_getLsbD_eq
  intro i inside
  have spread : (word.sshiftRight (31 % 32)).getLsbD i = word.msb := by
    rw [BitVec.getLsbD_sshiftRight, decide_eq_false (by omega), Bool.not_false, Bool.true_and]
    split_ifs with low
    · rw [BitVec.msb_eq_getLsbD_last, show 31 % 32 + i = 32 - 1 by omega]
    · rfl
  rw [spread]
  cases word.msb with
  | true =>
    rw [ite_eq_left rfl, show (-1 : Word) = BitVec.allOnes 32 by decide, BitVec.getLsbD_allOnes]
    exact (decide_eq_true inside).symm
  | false => simp

theorem quad_end (signed_ negative : Bool) (M : ℕ) : quadWord signed_ negative true M =
    (BitVec.ofInt 128 (if negative then integerLow signed_ 128 else integerHigh signed_ 128)).toNat := by
  rw [BitVec.toNat_ofInt]
  cases signed_ <;> cases negative <;> norm_num [quadWord, integerLow, integerHigh]

theorem quad_none (signed_ negative : Bool) :
    quadWord signed_ negative false ((0 : Word).toNat * 2 ^ 96 + (0 : Word).toNat * 2 ^ 64 + (0 : Word).toNat * 2 ^ 32 +
      (0 : Word).toNat) = (0 : BitVec 128).toNat := by
  cases signed_ <;> cases negative <;> norm_num [quadWord]

/-- What the code computes in a lane. -/
theorem quad_integer (target : Target) (mode : IntegerRound) (signed_ : Bool) (x : Double) {value : BitVec 128} {M : ℕ}
    (words : let words := magnitudeWords target (magnitudeCode (mode.opcode64.eval target x 0 0))
      M = words.1.toNat * 2 ^ 96 + words.2.1.toNat * 2 ^ 64 + words.2.2.1.toNat * 2 ^ 32 + words.2.2.2.toNat)
    (result : value.toNat = quadWord signed_ ((mode.opcode64.eval target x 0 0).getLsbD 63)
      (F64.compare 6 (magnitudeCode (mode.opcode64.eval target x 0 0)) (quadLimit signed_)) M) :
    ClampedInteger mode (integerLow signed_ 128) (integerHigh signed_ 128) x value := by
  have integral := F64.decode_integral target mode x 0 0
  have whole (y : ℚ) (h : F64.number? x = some y) := F64.integral_number target mode (b := 0) (c := 0) h
  generalize mode.opcode64.eval target x 0 0 = W at *
  have size := double_magnitude W
  rw [← magnitude_code] at size
  have order := compare_limit signed_ (magnitudeCode W)
  refine ⟨fun y h => ⟨mode.round y, round_takes mode y, ?_⟩, fun negative h => ?_, fun h => ?_⟩
  · have number := whole y h
    generalize mode.round y = z at number
    obtain ⟨s, m, finite, same⟩ := F64.number_finite number
    obtain ⟨-, n, -, positive, -⟩ := F64.grid W finite
    have nonneg : 0 ≤ m := by rw [positive]; positivity
    have sign := F64.sign_of (.inr ⟨m, finite⟩)
    have natural : m = ((z.natAbs : ℕ) : ℚ) := by
      rw [Nat.cast_natAbs, Int.cast_abs, same]
      cases s <;> simp [signed, abs_of_nonneg nonneg]
    rw [finite] at size
    change F64.decode (magnitudeCode W) = .finite false m at size
    have big : F64.compare 6 (magnitudeCode W) (quadLimit signed_) = decide (2 ^ (if signed_ then 127 else 128) ≤ z.natAbs) := by
      rw [order, size]
      simp only [signed, Bool.false_eq_true, ite_false, natural]
      exact decide_eq_decide.mpr (by exact_mod_cast Iff.rfl)
    rw [big, sign] at result
    refine clamp_quad signed_ s z M (fun nonzero => ?_) (fun small => ?_) result
    · have : (z : ℚ) ≠ 0 := by exact_mod_cast nonzero
      rw [same] at this
      have below : z < 0 ↔ signed s m < 0 := by rw [← same]; exact_mod_cast Iff.rfl
      rw [below]
      cases s
      · simpa [signed] using nonneg
      · have : 0 < m := lt_of_le_of_ne nonneg fun zero => this (by simp [signed, ← zero])
        simpa [signed] using this
    · rw [words]
      refine magnitude_number target (short_integral number) (by cases signed_ <;> simp only [Bool.false_eq_true, ite_false, ite_true] at small <;> omega) ?_
      rw [F64.number_of size, natural]
      rfl
  · rw [h] at integral
    have sign := F64.sign_of (.inl integral)
    rw [integral] at size
    change F64.decode (magnitudeCode W) = .inf false at size
    rw [order, size, sign] at result
    exact BitVec.eq_of_toNat_eq (result.trans (quad_end signed_ negative M))
  · rw [h] at integral
    rw [integral] at size
    change F64.decode (magnitudeCode W) = .nan at size
    rw [magnitude_nan target size] at words
    rw [order, size, words] at result
    exact BitVec.eq_of_toNat_eq (result.trans (quad_none signed_ _))

theorem double_to_quad (target : Target) (mode : IntegerRound) (signed_ : Bool) (dst a temp p : Nat) (r : Regs)
    (free : p + 6 ≤ execReg) (apart : dst + 4 ≤ temp ∨ temp + 18 ≤ dst) :
    QuadResult (doubleToQuad target mode signed_ dst a temp p) r dst ((List.range 18).map (temp + ·)) ((List.range 6).map (p + ·))
      fun lane value => ClampedInteger mode (integerLow signed_ 128) (integerHigh signed_ 128) (r.vsrc64 lane (.vgpr a)) value := by
  obtain ⟨r₁, run₁, start, keeps₁⟩ := start_run target mode signed_ a temp p r free
  obtain ⟨r₂, run₂, first, keeps₂⟩ := take_run target 96 temp (temp + 13) (by omega) r₁
  obtain ⟨r₃, run₃, second, keeps₃⟩ := take_run target 64 temp (temp + 12) (by omega) r₂
  obtain ⟨r₄, run₄, third, keeps₄⟩ := take_run target 32 temp (temp + 11) (by omega) r₃
  obtain ⟨r₅, run₅, fourth, keeps₅⟩ := vector_step (r := r₄) (instr := .cvtIntF64 false (temp + 10) (doubleRegister (temp + 2)))
    (value := fun lane => F64.toInt false (r₄.vsrc64 lane (.vgpr (temp + 2)))) fun _ => rfl
  obtain ⟨r₆, run₆, inactive, finish, keeps₆⟩ := finish_quad signed_ dst temp p r₅ free apart
  have outside : ∀ index ∈ (List.range 6).map (p + ·), index < execReg := fun index member => by rw [mem_block] at member; omega
  have e₁ : r₁.exec = r.exec := keeps₁.sameExec outside
  have e₂ : r₂.exec = r.exec := (keeps₂.sameExec (by simp)).trans e₁
  have e₃ : r₃.exec = r.exec := (keeps₃.sameExec (by simp)).trans e₂
  have e₄ : r₄.exec = r.exec := (keeps₄.sameExec (by simp)).trans e₃
  have e₅ : r₅.exec = r.exec := (keeps₅.sameExec (by simp)).trans e₄
  let value (lane : Fin 64) : BitVec 128 :=
    (r₆.vgpr (dst + 3))[lane] ++ (r₆.vgpr (dst + 2))[lane] ++ (r₆.vgpr (dst + 1))[lane] ++ (r₆.vgpr dst)[lane]
  have middle := ((keeps₂.append keeps₃).append keeps₄).append keeps₅
  have whole := keeps₁.append middle
  have code : doubleToQuad target mode signed_ dst a temp p = quadStart target mode signed_ a temp p ++
      (takeWord target 96 temp (temp + 13) ++ (takeWord target 64 temp (temp + 12) ++ (takeWord target 32 temp (temp + 11) ++
        ([.cvtIntF64 false (temp + 10) (doubleRegister (temp + 2))] ++ quadFinish signed_ dst temp p)))) := by
    simp only [doubleToQuad, List.append_assoc, List.cons_append, List.nil_append]
  refine ⟨r₆, value, code ▸ run₁.append (run₂.append (run₃.append (run₄.append (run₅.append run₆)))), fun k few lane => ?_,
    fun lane on => ?_, (whole.append keeps₆).mono ?_ ?_⟩
  · have parts := part_four (r₆.vgpr (dst + 3))[lane] (r₆.vgpr (dst + 2))[lane] (r₆.vgpr (dst + 1))[lane] (r₆.vgpr dst)[lane]
    have same : (value lane).extractLsb' (32 * k) 32 = (r₆.vgpr (dst + k))[lane] := by
      obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      · exact parts.1
      · exact parts.2.1
      · exact parts.2.2.1
      · exact parts.2.2.2
    beta_reduce
    rw [same]
    cases on : r.exec[lane] with
    | true => rfl
    | false =>
      rw [ite_eq_right (by simp), inactive k few lane (by rw [e₅]; exact on), whole.1 (dst + k) (by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_block]; omega)]
  · obtain ⟨magnitude, signs, mask, large⟩ := start lane on
    obtain ⟨w₃, rest₁⟩ := first lane (by rw [e₁]; exact on)
    obtain ⟨w₂, rest₂⟩ := second lane (by rw [e₂]; exact on)
    obtain ⟨w₁, rest₃⟩ := third lane (by rw [e₃]; exact on)
    have w₀ := fourth.active lane (by rw [e₄]; exact on)
    rw [sign_spread] at signs mask
    generalize wholeIs : mode.opcode64.eval target (r.vsrc64 lane (.vgpr a)) 0 0 = W at magnitude signs mask large
    have negative : r₁.mask p lane = W.getLsbD 63 := by rw [mask]; cases W.getLsbD 63 <;> decide
    have negative' : r₅.mask p lane = W.getLsbD 63 := by rw [middle.sameMask p (by simp) (by simp), negative]
    have large' : r₅.mask (p + 2) lane = F64.compare 6 (magnitudeCode W) (quadLimit signed_) := by
      rw [middle.sameMask (p + 2) (by simp) (by simp), large]
    have signs' : (r₅.vgpr (temp + 9))[lane] = if r₅.mask p lane then -1 else 0 := by
      rw [middle.1 (temp + 9) (by simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_block]; omega), signs,
        negative']
    have done := finish lane (by rw [e₅]; exact on) signs'
    rw [negative', large'] at done
    rw [magnitude] at w₃ rest₁
    rw [rest₁] at w₂ rest₂
    rw [rest₂] at w₁ rest₃
    rw [rest₃] at w₀
    have k₁ : (r₅.vgpr (temp + 11))[lane] = (r₄.vgpr (temp + 11))[lane] := by rw [keeps₅.1 _ (by simp)]
    have k₂ : (r₅.vgpr (temp + 12))[lane] = (r₃.vgpr (temp + 12))[lane] := by
      rw [keeps₅.1 _ (by simp), keeps₄.1 _ (by simp only [List.mem_cons, mem_block]; omega)]
    have k₃ : (r₅.vgpr (temp + 13))[lane] = (r₂.vgpr (temp + 13))[lane] := by
      rw [keeps₅.1 _ (by simp), keeps₄.1 _ (by simp only [List.mem_cons, mem_block]; omega),
        keeps₃.1 _ (by simp only [List.mem_cons, mem_block]; omega)]
    refine quad_integer target mode signed_ _ (M := number r₅ lane (temp + 10) 4) ?_ ?_
    · rw [wholeIs, number_four]
      simp only [Nat.add_assoc, Nat.reduceAdd, k₁, k₂, k₃, w₀, w₁, w₂, w₃]
      rfl
    · rw [wholeIs, ← done, number_four]
      exact join_four _ _ _ _
  · intro index member
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_block] at member ⊢
    omega
  · intro index member
    simpa only [List.mem_append, List.not_mem_nil, or_false, or_self] using member

theorem to_quad_expected : ToQuadExpected := by
  refine ⟨double_to_quad, fun target source mode signed_ dst low high temp p r free away apart => ?_⟩
  obtain ⟨r₁, run₁, value₁, keeps₁⟩ := widen_element target source (temp + 18) low high r away
  obtain ⟨r₂, value, run₂, writes, holds, keeps₂⟩ := double_to_quad target mode signed_ dst (temp + 18) temp p r₁ free (by omega)
  have exec : r₁.exec = r.exec := keeps₁.sameExec (by simp)
  refine ⟨r₂, value, run₁.append run₂, fun k few lane => ?_, fun lane on => ?_, (keeps₁.append keeps₂).mono ?_ ?_⟩
  · rw [writes k few lane, exec, keeps₁.1 (dst + k) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)]
  · exact ⟨r₁.vsrc64 lane (.vgpr (temp + 18)), value₁ lane on, holds lane (by rw [exec]; exact on)⟩
  · intro index member
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_block] at member ⊢
    omega
  · intro index member
    simpa only [List.mem_append, List.not_mem_nil, false_or] using member

end AMDGPU.Lowering.Rows
