import AMDGPU.Lowering.Instr.SumSide

/-! The values that the sequences of `OnceRowsSpec` compute. -/

namespace AMDGPU.Lowering.Rows

open Spec.Numerics Rounding
open F32 (signed codeMagnitude codeMagnitude_mono codeMagnitude_top code_side)

/-- One rounding to the type. -/
def Element.roundOnce (element : Element) (exact : Value) : Value :=
  match element with
  | .f16 => F16.roundValue exact
  | .bf16 => F32.roundBf16 exact
  | _ => (Exact.of exact).round F32.rounded

theorem holds_once_iff (element : Element) (wide : element ≠ .f64) (exact : Value) (value : Word) :
    element.HoldsOnce exact value ↔ element.value value 0 = element.roundOnce exact := by
  cases element <;> first | exact absurd rfl wide | exact Iff.rfl

/-- `w` stands for `z` in every rounding to the type. -/
def Near (element : Element) (z w : Value) : Prop :=
  w = z ∨ ∃ s m c, z = .finite s m ∧ w = .finite s c ∧ 0 < m ∧ 0 < c ∧ (1 ≤ m ↔ 1 ≤ c) ∧ element.roundOnce w = element.roundOnce z

theorem Near.same {element : Element} {z w : Value} (near : Near element z w) : element.roundOnce w = element.roundOnce z := by
  rcases near with rfl | ⟨_, _, _, _, _, _, _, _, same⟩
  · rfl
  · exact same

theorem finite_order (s : Bool) (m : ℚ) : F32.order (.finite s m) = some (((signed s m : ℚ) : WithTop ℚ) : WithBot (WithTop ℚ)) := by
  cases s <;> rfl

theorem clamp_low {x : ℚ} (low : x ≤ 0) :
    ((((x : ℚ) : WithTop ℚ) : WithBot (WithTop ℚ)) ⊔ ((0 : ℚ) : WithTop ℚ)) ⊓ ((1 : ℚ) : WithTop ℚ) = ((0 : ℚ) : WithTop ℚ) := by
  rw [sup_eq_right.mpr (by exact_mod_cast low), inf_eq_left.mpr (by exact_mod_cast zero_le_one)]

theorem clamp_high {x : ℚ} (high : 1 ≤ x) :
    ((((x : ℚ) : WithTop ℚ) : WithBot (WithTop ℚ)) ⊔ ((0 : ℚ) : WithTop ℚ)) ⊓ ((1 : ℚ) : WithTop ℚ) = ((1 : ℚ) : WithTop ℚ) := by
  rw [sup_eq_left.mpr (by exact_mod_cast zero_le_one.trans high), inf_eq_right.mpr (by exact_mod_cast high)]

theorem clamp_inside {x : ℚ} (low : 0 ≤ x) (high : x ≤ 1) :
    ((((x : ℚ) : WithTop ℚ) : WithBot (WithTop ℚ)) ⊔ ((0 : ℚ) : WithTop ℚ)) ⊓ ((1 : ℚ) : WithTop ℚ) = ((x : ℚ) : WithTop ℚ) := by
  rw [sup_eq_left.mpr (by exact_mod_cast low), inf_eq_left.mpr (by exact_mod_cast high)]

/-- A positive number determines its value. -/
theorem order_positive {v : Value} {c : ℚ} (pos : 0 < c) (nonneg : ∀ s m, v = .finite s m → 0 ≤ m)
    (order : F32.order v = some (((c : ℚ) : WithTop ℚ) : WithBot (WithTop ℚ))) : v = .finite false c := by
  rcases v with _ | (_ | _) | ⟨s, m⟩
  · cases order
  · simp [F32.order, ← WithBot.coe_top] at order
  · simp [F32.order] at order
  · rw [finite_order] at order
    have same : signed s m = c := WithTop.coe_injective (WithBot.coe_injective (Option.some.inj order))
    have := nonneg s m rfl
    cases s
    · simp only [signed, Bool.false_eq_true, ite_false] at same; rw [same]
    · simp only [signed, ite_true] at same; linarith

/-- Clamping the number that stands for the exact one is clamping the exact one. -/
theorem near_clamped {element : Element} {z w v : Value} (near : Near element z w) (nonneg : ∀ s m, v = .finite s m → 0 ≤ m)
    (clamped : Clamped w v) : ∃ exact, Clamped z exact ∧ element.roundOnce v = element.roundOnce exact := by
  rcases near with rfl | ⟨s, m, c, rfl, rfl, mPos, cPos, one, same⟩
  · exact ⟨v, clamped, rfl⟩
  have result := clamped _ (finite_order s c)
  by_cases inside : s = false ∧ m < 1
  · obtain ⟨rfl, small⟩ := inside
    have small' : c < 1 := lt_of_not_ge fun h => absurd (one.mpr h) (not_le.mpr small)
    simp only [signed, Bool.false_eq_true, ite_false] at result
    rw [clamp_inside cPos.le small'.le] at result
    refine ⟨.finite false m, fun p order => ?_, by rw [order_positive cPos nonneg result, same]⟩
    rw [finite_order] at order ⊢
    cases order
    simp only [signed, Bool.false_eq_true, ite_false]
    rw [clamp_inside mPos.le small.le]
  · refine ⟨v, fun p order => ?_, rfl⟩
    rw [finite_order] at order
    cases order
    rw [result]
    cases s with
    | true =>
      simp only [signed, ite_true]
      rw [clamp_low (by linarith), clamp_low (by linarith)]
    | false =>
      have large : 1 ≤ m := not_lt.mp fun h => inside ⟨rfl, h⟩
      simp only [signed, Bool.false_eq_true, ite_false]
      rw [clamp_high large, clamp_high (one.mp large)]

/-! ### The sticky code -/

/-- A code that is exact, odd and next to the number, or the largest one. -/
def CodeNear (code : ℕ) (m : ℚ) : Prop :=
  m < 2 ^ (128 : ℤ) ∧ (codeMagnitude code = m ∨
      code % 2 = 1 ∧ codeMagnitude (code - 1) < m ∧ m < codeMagnitude (code + 1)) ∨
    2 ^ (128 : ℤ) ≤ m ∧ code = 0x7f7fffff

theorem code_short (code : ℕ) (range : code ≤ 0x7f800000) : F64.Short (codeMagnitude code) := by
  obtain ⟨n, k, short, low, value⟩ := F32.codeMagnitude_grid code range
  exact ⟨n, k, by rw [abs_of_nonneg (by positivity)]; exact_mod_cast short.le.trans (by norm_num), by omega, by rw [value]; norm_num⟩

/-- `code` belongs to the rounded number, and the corrected code to the number itself. -/
theorem corrected_near {code : ℕ} {q : ℚ} (small : code < 0x7f800000) (some_ : 0 < F64.format.round q)
    (near : CodeNear code (F64.format.round q)) :
    (F64.format.round q = q → CodeNear code q) ∧
    (F64.format.round q < q → CodeNear (2 * (code / 2) + 1) q ∧ 2 * (code / 2) + 1 < 0x7f800000) ∧
    (q < F64.format.round q → 0 < code ∧ CodeNear (2 * ((code - 1) / 2) + 1) q ∧ 2 * ((code - 1) / 2) + 1 < 0x7f800000) := by
  set r := F64.format.round q with rounded
  have below (c : ℕ) (range : c ≤ 0x7f800000) (h : codeMagnitude c < r) : codeMagnitude c < q := by
    by_contra other
    exact absurd (F64.round_le (code_short c range) (not_lt.mp other)) (not_le.mpr h)
  have above (c : ℕ) (range : c ≤ 0x7f800000) (h : r < codeMagnitude c) : q < codeMagnitude c := by
    by_contra other
    exact absurd (F64.round_ge (code_short c range) (not_lt.mp other)) (not_le.mpr h)
  have zero : codeMagnitude 0 = 0 := by simp [codeMagnitude]
  have code₀ : 0 < code := by
    have : codeMagnitude 0 < codeMagnitude code := by rw [zero]; exact odd_positive some_ near
    exact codeMagnitude_mono.lt_iff_lt.mp this
  have top : codeMagnitude 0x7f800000 = 2 ^ (128 : ℤ) := codeMagnitude_top
  have under {c : ℕ} (h : c ≤ 0x7f800000) : codeMagnitude c ≤ 2 ^ (128 : ℤ) := top ▸ codeMagnitude_mono.monotone h
  -- An odd code keeps its place.
  have odd_ (odd : code % 2 = 1) (low : codeMagnitude (code - 1) < r) (high : r < codeMagnitude (code + 1)) : CodeNear code q :=
    .inl ⟨(above _ (by omega) high).trans_le (under (by omega)), .inr ⟨odd, below _ (by omega) low, above _ (by omega) high⟩⟩
  have step (c : ℕ) : codeMagnitude c < codeMagnitude (c + 1) := codeMagnitude_mono (Nat.lt_succ_self c)
  have previous : codeMagnitude (code - 1) < codeMagnitude code := codeMagnitude_mono (by omega)
  refine ⟨fun same => same ▸ near, fun less => ?_, fun more => ⟨code₀, ?_⟩⟩
  · rcases near with ⟨range, same | ⟨odd, low, high⟩⟩ | ⟨large, rfl⟩
    · rcases Nat.mod_two_eq_zero_or_one code with even | odd
      · rw [show 2 * (code / 2) + 1 = code + 1 by omega]
        have next : q < codeMagnitude (code + 2) :=
          above _ (by omega) (by rw [← same]; exact codeMagnitude_mono (by omega))
        refine ⟨.inl ⟨next.trans_le (under (by omega)), .inr ⟨by omega, ?_, next⟩⟩, by omega⟩
        rw [Nat.add_sub_cancel, same]
        exact less
      · rw [show 2 * (code / 2) + 1 = code by omega]
        exact ⟨odd_ odd (same ▸ previous) (same ▸ step code), small⟩
    · rw [show 2 * (code / 2) + 1 = code by omega]
      exact ⟨odd_ odd low high, small⟩
    · exact ⟨.inr ⟨large.trans less.le, by norm_num⟩, by norm_num⟩
  · rcases near with ⟨range, same | ⟨odd, low, high⟩⟩ | ⟨large, rfl⟩
    · rcases Nat.mod_two_eq_zero_or_one code with even | odd
      · rw [show 2 * ((code - 1) / 2) + 1 = code - 1 by omega]
        have last : codeMagnitude (code - 1 - 1) < q := below _ (by omega) (by rw [← same]; exact codeMagnitude_mono (by omega))
        refine ⟨.inl ⟨more.trans range, .inr ⟨by omega, last, ?_⟩⟩, by omega⟩
        rw [Nat.sub_add_cancel code₀, same]
        exact more
      · rw [show 2 * ((code - 1) / 2) + 1 = code by omega]
        exact ⟨odd_ odd (same ▸ previous) (same ▸ step code), small⟩
    · rw [show 2 * ((code - 1) / 2) + 1 = code by omega]
      exact ⟨odd_ odd low high, small⟩
    · rw [show 2 * ((0x7f7fffff - 1) / 2) + 1 = 0x7f7fffff by norm_num]
      refine ⟨?_, by norm_num⟩
      rcases lt_or_ge q (2 ^ (128 : ℤ)) with range | large'
      · refine .inl ⟨range, .inr ⟨by norm_num, ?_, by rw [show 0x7f7fffff + 1 = 0x7f800000 by norm_num, top]; exact range⟩⟩
        refine below _ (by norm_num) (lt_of_lt_of_le ?_ large)
        rw [← top]
        exact codeMagnitude_mono (by norm_num)
      · exact .inr ⟨large', rfl⟩

/-- `F32.sticky` on a code with a sign. -/
theorem sticky_word (code : ℕ) (small : code < 0x7f800000) (high : Word) (above below : Bool) :
    F32.sticky (BitVec.ofNat 32 code ||| 0x80000000 &&& high) above below =
      BitVec.ofNat 32 (if above || below then
        2 * ((if (if high.getLsbD 31 then above else below) then code - 1 else code) / 2) + 1 else code) ||| 0x80000000 &&& high ∨
      code = 0 := by
  rcases Nat.eq_zero_or_pos code with none_ | some_
  · exact .inr none_
  left
  have sign : (0x80000000 &&& high : Word) = if high.getLsbD 31 then 0x80000000 else 0 := by
    rw [F32.sign_eq]
    apply BitVec.eq_of_toNat_eq
    have := high.isLt
    have field : (0x80000000 &&& high : Word).toNat = high.toNat / 2 ^ 31 * 2 ^ 31 := by
      have : (0x80000000 &&& high : Word) = (high >>> 31) <<< 31 := by
        apply BitVec.eq_of_getLsbD_eq
        intro i inside
        rw [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
        have mask : (0x80000000 : Word).getLsbD i = decide (i = 31) := by
          have : ∀ i < 32, (0x80000000 : Word).getLsbD i = decide (i = 31) := by decide
          exact this i inside
        rw [mask]
        by_cases top : i = 31
        · subst top; simp
        · simp [top, show i < 31 by omega]
      rw [this, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
      omega
    rw [field]
    split_ifs with h
    · have := of_decide_eq_true h
      rw [show high.toNat / 2 ^ 31 = 1 by omega]; rfl
    · have := of_decide_eq_false (Bool.not_eq_true _ ▸ h)
      rw [show high.toNat / 2 ^ 31 = 0 by omega]; rfl
  rw [sign]
  have join (c : ℕ) (range : c < 2 ^ 31) (s : Bool) :
      (BitVec.ofNat 32 c ||| if s then 0x80000000 else 0 : Word) = BitVec.ofNat 32 ((if s then 2 ^ 31 else 0) + c) := by
    cases s
    · simp
    · apply BitVec.eq_of_toNat_eq
      simp only [ite_true]
      rw [BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.or_comm]
      exact (Nat.two_pow_add_eq_or_of_lt (i := 31) range 1).symm
  have bit (s : Bool) : (BitVec.ofNat 32 ((if s then 2 ^ 31 else 0) + code) : Word).getLsbD 31 = s := by
    rw [F32.sign_eq, BitVec.toNat_ofNat]
    cases s
    · simp only [Bool.false_eq_true, ite_false, decide_eq_false_iff_not]; omega
    · simp only [ite_true, decide_eq_true_eq]; omega
  generalize high.getLsbD 31 = s
  rw [join code (by omega), F32.sticky, bit]
  generalize inward : (if s then above else below) = inside
  have any : inside = true → (above || below) = true := by
    intro h; cases s <;> simp_all
  have minus : (BitVec.ofNat 32 ((if s then 2 ^ 31 else 0) + code) - if inside then 1 else 0 : Word) =
      BitVec.ofNat 32 ((if s then 2 ^ 31 else 0) + if inside then code - 1 else code) := by
    cases inside
    · simp
    · apply BitVec.eq_of_toNat_eq
      simp only [ite_true, BitVec.toNat_sub, BitVec.toNat_ofNat, show (1 : Word).toNat = 1 from rfl]
      cases s <;> simp only [ite_true, ite_false, Bool.false_eq_true] <;> omega
  simp only [minus]
  cases flag : above || below with
  | false =>
    cases inside with
    | true => exact absurd (any rfl) (by rw [flag]; simp)
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      rw [join code (by omega)]
      exact BitVec.or_zero
  | true =>
    simp only [ite_true]
    rw [join _ (by split_ifs <;> omega)]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by split_ifs <;> omega),
      Nat.mod_eq_of_lt (by split_ifs <;> omega)]
    refine (F32.or_one _).trans ?_
    cases s <;> cases inside <;> simp only [ite_true, ite_false, Bool.false_eq_true] <;> omega

/-- The corrected word stands for the exact number. -/
theorem sticky_near (target : Target) (high low : Word) (element : Element) (short : element = .f16 ∨ element = .bf16) (result : Exact)
    (above below : Bool) (value : F64.decode (high ++ low) = result.round F64.rounded)
    (sides : ∀ q zero, result = .number q zero → |q| ≤ 2 ^ (1000 : ℤ) ∧ (q ≠ 0 → 2 ^ (-900 : ℤ) ≤ |q|) ∧
      above = decide (F64.format.round q < q) ∧ below = decide (q < F64.format.round q))
    (special : (∀ q zero, result ≠ .number q zero) → above = false ∧ below = false) :
    Near element result.value (F32.decode (F32.sticky (oddWord target high low) above below)) := by
  obtain ⟨nan, inf, zero_, number⟩ := odd_word_parts target high low
  have idle (word : Word) : F32.sticky word false false = word := by
    simp only [F32.sticky, ite_self, Bool.false_eq_true, Bool.or_self, ite_false]
    exact BitVec.or_zero.trans (BitVec.sub_zero ..)
  cases result with
  | nan =>
    obtain ⟨rfl, rfl⟩ := special nofun
    rw [idle]
    exact .inl (nan value)
  | inf s =>
    obtain ⟨rfl, rfl⟩ := special nofun
    rw [idle]
    exact .inl (inf s value)
  | number q zero =>
    obtain ⟨large, tiny, rfl, rfl⟩ := sides q zero rfl
    rcases eq_or_ne q 0 with rfl | nonzero
    · rw [F64.round_zero, decide_eq_false (lt_irrefl _), idle]
      left
      rw [zero_ zero (by rw [value]; simp [Exact.round, F64.rounded])]
      simp [Exact.value]
    obtain ⟨s, m, finite, same⟩ := F64.rounded_number (x := q) (large.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))) zero
    have finite : F64.decode (high ++ low) = .finite s m := value.trans finite
    have mNonneg := F64.finite_nonneg finite
    have least : F64.Short (2 ^ (-900 : ℤ)) := F64.short_power _ (by norm_num)
    have tiny := tiny nonzero
    have unit : (0 : ℚ) < 2 ^ (-900 : ℤ) := by positivity
    -- The sign of the number is the sign of its rounding.
    have parts : q = signed s |q| ∧ m = F64.format.round |q| := by
      rcases lt_or_gt_of_ne nonzero with negative | positive
      · rw [abs_of_neg negative] at tiny ⊢
        have : F64.format.round q ≤ -2 ^ (-900 : ℤ) := F64.round_le least.neg (by linarith)
        cases s with
        | true =>
          simp only [signed, ite_true] at same ⊢
          exact ⟨by ring, by rw [F64.round_neg]; linarith⟩
        | false => simp only [signed, Bool.false_eq_true, ite_false] at same; linarith
      · rw [abs_of_pos positive] at tiny ⊢
        have : 2 ^ (-900 : ℤ) ≤ F64.format.round q := F64.round_ge least tiny
        cases s with
        | false =>
          simp only [signed, Bool.false_eq_true, ite_false] at same ⊢
          exact ⟨trivial, same⟩
        | true => simp only [signed, ite_true] at same; linarith
    have qPos : 0 < |q| := abs_pos.mpr nonzero
    have mPos : 0 < F64.format.round |q| := unit.trans_le (F64.round_ge least tiny)
    obtain ⟨sign, code, small, word, near⟩ := number s m finite (parts.2 ▸ mPos)
    rw [parts.2] at near
    obtain ⟨level, up, down⟩ := corrected_near small mPos near
    have sNeg : decide (q < 0) = s := by
      rw [parts.1]
      cases s <;> simp only [signed, ite_true, Bool.false_eq_true, ite_false, decide_eq_true_eq, decide_eq_false_iff_not] <;> linarith
    have someCode : code ≠ 0 := by
      rintro rfl
      have := odd_positive mPos near
      simp [codeMagnitude] at this
    have fixed := (sticky_word code small high (decide (F64.format.round q < q)) (decide (q < F64.format.round q))).resolve_right someCode
    rw [word, fixed, sign]
    -- In both signs the code moves towards zero when the exact magnitude is smaller.
    have magnitude : (if s then decide (F64.format.round q < q) else decide (q < F64.format.round q)) = decide (|q| < F64.format.round |q|) ∧
        (decide (F64.format.round q < q) || decide (q < F64.format.round q)) = decide (F64.format.round |q| ≠ |q|) := by
      have rewritten : F64.format.round q = signed s (F64.format.round |q|) := by rw [← same, parts.2]
      generalize F64.format.round |q| = r at rewritten
      rw [rewritten]
      generalize |q| = a at parts
      rw [parts.1]
      cases s <;> simp only [signed, ite_true, ite_false, Bool.false_eq_true, neg_lt_neg_iff, ← Bool.decide_or, true_and] <;>
        refine decide_eq_decide.mpr ?_ <;> rw [ne_iff_lt_or_gt]
      exact or_comm
    rw [magnitude.1, magnitude.2]
    have conclude (c : ℕ) (range : c < 0x7f800000) (close : CodeNear c |q|) :
        Near element (Exact.number q zero).value (F32.decode (BitVec.ofNat 32 c ||| 0x80000000 &&& high)) := by
      rw [(F32.decode_sign _ high).2.2 _ (F32.decode_code c range), sign]
      have cPos := odd_positive qPos close
      have rounds := odd_rounds range qPos cPos close s
      have shown : (Exact.number q zero).value = .finite s |q| := by rw [Exact.value, ite_eq_right nonzero, sNeg]
      rw [shown]
      refine .inr ⟨s, |q|, codeMagnitude c, rfl, rfl, qPos, cPos, ?_, ?_⟩
      · rcases close with ⟨small', close⟩ | ⟨large', rfl⟩
        · have := (F64.odd_cell (p := 8) (emin := -126) range small' (by norm_num) (by norm_num) close 1 0 (by norm_num) (by norm_num)).1
          simpa using this
        · refine iff_of_true (le_trans (by norm_num) large') ?_
          norm_num [codeMagnitude]
      · rcases short with rfl | rfl
        · exact rounds.1
        · exact rounds.2
    rcases lt_trichotomy (F64.format.round |q|) |q| with less | equal | more
    · obtain ⟨close, range⟩ := up less
      rw [decide_eq_true less.ne, decide_eq_false (not_lt.mpr less.le)]
      exact conclude _ range close
    · rw [decide_eq_false (not_not.mpr equal)]
      exact conclude _ small (level equal)
    · obtain ⟨-, close, range⟩ := down more
      rw [decide_eq_true more.ne', decide_eq_true more]
      exact conclude _ range close

end AMDGPU.Lowering.Rows
