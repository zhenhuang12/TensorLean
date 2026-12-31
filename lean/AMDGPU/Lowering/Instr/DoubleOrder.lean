import AMDGPU.Lowering.Instr.DoubleOrderSpec
import AMDGPU.Lowering.Instr.DoubleRows
import AMDGPU.Lowering.Instr.FieldRows
import AMDGPU.Lowering.Instr.MixedFma
import AMDGPU.Lowering.Instr.WarpWords

/-! Proofs for `setp`, `min`, `max`, `neg` and `abs` of `.f64`. -/

namespace AMDGPU.Lowering.Rows

open F32 (order)

/-- A register pair as an operand. -/
def pairCode (r : Regs) (lane : Fin 64) (source : Nat × Bool) : Double := r.fsrc64 lane ⟨.vgpr source.1, source.2⟩

theorem less_all (pairs : List ((Nat × Bool) × (Nat × Bool))) (p : Nat) (r : Regs) (free : p + 2 * pairs.length ≤ execReg) :
    ∃ r', Run (lessAll p pairs) r r' ∧
      (∀ (index : Nat) pair, pairs[index]? = some pair → ∀ lane, r'.mask (p + 2 * index) lane =
        (r.exec[lane] && F64.less (pairCode r lane pair.1) (pairCode r lane pair.2))) ∧
      Keeps r r' [] ((List.range (2 * pairs.length)).map (p + ·)) := by
  induction pairs generalizing p r with
  | nil => exact ⟨r, .nil _, fun _ _ found => by simp at found, .refl r⟩
  | cons pair rest induct =>
    simp only [List.length_cons] at free
    obtain ⟨r₁, run₁, masks₁, keeps₁⟩ := compare_doubles r p ⟨.vgpr pair.1.1, pair.1.2⟩ ⟨.vgpr pair.2.1, pair.2.2⟩
    obtain ⟨r₂, run₂, masks₂, keeps₂⟩ := induct (p + 2) r₁ (by omega)
    have exec : r₁.exec = r.exec := keeps₁.sameExec fun index member => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      omega
    have same : ∀ lane source, pairCode r₁ lane source = pairCode r lane source := fun lane source => by
      simp only [pairCode, Regs.fsrc64, Regs.vsrc64, keeps₁.1 _ List.not_mem_nil]
    refine ⟨r₂, run₁.append run₂, fun index found member lane => ?_, (keeps₁.append keeps₂).mono (by simp) ?_⟩
    · match index with
      | 0 =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at member
        subst member
        rw [Nat.mul_zero, Nat.add_zero, keeps₂.sameMask p (by simp; omega) (by simp; omega)]
        exact masks₁ lane
      | index + 1 =>
        rw [List.getElem?_cons_succ] at member
        have value := masks₂ index found member lane
        rw [exec, same, same] at value
        rw [show p + 2 * (index + 1) = p + 2 + 2 * index by omega, value]
    · intro index member
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map, List.mem_range] at member
      simp only [List.length_cons, List.mem_map, List.mem_range]
      rcases member with (rfl | rfl) | ⟨k, bound, rfl⟩
      · exact ⟨0, by omega, rfl⟩
      · exact ⟨1, by omega, rfl⟩
      · exact ⟨k + 2, by omega, by omega⟩

def minusInfinity : Double := 0xfff0000000000000

theorem decode_minusInfinity : F64.decode minusInfinity = .inf true := by
  simp [minusInfinity, F64.decode, F64.exponent]

theorem decode_infinity : F64.decode (minusInfinity ^^^ 0x8000000000000000) = .inf false := by
  rw [double_negate, decode_minusInfinity]
  rfl

/-- What the six comparisons say about two codes. -/
def orderFlags (x y : Double) : List Bool :=
  [F64.less x y, F64.less y x, F64.less minusInfinity x, F64.less x (minusInfinity ^^^ 0x8000000000000000),
    F64.less minusInfinity y, F64.less y (minusInfinity ^^^ 0x8000000000000000)]

theorem double_implements {code : Code} {outputs : List RegWidth} {result : Double → Double → List Nat × List Bool}
    (closed : code.Closed 6) (size : code.words.length = regCount outputs) (small : code.Allocatable)
    (correct : ∀ a a' b b' : Word, let found := code.eval [a, a', b, b'] (orderFlags (a' ++ a) (b' ++ b))
      values outputs found.1 = (result (a' ++ a) (b' ++ b)).1 ∧ found.2 = (result (a' ++ a) (b' ++ b)).2) :
    DoubleImplements code outputs result := by
  intro dst masks a b temp p r awayA awayB awayResult awayMasks fits maskCount
  have after : Implements code [.w32, .w32, .w32, .w32] 6 outputs fun operands flags =>
      let found := code.eval (operands.map (BitVec.ofNat 32)) flags
      some (values outputs found.1, found.2) := by
    refine implements closed size small fun sources bits count flags expected found => ?_
    match sources, count with
    | [x, y, z, w], _ =>
      cases found
      have back : (values [.w32, .w32, .w32, .w32] [x, y, z, w]).map (BitVec.ofNat 32) = [x, y, z, w] := by
        change [BitVec.ofNat 32 x.toNat, BitVec.ofNat 32 y.toNat, BitVec.ofNat 32 z.toNat, BitVec.ofNat 32 w.toNat] = _
        simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
      rw [back]
      exact ⟨rfl, rfl⟩
  have limit : p + 12 ≤ execReg := by
    have := fits.exec
    simp only [doublePlacement] at this
    omega
  obtain ⟨r₁, run₁, writes₁, keeps₁⟩ := vector_step (r := r) (instr := .vop1 .mov temp (.scalar (.lit 0)))
    (value := fun _ => 0) fun _ => rfl
  obtain ⟨r₂, run₂, writes₂, keeps₂⟩ := vector_step (r := r₁) (instr := .vop1 .mov (temp + 1) (.scalar (.lit 0xfff00000)))
    (value := fun _ => 0xfff00000) fun _ => rfl
  let pairs : List ((Nat × Bool) × (Nat × Bool)) := [((a, false), (b, false)), ((b, false), (a, false)),
    ((temp, false), (a, false)), ((a, false), (temp, true)), ((temp, false), (b, false)), ((b, false), (temp, true))]
  obtain ⟨r₃, run₃, masks₃, keeps₃⟩ := less_all pairs p r₂ (by simp only [pairs, List.length_cons, List.length_nil]; omega)
  have keeps₂' : Keeps r r₂ [temp, temp + 1] [] := (keeps₁.append keeps₂).mono (by simp) (by simp)
  have keepsAll := keeps₂'.append keeps₃
  have exec₂ : r₂.exec = r.exec := keeps₂'.sameExec (by simp)
  have exec₃ : r₃.exec = r.exec := keepsAll.sameExec fun index member => by
    simp only [pairs, List.nil_append, List.mem_map, List.mem_range, List.length_cons, List.length_nil] at member
    omega
  obtain ⟨-, -, runs⟩ := after
  obtain ⟨r₄, words, bits, run₄, values₄, writes₄, masks₄, keeps₄⟩ := runs (doublePlacement dst masks a b temp p) r₃ fits rfl rfl
    maskCount
  have vector : ∀ index : Nat, index ≠ temp → index ≠ temp + 1 → r₃.vgpr index = r.vgpr index := fun index first second =>
    keepsAll.1 index (by simp [first, second])
  refine ⟨r₄, words, bits, (run₁.append (run₂.append run₃)).append run₄, fun lane active => ?_, fun index bound lane => ?_,
    fun index low member lane => ?_, (keepsAll.append keeps₄).mono (by simp) (by simp [pairs])⟩
  · have found := values₄ lane _ rfl
    have active₂ : r₂.exec[lane] = true := by rw [exec₂]; exact active
    have high : (r₂.vgpr (temp + 1))[lane] = 0xfff00000 := writes₂.active lane (by rw [keeps₁.sameExec (by simp)]; exact active)
    have low : (r₂.vgpr temp)[lane] = 0 := by
      rw [keeps₂.1 temp (by simp)]
      exact writes₁.active lane active
    have code₂ : ∀ source : Nat, source ≠ temp → source ≠ temp + 1 → source + 1 ≠ temp →
        pairCode r₂ lane (source, false) = (r.vgpr (source + 1))[lane] ++ (r.vgpr source)[lane] := fun source h₁ h₂ h₃ => by
      simp only [pairCode, Regs.fsrc64, Regs.vsrc64, Bool.false_eq_true, ite_false]
      rw [keeps₂'.1 source (by simp [h₁, h₂]), keeps₂'.1 (source + 1) (by simp [h₃]; omega)]
    have least : pairCode r₂ lane (temp, false) = minusInfinity := by
      simp only [pairCode, Regs.fsrc64, Regs.vsrc64, Bool.false_eq_true, ite_false, high, low]
      rfl
    have most : pairCode r₂ lane (temp, true) = minusInfinity ^^^ 0x8000000000000000 := by
      simp only [pairCode, Regs.fsrc64, Regs.vsrc64, ite_true, high, low]
      rfl
    have codeA := code₂ a (by omega) (by omega) (by omega)
    have codeB := code₂ b (by omega) (by omega) (by omega)
    have flags : [p, p + 2, p + 4, p + 6, p + 8, p + 10].map (r₃.mask · lane) =
        orderFlags ((r.vgpr (a + 1))[lane] ++ (r.vgpr a)[lane]) ((r.vgpr (b + 1))[lane] ++ (r.vgpr b)[lane]) := by
      have m₀ := masks₃ 0 _ rfl lane
      have m₁ := masks₃ 1 _ rfl lane
      have m₂ := masks₃ 2 _ rfl lane
      have m₃ := masks₃ 3 _ rfl lane
      have m₄ := masks₃ 4 _ rfl lane
      have m₅ := masks₃ 5 _ rfl lane
      simp only [active₂, Bool.true_and, codeA, codeB, least, most] at m₀ m₁ m₂ m₃ m₄ m₅
      simp only [List.map_cons, List.map_nil, orderFlags, ← m₀, ← m₁, ← m₂, ← m₃, ← m₄, ← m₅]
      rfl
    have sources : (values [.w32, .w32, .w32, .w32] ((doublePlacement dst masks a b temp p).sources.map (r₃.vsrc lane))).map
        (BitVec.ofNat 32) = [(r.vgpr a)[lane], (r.vgpr (a + 1))[lane], (r.vgpr b)[lane], (r.vgpr (b + 1))[lane]] := by
      change [BitVec.ofNat 32 (r₃.vgpr a)[lane].toNat, BitVec.ofNat 32 (r₃.vgpr (a + 1))[lane].toNat,
        BitVec.ofNat 32 (r₃.vgpr b)[lane].toNat, BitVec.ofNat 32 (r₃.vgpr (b + 1))[lane].toNat] = _
      simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
      rw [vector a (by omega) (by omega), vector (a + 1) (by omega) (by omega), vector b (by omega) (by omega),
        vector (b + 1) (by omega) (by omega)]
    have flags' : (doublePlacement dst masks a b temp p).predicates.map (r₃.mask · lane) = _ := flags
    rw [sources, flags'] at found
    have right := correct (r.vgpr a)[lane] (r.vgpr (a + 1))[lane] (r.vgpr b)[lane] (r.vgpr (b + 1))[lane]
    exact ⟨found.1.trans right.1, found.2.trans right.2⟩
  · have write := writes₄ index bound lane
    rw [exec₃] at write
    change (r₄.vgpr (dst + index))[lane] = if r.exec[lane] = true then (words lane).getD index 0 else
      (r₃.vgpr (dst + index))[lane] at write
    rw [write]
    by_cases active : r.exec[lane] = true
    · simp only [active, ite_true]
    · have outside : dst + index ≠ temp ∧ dst + index ≠ temp + 1 := by omega
      simp only [active]
      rw [vector _ outside.1 outside.2]
  · have value := masks₄ index low member lane
    rw [exec₃] at value
    rw [value]
    split_ifs
    · rfl
    · have away := awayMasks low (List.mem_of_getElem? member)
      have outside : ∀ k, (k = low ∨ k = low + 1) → k ∉ ([] : List Nat) ++ (List.range (2 * pairs.length)).map (p + ·) := by
        intro k place inside
        simp only [pairs, List.nil_append, List.mem_map, List.mem_range, List.length_cons, List.length_nil] at inside
        omega
      exact keepsAll.sameMask low (outside _ (.inl rfl)) (outside _ (.inr rfl)) lane

/-! ### The rows -/

/-- The flags of two codes that are not NaNs. -/
theorem flags_ordered {x y : Double} {p q : WithBot (WithTop ℚ)} (first : order (F64.decode x) = some p)
    (second : order (F64.decode y) = some q) : F64.less x y = decide (p < q) ∧ F64.less y x = decide (q < p) ∧
      (F64.less minusInfinity x || F64.less x (minusInfinity ^^^ 0x8000000000000000)) = true ∧
      (F64.less minusInfinity y || F64.less y (minusInfinity ^^^ 0x8000000000000000)) = true := by
  have low : order (F64.decode minusInfinity) = some ⊥ := by rw [decode_minusInfinity]; rfl
  have high : order (F64.decode (minusInfinity ^^^ 0x8000000000000000)) = some ⊤ := by rw [decode_infinity]; rfl
  have number : ∀ (z : Double) (k : WithBot (WithTop ℚ)), order (F64.decode z) = some k →
      (F64.less minusInfinity z || F64.less z (minusInfinity ^^^ 0x8000000000000000)) = true := by
    intro z k found
    rw [less_order _ _ _ _ low found, less_order _ _ _ _ found high, ← Bool.decide_or, decide_eq_true_eq]
    rcases eq_or_ne k ⊥ with rfl | above
    · exact .inr bot_lt_top
    · exact .inl (bot_lt_iff_ne_bot.mpr above)
  exact ⟨less_order _ _ _ _ first second, less_order _ _ _ _ second first, number x p first, number y q second⟩

theorem less_nan {x : Double} (nan : order (F64.decode x) = none) (y : Double) :
    F64.less x y = false ∧ F64.less y x = false := by
  have value : F64.decode x = .nan := by
    cases found : F64.decode x with
    | nan => rfl
    | inf negative => rw [found] at nan; cases negative <;> cases nan
    | finite negative magnitude => rw [found] at nan; cases nan
  constructor
  · simp [F64.less, value]
  · unfold F64.less
    rw [value]
    cases F64.decode y <;> rfl

theorem double_predicate_expected : DoublePredicateExpected := by
  intro compare unordered
  refine double_implements (by cases compare <;> cases unordered <;> decide) rfl
    (by cases compare <;> cases unordered <;> decide) fun a a' b b' => ?_
  generalize a' ++ a = x
  generalize b' ++ b = y
  refine ⟨rfl, ?_⟩
  have evaluated : ((compare.doubleCode unordered).eval [a, a', b, b'] (orderFlags x y)).2 =
      let numberA := F64.less minusInfinity x || F64.less x (minusInfinity ^^^ 0x8000000000000000)
      let numberB := F64.less minusInfinity y || F64.less y (minusInfinity ^^^ 0x8000000000000000)
      let both := numberA && numberB
      let holds := match compare with
        | .eq => both && !(F64.less x y || F64.less y x)
        | .ne => F64.less x y || F64.less y x
        | .lt => F64.less x y
        | .le => both && !F64.less y x
        | .gt => F64.less y x
        | .ge => both && !F64.less x y
        | .num => both
        | .nan => false
      let result := if unordered then holds || !both else holds
      [result, !result] := by
    simp only [FloatCompare.doubleCode, orderedSteps, orderFlags]
    cases compare <;> cases unordered <;> simp only [FloatCompare.doubleStep] <;> evaluate <;>
      simp only [Bool.or_self, Bool.and_not_self]
  rw [evaluated]
  cases first : order (F64.decode x) with
  | none =>
    have flags := fun z => less_nan first z
    simp only [(flags _).1, (flags _).2]
    cases compare <;> cases unordered <;> simp
  | some p =>
    cases second : order (F64.decode y) with
    | none =>
      have flags := fun z => less_nan second z
      simp only [(flags _).1, (flags _).2]
      cases compare <;> cases unordered <;> simp
    | some q =>
      obtain ⟨less, greater, numberA, numberB⟩ := flags_ordered first second
      simp only [less, greater, numberA, numberB]
      have total := lt_trichotomy p q
      cases compare <;> cases unordered <;> simp only [FloatCompare.holds] <;>
        rcases total with below | same | above <;>
        simp_all [ne_of_lt, ne_of_gt, le_of_lt, not_lt_of_gt, not_le_of_gt]

theorem code_of_words (a a' : Word) : values [.w64] [a, a'] = [(a' ++ a).toNat] := by
  rw [wide_append]
  rfl

theorem double_extreme_expected : DoubleExtremeExpected := by
  intro most
  refine double_implements (by cases most <;> decide) rfl (by cases most <;> decide) fun a a' b b' => ?_
  let x := a' ++ a
  let y := b' ++ b
  let other := (if most then F64.less x y else F64.less y x) ||
    !(F64.less minusInfinity x || F64.less x (minusInfinity ^^^ 0x8000000000000000))
  have evaluated : (doubleExtreme most).eval [a, a', b, b'] (orderFlags x y) =
      ([if other then b else a, if other then b' else a'], []) := by
    simp only [doubleExtreme, orderedSteps, orderFlags, other]
    cases most <;> evaluate <;> rfl
  change let found := (doubleExtreme most).eval [a, a', b, b'] (orderFlags x y); _
  rw [evaluated]
  refine ⟨?_, rfl⟩
  have chosen : values [.w64] [if other then b else a, if other then b' else a'] = [(if other then y else x).toNat] := by
    cases other <;> exact code_of_words _ _
  rw [chosen]
  refine congrArg (fun code : Double => [code.toNat]) ?_
  change (if other then y else x) = extremeOf most x y
  simp only [other, extremeOf]
  cases first : order (F64.decode x) with
  | none =>
    have flags := fun z => less_nan first z
    simp only [(flags _).1, (flags _).2]
    cases most <;> simp
  | some p =>
    have numberX := (flags_ordered first first).2.2.1
    simp only [numberX, Bool.not_true, Bool.or_false]
    cases second : order (F64.decode y) with
    | none =>
      have flags := fun z => less_nan second z
      simp only [(flags _).1, (flags _).2]
      cases most <;> simp
    | some q =>
      obtain ⟨less, greater, -, -⟩ := flags_ordered first second
      simp only [less, greater]
      cases most <;> simp

theorem double_magnitude (bits : Double) : F64.decode (bits &&& 0x7fffffffffffffff) = magnitudeValue (F64.decode bits) := by
  have sign : (bits &&& 0x7fffffffffffffff).getLsbD 63 = false := by
    rw [BitVec.getLsbD_and, show (0x7fffffffffffffff : Double).getLsbD 63 = false by decide, Bool.and_false]
  have exponent : (bits &&& 0x7fffffffffffffff).extractLsb' 52 11 = bits.extractLsb' 52 11 := by
    rw [BitVec.extractLsb'_and, show (0x7fffffffffffffff : Double).extractLsb' 52 11 = BitVec.allOnes 11 by decide,
      BitVec.and_allOnes]
  have mantissa : (bits &&& 0x7fffffffffffffff).extractLsb' 0 52 = bits.extractLsb' 0 52 := by
    rw [BitVec.extractLsb'_and, show (0x7fffffffffffffff : Double).extractLsb' 0 52 = BitVec.allOnes 52 by decide,
      BitVec.and_allOnes]
  simp only [F64.decode, F64.exponent, sign, exponent, mantissa]
  by_cases top : (bits.extractLsb' 52 11).toNat = 2047
  · by_cases whole : (bits.extractLsb' 0 52).toNat = 0 <;> simp only [top, whole, ite_true, ite_false, magnitudeValue]
  · by_cases bottom : (bits.extractLsb' 52 11).toNat = 0
    · simp [bottom, magnitudeValue]
    · simp only [top, bottom, ite_false, magnitudeValue]

theorem double_sign_expected : DoubleSignExpected := by
  have back : ∀ a a' : Word, BitVec.ofNat 64 ((values [.w64] [a, a']).getD 0 0) = a' ++ a := fun a a' => by
    rw [code_of_words]
    exact (BitVec.ofNat_toNat 64 _).trans (BitVec.setWidth_eq _)
  refine ⟨?_, ?_, fun code => ⟨double_negate code, double_magnitude code⟩⟩
  · refine implements (by decide) rfl (by decide) fun sources bits count none expected found => ?_
    match sources, count with
    | [a, a'], _ =>
      cases found
      refine ⟨?_, rfl⟩
      rw [back]
      change values [.w64] [a, (0x80000000 : Word) ^^^ a'] = _
      rw [code_of_words]
      have same : ((0x80000000 : Word) ^^^ a') ++ a = (a' ++ a) ^^^ ((0x80000000 : Word) ++ (0 : Word)) := by
        rw [BitVec.xor_append, BitVec.xor_comm]
        exact congrArg _ (BitVec.xor_zero).symm
      rw [same]
      rfl
  · refine implements (by decide) rfl (by decide) fun sources bits count none expected found => ?_
    match sources, count with
    | [a, a'], _ =>
      cases found
      refine ⟨?_, rfl⟩
      rw [back]
      change values [.w64] [a, (0x7fffffff : Word) &&& a'] = _
      rw [code_of_words]
      have same : ((0x7fffffff : Word) &&& a') ++ a = (a' ++ a) &&& ((0x7fffffff : Word) ++ BitVec.allOnes 32) := by
        rw [BitVec.and_append, BitVec.and_comm]
        exact congrArg _ (BitVec.and_allOnes).symm
      rw [same]
      rfl

end AMDGPU.Lowering.Rows
