import AMDGPU.Lowering.Instr.ElementArithmetic
import AMDGPU.Lowering.Instr.FieldRows
import AMDGPU.Lowering.Instr.Half
import AMDGPU.Lowering.Instr.HalfOrderSpec
import AMDGPU.Lowering.Instr.ProductRows

/-! Proofs for comparison, `min`, `max`, `neg` and `abs` of the types of 16 bits. -/

namespace AMDGPU.Lowering.Rows

open F32 (order decode)

/-! ### Widening -/

theorem widen_half (target : Target) (element : Element) (short : element = .f16 ∨ element = .bf16) (dst : Nat) (source : VSrc)
    (high : Bool) (r : Regs) :
    ∃ r', Run (widenHalf target element dst source high) r r' ∧
      (∀ lane : Fin 64, r.exec[lane] = true → decode (r'.vgpr dst)[lane] = halfValue element (r.vsrc lane source) high) ∧
      Keeps r r' [dst] [] := by
  obtain ⟨r₁, run₁, writes₁, keeps₁⟩ := vector_step (r := r)
    (instr := .vop2 .lshrrev dst (.scalar (.lit (if high then 16 else 0))) source)
    (value := fun lane => halfWord (r.vsrc lane source) high) (by cases high <;> exact fun _ => rfl)
  have exec : r₁.exec = r.exec := keeps₁.sameExec (by simp)
  rcases short with rfl | rfl
  · obtain ⟨r₂, run₂, writes₂, keeps₂⟩ := vector_step (r := r₁) (instr := .fop1 target .cvtF32F16 dst ⟨.vgpr dst, false⟩)
      (value := fun lane => F16.toF32 target (r₁.vgpr dst)[lane]) fun _ => rfl
    refine ⟨r₂, run₁.append run₂, fun lane on => ?_, (keeps₁.append keeps₂).mono (by simp) (by simp)⟩
    rw [writes₂.active lane (by rw [exec]; exact on), writes₁.active lane on, F16.decode_toF32]
    rfl
  · obtain ⟨r₂, run₂, writes₂, keeps₂⟩ := vector_step (r := r₁) (instr := .vop2 .lshlrev dst (.scalar (.lit 16)) (.vgpr dst))
      (value := fun lane => VOp2.lshlrev.eval 16 (r₁.vgpr dst)[lane]) fun _ => rfl
    refine ⟨r₂, run₁.append run₂, fun lane on => ?_, (keeps₁.append keeps₂).mono (by simp) (by simp)⟩
    rw [writes₂.active lane (by rw [exec]; exact on), writes₁.active lane on, widen_bf16]
    rfl

theorem half_implements {element : Element} (short : element = .f16 ∨ element = .bf16) {code : Code} {outputs : List RegWidth}
    {result : Word → Word → List Nat × List Bool} (closed : code.Closed 0) (size : code.words.length = regCount outputs)
    (small : code.Allocatable)
    (correct : ∀ a b la lb ha hb : Word, decode la = halfValue element a false → decode lb = halfValue element b false →
      decode ha = halfValue element a true → decode hb = halfValue element b true →
      let found := code.eval [a, b, la, lb, ha, hb] []
      values outputs found.1 = (result a b).1 ∧ found.2 = (result a b).2) :
    HalfImplements element code outputs result := by
  intro target dst masks a b temp p r vector awayResult fits maskCount
  have after : Implements code [.w32, .w32, .w32, .w32, .w32, .w32] 0 outputs fun operands flags =>
      let found := code.eval (operands.map (BitVec.ofNat 32)) flags
      some (values outputs found.1, found.2) := by
    refine implements closed size small fun sources bits count flags expected found => ?_
    match sources, count with
    | [x, y, z, w, u, v], _ =>
      cases found
      have back : (values [.w32, .w32, .w32, .w32, .w32, .w32] [x, y, z, w, u, v]).map (BitVec.ofNat 32) =
          [x, y, z, w, u, v] := by
        change [BitVec.ofNat 32 x.toNat, BitVec.ofNat 32 y.toNat, BitVec.ofNat 32 z.toNat, BitVec.ofNat 32 w.toNat,
          BitVec.ofNat 32 u.toNat, BitVec.ofNat 32 v.toNat] = _
        simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
      rw [back]
      exact ⟨rfl, rfl⟩
  have away : ∀ source ∈ [a, b], ∀ index : Nat, temp ≤ index → index < temp + 4 → source ≠ .vgpr index := by
    rintro _ member index low high rfl
    have := vector index member
    omega
  obtain ⟨r₁, run₁, value₁, keeps₁⟩ := widen_half target element short temp a false r
  obtain ⟨r₂, run₂, value₂, keeps₂⟩ := widen_half target element short (temp + 1) b false r₁
  obtain ⟨r₃, run₃, value₃, keeps₃⟩ := widen_half target element short (temp + 2) a true r₂
  obtain ⟨r₄, run₄, value₄, keeps₄⟩ := widen_half target element short (temp + 3) b true r₃
  have e₁ : r₁.exec = r.exec := keeps₁.sameExec (by simp)
  have e₂ : r₂.exec = r.exec := (keeps₂.sameExec (by simp)).trans e₁
  have e₃ : r₃.exec = r.exec := (keeps₃.sameExec (by simp)).trans e₂
  have e₄ : r₄.exec = r.exec := (keeps₄.sameExec (by simp)).trans e₃
  have k₁ : ∀ source ∈ [a, b], ∀ lane, r₁.vsrc lane source = r.vsrc lane source := fun source member lane =>
    keeps₁.sameSource source (fun index same inside => by
      rw [List.mem_singleton] at inside
      exact away source member index (by omega) (by omega) same) (by simp) lane
  have k₂ : ∀ source ∈ [a, b], ∀ lane, r₂.vsrc lane source = r.vsrc lane source := fun source member lane =>
    (keeps₂.sameSource source (fun index same inside => by
      rw [List.mem_singleton] at inside
      exact away source member index (by omega) (by omega) same) (by simp) lane).trans (k₁ source member lane)
  have k₃ : ∀ source ∈ [a, b], ∀ lane, r₃.vsrc lane source = r.vsrc lane source := fun source member lane =>
    (keeps₃.sameSource source (fun index same inside => by
      rw [List.mem_singleton] at inside
      exact away source member index (by omega) (by omega) same) (by simp) lane).trans (k₂ source member lane)
  have k₄ : ∀ source ∈ [a, b], ∀ lane, r₄.vsrc lane source = r.vsrc lane source := fun source member lane =>
    (keeps₄.sameSource source (fun index same inside => by
      rw [List.mem_singleton] at inside
      exact away source member index (by omega) (by omega) same) (by simp) lane).trans (k₃ source member lane)
  have keepsAll := ((keeps₁.append keeps₂).append keeps₃).append keeps₄
  obtain ⟨-, -, runs⟩ := after
  obtain ⟨r₅, words, bits, run₅, values₅, writes₅, masks₅, keeps₅⟩ := runs (halfPlacement dst masks a b temp p) r₄ fits rfl rfl
    maskCount
  refine ⟨r₅, words, bits, (run₁.append (run₂.append (run₃.append run₄))).append run₅, fun lane on => ?_,
    fun index bound lane => ?_, fun index low member lane => ?_, (keepsAll.append keeps₅).mono ?_ (by simp)⟩
  · have found := values₅ lane _ rfl
    have sources : (values [.w32, .w32, .w32, .w32, .w32, .w32] ((halfPlacement dst masks a b temp p).sources.map (r₄.vsrc lane))).map
        (BitVec.ofNat 32) = [r.vsrc lane a, r.vsrc lane b, (r₄.vgpr temp)[lane], (r₄.vgpr (temp + 1))[lane],
          (r₄.vgpr (temp + 2))[lane], (r₄.vgpr (temp + 3))[lane]] := by
      change [BitVec.ofNat 32 (r₄.vsrc lane a).toNat, BitVec.ofNat 32 (r₄.vsrc lane b).toNat,
        BitVec.ofNat 32 (r₄.vgpr temp)[lane].toNat, BitVec.ofNat 32 (r₄.vgpr (temp + 1))[lane].toNat,
        BitVec.ofNat 32 (r₄.vgpr (temp + 2))[lane].toNat, BitVec.ofNat 32 (r₄.vgpr (temp + 3))[lane].toNat] = _
      simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
      rw [k₄ a (by simp), k₄ b (by simp)]
    rw [sources] at found
    have right := correct (r.vsrc lane a) (r.vsrc lane b) (r₄.vgpr temp)[lane] (r₄.vgpr (temp + 1))[lane]
      (r₄.vgpr (temp + 2))[lane] (r₄.vgpr (temp + 3))[lane]
      (by rw [keeps₄.1 temp (by simp), keeps₃.1 temp (by simp), keeps₂.1 temp (by simp), value₁ lane on])
      (by rw [keeps₄.1 (temp + 1) (by simp), keeps₃.1 (temp + 1) (by simp), value₂ lane (by rw [e₁]; exact on), k₁ b (by simp)])
      (by rw [keeps₄.1 (temp + 2) (by simp), value₃ lane (by rw [e₂]; exact on), k₂ a (by simp)])
      (by rw [value₄ lane (by rw [e₃]; exact on), k₃ b (by simp)])
    exact ⟨found.1.trans right.1, found.2.trans right.2⟩
  · have write := writes₅ index bound lane
    rw [e₄] at write
    refine write.trans ?_
    split_ifs
    · rfl
    · change (r₄.vgpr (dst + index))[lane] = _
      rw [keepsAll.1 (dst + index) (by simp; omega)]
  · have value := masks₅ index low member lane
    rw [e₄] at value
    rw [value, keepsAll.sameMask low (by simp) (by simp)]
  · intro index member
    simp only [List.mem_append, List.mem_singleton, List.mem_map, List.mem_range] at member ⊢
    rcases member with (((h | h) | h) | h) | h
    · exact .inl ⟨0, by omega, h.symm⟩
    · exact .inl ⟨1, by omega, h.symm⟩
    · exact .inl ⟨2, by omega, h.symm⟩
    · exact .inl ⟨3, by omega, h.symm⟩
    · exact .inr h

/-! ### Comparison -/

/-- What the steps of a comparison compute. -/
def compareFlag (compare : FloatCompare) (unordered : Bool) (x y : Word) : Bool :=
  let flag : Nat → Bool
    | 0 => F32.less y x
    | 1 => F32.less x y
    | 2 => F32.equal x y
    | 3 => F32.isNaN x || F32.isNaN y
    | 4 => !F32.isNaN x && !F32.isNaN y
    | _ => F32.less y x && F32.less x y
  (flag compare.masks.1 || flag compare.masks.2) || flag (if unordered then 3 else 5)

theorem compare_flag (compare : FloatCompare) (unordered : Bool) (x y : Word) :
    compareFlag compare unordered x y = compare.result unordered x y := by
  rcases compare_masks x y with ⟨p, q, first, second, greater, less, equal, numberA, numberB⟩ |
    ⟨none_, greater, less, equal, nan⟩
  · have result : compare.result unordered x y = compare.holds p q := by
      simp only [FloatCompare.result, first, second]
    have total := lt_trichotomy p q
    rw [result]
    cases compare <;> cases unordered <;>
      simp only [compareFlag, FloatCompare.masks, greater, less, equal, numberA, numberB, FloatCompare.holds] <;>
      rcases total with below | same | above <;>
      simp_all [ne_of_lt, ne_of_gt, le_of_lt, not_lt_of_gt, not_le_of_gt]
  · have result : compare.result unordered x y = unordered := by
      unfold FloatCompare.result
      rcases none_ with none_ | none_ <;> rw [none_]
      cases order (decode x) <;> rfl
    have some_ : (!F32.isNaN x && !F32.isNaN y) = false := by
      cases a : F32.isNaN x <;> cases b : F32.isNaN y <;> simp_all
    rw [result]
    cases compare <;> cases unordered <;>
      simp only [compareFlag, FloatCompare.masks, greater, less, equal, nan, some_] <;> rfl

theorem flag_half (compare : FloatCompare) (unordered : Bool) (element : Element) (a b x y : Word) (high : Bool)
    (first : decode x = halfValue element a high) (second : decode y = halfValue element b high) :
    compareFlag compare unordered x y = compare.ofHalf unordered element a b high := by
  rw [compare_flag, FloatCompare.result, FloatCompare.ofHalf, first, second]
  cases order (halfValue element a high) <;> cases order (halfValue element b high) <;> rfl

theorem half_predicate_expected : HalfPredicateExpected := by
  intro element compare unordered short
  constructor
  · refine half_implements short (by cases compare <;> cases unordered <;> decide) rfl
      (by cases compare <;> cases unordered <;> decide) fun a b la lb ha hb la' lb' _ _ => ⟨rfl, ?_⟩
    rw [← flag_half compare unordered element a b la lb false la' lb']
    change ((compare.halfCode unordered).eval [a, b, la, lb, ha, hb] []).2 =
      [compareFlag compare unordered la lb, !compareFlag compare unordered la lb]
    cases compare <;> cases unordered <;>
      simp only [FloatCompare.halfCode, FloatCompare.steps, FloatCompare.masks, compareFlag] <;> evaluate <;>
      simp only [VCmp.eval, Bool.or_self] <;> rfl
  · refine half_implements short (by cases compare <;> cases unordered <;> decide) rfl
      (by cases compare <;> cases unordered <;> decide) fun a b la lb ha hb la' lb' ha' hb' => ⟨rfl, ?_⟩
    rw [← flag_half compare unordered element a b la lb false la' lb', ← flag_half compare unordered element a b ha hb true ha' hb']
    change ((compare.packedCode unordered).eval [a, b, la, lb, ha, hb] []).2 =
      [compareFlag compare unordered la lb, compareFlag compare unordered ha hb]
    cases compare <;> cases unordered <;>
      simp only [FloatCompare.packedCode, FloatCompare.steps, FloatCompare.masks, compareFlag] <;> evaluate <;>
      simp only [VCmp.eval] <;> rfl

/-! ### `min` and `max` -/

theorem takes_second (most : Bool) (element : Element) (a b x y : Word) (high : Bool)
    (first : decode x = halfValue element a high) (second : decode y = halfValue element b high) :
    ((if most then F32.less x y else F32.less y x) || (F32.isNaN x || F32.isNaN x)) = takesSecond most element a b high := by
  have nan : F32.isNaN x = decide (order (decode x) = none) := by
    rw [F32.isNaN, decide_eq_decide, F32.order_none]
  rw [takesSecond, ← first, ← second, Bool.or_self, nan]
  rcases compare_masks x y with ⟨p, q, one, two, greater, less, -⟩ | ⟨none_, greater, less, -⟩
  · rw [one, two, greater, less]
    cases most <;> simp
  · rw [greater, less]
    cases found : order (decode x) with
    | none => cases most <;> simp
    | some p =>
      have : order (decode y) = none := none_.resolve_left (by rw [found]; simp)
      rw [this]
      cases most <;> simp

/-- `v_bfi_b32` with the mask of the lower half joins two halves. -/
theorem joined_bits (low high : Word) : VOp3.bfi.eval 0xffff low high = (half high true ++ half low false : Word) := by
  have bits : ∀ i < 32, (0xffff : Word).getLsbD i = decide (i < 16) := by decide
  change ((0xffff : Word) &&& low) ||| (~~~(0xffff : Word) &&& high) = _
  apply BitVec.eq_of_getLsbD_eq
  intro i small
  refine Eq.trans ?_ (BitVec.getLsbD_append (x := half high true) (y := half low false) (i := i)).symm
  rw [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_and, BitVec.getLsbD_not, bits i small, half, half,
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
  by_cases inside : i < 16
  · simp [inside]
  · have : i - 16 < 16 := by omega
    have back : 16 + (i - 16) = i := by omega
    simp [inside, small, this, back]

theorem half_extreme_expected : HalfExtremeExpected := by
  intro element most short
  constructor
  · refine half_implements short (by cases most <;> decide) rfl (by cases most <;> decide)
      fun a b la lb ha hb la' lb' _ _ => ?_
    have evaluated : (halfExtreme most).eval [a, b, la, lb, ha, hb] [] = ([if takesSecond most element a b false then b else a], []) := by
      rw [← takes_second most element a b la lb false la' lb']
      cases most <;> simp only [halfExtreme, extremeSteps] <;> evaluate <;> rfl
    change let found := (halfExtreme most).eval [a, b, la, lb, ha, hb] []; _
    rw [evaluated]
    refine ⟨?_, rfl⟩
    generalize (if takesSecond most element a b false = true then b else a) = word
    change [word.toNat % 2 ^ 16] = [(half word false).toNat]
    rw [half, BitVec.extractLsb'_toNat]
    simp
  · refine half_implements short (by cases most <;> decide) rfl (by cases most <;> decide)
      fun a b la lb ha hb la' lb' ha' hb' => ?_
    have evaluated : (packedExtreme most).eval [a, b, la, lb, ha, hb] [] =
        ([VOp3.bfi.eval 0xffff (if takesSecond most element a b false then b else a)
          (if takesSecond most element a b true then b else a)], []) := by
      rw [← takes_second most element a b la lb false la' lb', ← takes_second most element a b ha hb true ha' hb']
      cases most <;> simp only [packedExtreme, extremeSteps] <;> evaluate <;> rfl
    change let found := (packedExtreme most).eval [a, b, la, lb, ha, hb] []; _
    rw [evaluated]
    refine ⟨?_, rfl⟩
    generalize (if takesSecond most element a b false = true then b else a) = low
    generalize (if takesSecond most element a b true = true then b else a) = high
    change [(VOp3.bfi.eval 0xffff low high).toNat] = [(half high true ++ half low false : Word).toNat]
    congr 2
    exact joined_bits low high

/-! ### Signs -/

/-- The fields of a code of 16 bits after its sign bit is changed or cleared. -/
theorem short_fields (code mask : Half) (start width : Nat) :
    (mask.extractLsb' start width = 0 → (code ^^^ mask).extractLsb' start width = code.extractLsb' start width) ∧
      (mask.extractLsb' start width = BitVec.allOnes width → (code &&& mask).extractLsb' start width = code.extractLsb' start width) := by
  constructor <;> intro same
  · rw [BitVec.extractLsb'_xor, same]
    exact BitVec.xor_zero
  · rw [BitVec.extractLsb'_and, same, BitVec.and_allOnes]

theorem short_sign (code : Half) : (code ^^^ 0x8000).getLsbD 15 = !code.getLsbD 15 ∧ (code &&& 0x7fff).getLsbD 15 = false := by
  constructor
  · rw [BitVec.getLsbD_xor, show (0x8000 : Half).getLsbD 15 = true by decide, Bool.xor_true]
  · rw [BitVec.getLsbD_and, show (0x7fff : Half).getLsbD 15 = false by decide, Bool.and_false]

theorem f16_sign (code : Half) : F16.decode (code ^^^ 0x8000) = F32.opposite (F16.decode code) ∧
    F16.decode (code &&& 0x7fff) = magnitudeValue (F16.decode code) := by
  constructor
  · simp only [F16.decode, (short_sign code).1, (short_fields code 0x8000 10 5).1 (by decide),
      (short_fields code 0x8000 0 10).1 (by decide)]
    split_ifs <;> rfl
  · simp only [F16.decode, (short_sign code).2, (short_fields code 0x7fff 10 5).2 (by decide),
      (short_fields code 0x7fff 0 10).2 (by decide)]
    split_ifs <;> rfl

theorem bf16_sign (code : Half) : F32.decodeBf16 (code ^^^ 0x8000) = F32.opposite (F32.decodeBf16 code) ∧
    F32.decodeBf16 (code &&& 0x7fff) = magnitudeValue (F32.decodeBf16 code) := by
  constructor
  · simp only [F32.decodeBf16, (short_sign code).1, (short_fields code 0x8000 7 8).1 (by decide),
      (short_fields code 0x8000 0 7).1 (by decide)]
    split_ifs <;> rfl
  · simp only [F32.decodeBf16, (short_sign code).2, (short_fields code 0x7fff 7 8).2 (by decide),
      (short_fields code 0x7fff 0 7).2 (by decide)]
    split_ifs <;> rfl

/-- Both halves of a word under a packed constant. -/
theorem short_masked (word : Word) (high : Bool) :
    half (halfWord ((0x80008000 : Word) ^^^ word) high) false = half (halfWord word high) false ^^^ 0x8000 ∧
      half (halfWord ((0x7fff7fff : Word) &&& word) high) false = half (halfWord word high) false &&& 0x7fff := by
  have read : ∀ other : Word, half (halfWord other high) false = other.extractLsb' (if high then 16 else 0) 16 := fun other => by
    cases high with
    | false => rfl
    | true =>
      apply BitVec.eq_of_getLsbD_eq
      intro i small
      simp [half, halfWord]
  rw [read, read, read]
  cases high <;> constructor
  · rw [BitVec.extractLsb'_xor, BitVec.xor_comm]; rfl
  · rw [BitVec.extractLsb'_and, BitVec.and_comm]; rfl
  · rw [BitVec.extractLsb'_xor, BitVec.xor_comm]; rfl
  · rw [BitVec.extractLsb'_and, BitVec.and_comm]; rfl

theorem half_sign_expected : HalfSignExpected := by
  intro element dst a r short
  refine ⟨float_result (fun _ => rfl) fun lane high => ?_, float_result (fun _ => rfl) fun lane high => ?_⟩
  · change halfValue element ((0x80008000 : Word) ^^^ r.vsrc lane a) high = _
    rcases short with rfl | rfl <;> simp only [halfValue, Element.value, (short_masked _ high).1]
    · exact (f16_sign _).1
    · exact (bf16_sign _).1
  · change halfValue element ((0x7fff7fff : Word) &&& r.vsrc lane a) high = _
    rcases short with rfl | rfl <;> simp only [halfValue, Element.value, (short_masked _ high).2]
    · exact (f16_sign _).2
    · exact (bf16_sign _).2

end AMDGPU.Lowering.Rows
