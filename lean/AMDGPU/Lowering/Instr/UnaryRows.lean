import AMDGPU.Lowering.Instr.HalfOrder
import AMDGPU.Lowering.Instr.UnaryRowsSpec

/-! Proofs for the rows with one operand on the types of 16 bits. -/

namespace AMDGPU.Lowering.Rows

open F32 (decode)

/-! ### Loading and storing an element -/

theorem load_element (target : Target) (element : Element) (wide : element ≠ .f64) (dst : Nat) (source : VSrc) (high : Bool)
    (single : element = .f32 → high = false) (r : Regs) :
    ∃ r', Run (loadElement target element dst source high) r r' ∧
      (∀ lane : Fin 64, r.exec[lane] = true → decode (r'.vgpr dst)[lane] = halfValue element (r.vsrc lane source) high) ∧
      Keeps r r' [dst] [] := by
  cases element with
  | f64 => exact absurd rfl wide
  | f16 => exact widen_half target .f16 (.inl rfl) dst source high r
  | bf16 => exact widen_half target .bf16 (.inr rfl) dst source high r
  | f32 =>
    obtain ⟨r', run, writes, keeps⟩ := vector_step (r := r) (instr := .vop1 .mov dst source) (value := fun lane => r.vsrc lane source)
      fun _ => rfl
    refine ⟨r', run, fun lane on => ?_, keeps⟩
    rw [writes.active lane on, single rfl]
    rfl

theorem store_element (target : Target) (element : Element) (wide : element ≠ .f64) (dst source temp p : Nat) (r : Regs)
    (free : p + 4 ≤ execReg) (sourceApart : source < temp ∨ temp + 5 ≤ source) (dstApart : dst < temp ∨ temp + 5 ≤ dst) :
    ∃ (r' : Regs) (value : Fin 64 → Word), Run (storeElement target element dst source temp p) r r' ∧ Writes r r' dst value ∧
      (∀ lane, element.Rounds (r.vgpr source)[lane] (value lane)) ∧
      Keeps r r' (dst :: (List.range 5).map (temp + ·)) ((List.range 4).map (p + ·)) := by
  cases element with
  | f64 => exact absurd rfl wide
  | bf16 => exact round_step dst source temp p r free sourceApart dstApart
  | f32 =>
    obtain ⟨r', run, writes, keeps⟩ := vector_step (r := r) (instr := .vop1 .mov dst (.vgpr source))
      (value := fun lane => (r.vgpr source)[lane]) fun _ => rfl
    exact ⟨r', _, run, writes, fun _ => rfl, keeps.mono (by simp) (by simp)⟩
  | f16 =>
    obtain ⟨r', run, writes, keeps⟩ := vector_step (r := r) (instr := .fop1 target .cvtF16F32 dst ⟨.vgpr source, false⟩)
      (value := fun lane => (0 : Half) ++ F16.ofF32 target (r.vgpr source)[lane]) fun _ => rfl
    refine ⟨r', _, run, writes, fun lane => ?_, keeps.mono (by simp) (by simp)⟩
    change F16.decode (half _ false) = _
    rw [half_low, decode_narrow]

/-! ### One element -/

theorem word_op_step (op : WordOp) (target : Target) (register : Nat) (r : Regs) :
    ∃ r', Run (op.code target register) r r' ∧
      (∀ lane : Fin 64, r.exec[lane] = true → op.Takes target (r.vgpr register)[lane] (r'.vgpr register)[lane]) ∧
      Keeps r r' [register] [] := by
  cases op with
  | copy => exact ⟨r, .nil r, fun _ _ => rfl, (Keeps.refl r).mono (by simp) (by simp)⟩
  | integral mode =>
    obtain ⟨r', value, run, writes, result, keeps⟩ := float_integral_expected target mode register (.vgpr register) r
    exact ⟨r', run, fun lane on => by rw [writes.active lane on]; exact result lane, keeps⟩
  | approx op =>
    obtain ⟨r', run, writes, keeps⟩ := vector_step (r := r) (instr := .approx target op register (.vgpr register))
      (value := fun lane => op.eval target (r.vgpr register)[lane]) fun _ => rfl
    refine ⟨r', run, fun lane on accurate x normal => ?_, keeps⟩
    rw [writes.active lane on]
    cases op with
    | exp => exact accurate.exp _ x normal
    | log => exact accurate.log _ x normal
    | rcp => exact accurate.rcp _ x normal
    | sqrt => exact fun roots => roots.sqrt_normal _ x normal
    | rsq => exact fun roots => roots.rsq_normal _ x normal
    | rcpIflag => exact fun integer => integer.normal _ x normal

theorem away_exec {p : Nat} (free : p + 4 ≤ execReg) : ∀ index ∈ (List.range 4).map (p + ·), index < execReg := fun index member => by
  simp only [List.mem_map, List.mem_range] at member
  omega

theorem unary_element_expected : UnaryElementExpected := by
  intro target op source result high dst a temp p r sourceWide resultWide single free apart
  obtain ⟨r₁, run₁, value₁, keeps₁⟩ := load_element target source sourceWide temp a high single r
  obtain ⟨r₂, run₂, value₂, keeps₂⟩ := word_op_step op target temp r₁
  obtain ⟨r₃, value, run₃, writes₃, value₃, keeps₃⟩ := store_element target result resultWide dst temp (temp + 1) p r₂ free
    (by omega) (by omega)
  have e₁ : r₁.exec = r.exec := keeps₁.sameExec (by simp)
  have e₂ : r₂.exec = r.exec := (keeps₂.sameExec (by simp)).trans e₁
  refine ⟨r₃, value, run₁.append (run₂.append run₃), fun lane => ?_, fun lane on => ?_, ((keeps₁.append keeps₂).append keeps₃).mono ?_ (by simp)⟩
  · rw [writes₃ lane, e₂, (keeps₁.append keeps₂).1 dst (by simp; omega)]
  · exact ⟨_, _, value₁ lane on, value₂ lane (by rw [e₁]; exact on), value₃ lane⟩
  · intro index member
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map, List.mem_range] at member ⊢
    rcases member with (h | h) | h | ⟨k, small, h⟩
    · exact .inr ⟨0, by omega, h.symm⟩
    · exact .inr ⟨0, by omega, h.symm⟩
    · exact .inl h
    · exact .inr ⟨k + 1, by omega, by omega⟩

/-! ### Both halves -/

theorem rounds_half {element : Element} (short : element = .f16 ∨ element = .bf16) {word a b : Word}
    (same : half a false = half b false) (rounds : element.Rounds word b) : element.Rounds word a := by
  rcases short with rfl | rfl <;> simpa only [Element.Rounds, same] using rounds

theorem packed_unary_expected : PackedUnaryExpected := by
  intro target op source result dst a temp p r sourceShort resultShort free apart vector scalar
  have sourceWide : source ≠ .f64 := by rcases sourceShort with rfl | rfl <;> nofun
  have resultWide : result ≠ .f64 := by rcases resultShort with rfl | rfl <;> nofun
  have single : source ≠ .f32 := by rcases sourceShort with rfl | rfl <;> nofun
  obtain ⟨r₁, low, run₁, writes₁, value₁, keeps₁⟩ := unary_element_expected target op source result false (temp + 6) a temp p r
    sourceWide resultWide (fun _ => rfl) free (by omega)
  obtain ⟨r₂, high, run₂, writes₂, value₂, keeps₂⟩ := unary_element_expected target op source result true (temp + 7) a temp p r₁
    sourceWide resultWide (fun h => absurd h single) free (by omega)
  obtain ⟨r₃, run₃, writes₃, keeps₃⟩ := vector_step (r := r₂)
    (instr := .vop2 .and (temp + 6) (.scalar (.lit 0xffff)) (.vgpr (temp + 6)))
    (value := fun lane => VOp2.and.eval 0xffff (r₂.vgpr (temp + 6))[lane]) fun _ => rfl
  obtain ⟨r₄, run₄, writes₄, keeps₄⟩ := vector_step (r := r₃)
    (instr := .vop3 .lshlOr dst (.vgpr (temp + 7)) (.scalar (.lit 16)) (.vgpr (temp + 6)))
    (value := fun lane => VOp3.lshlOr.eval (r₃.vgpr (temp + 7))[lane] 16 (r₃.vgpr (temp + 6))[lane]) fun _ => rfl
  have e₁ : r₁.exec = r.exec := keeps₁.sameExec (away_exec free)
  have e₂ : r₂.exec = r.exec := (keeps₂.sameExec (away_exec free)).trans e₁
  have e₃ : r₃.exec = r.exec := (keeps₃.sameExec (by simp)).trans e₂
  have operand : ∀ lane, r₁.vsrc lane a = r.vsrc lane a := fun lane => keeps₁.sameSource a
    (fun index same member => by
      have := vector index same
      simp only [List.mem_cons, List.mem_map, List.mem_range] at member
      rcases member with h | ⟨k, small, h⟩ <;> omega)
    (fun index same member => by
      have := scalar index same
      simp only [List.mem_map, List.mem_range] at member
      omega) lane
  have before := (keeps₁.append keeps₂).append keeps₃
  have joined : ∀ lane : Fin 64, r.exec[lane] = true →
      (r₄.vgpr dst)[lane] = VOp3.lshlOr.eval (high lane) 16 (VOp2.and.eval 0xffff (low lane)) := fun lane on => by
    rw [writes₄.active lane (by rw [e₃]; exact on), keeps₃.1 (temp + 7) (by simp), writes₂.active lane (by rw [e₁]; exact on),
      writes₃.active lane (by rw [e₂]; exact on), keeps₂.1 (temp + 6) (by simp), writes₁.active lane on]
  refine ⟨r₄, fun lane => (r₄.vgpr dst)[lane], run₁.append (run₂.append (run₃.append run₄)), fun lane => ?_, fun lane on upper => ?_,
    (before.append keeps₄).mono ?_ ?_⟩
  · cases on : r.exec[lane] with
    | true => rfl
    | false =>
      have := writes₄ lane
      rw [e₃, on, before.1 dst fun member => by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map, List.mem_range] at member
        rcases member with ((h | ⟨k, small, h⟩) | h | ⟨k, small, h⟩) | h <;> omega] at this
      exact this
  · obtain ⟨joinedLow, joinedHigh⟩ := joined_halves (low lane) (high lane)
    simp only [joined lane on]
    cases upper with
    | false =>
      obtain ⟨x, y, first, second, third⟩ := value₁ lane on
      exact ⟨x, y, first, second, rounds_half resultShort joinedLow third⟩
    | true =>
      obtain ⟨x, y, first, second, third⟩ := value₂ lane (by rw [e₁]; exact on)
      rw [operand] at first
      exact ⟨x, y, first, second, rounds_half resultShort joinedHigh third⟩
  · intro index member
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map, List.mem_range] at member ⊢
    rcases member with (((h | ⟨k, small, h⟩) | h | ⟨k, small, h⟩) | h) | h
    · exact .inr ⟨6, by omega, h.symm⟩
    · exact .inr ⟨k, by omega, h⟩
    · exact .inr ⟨7, by omega, h.symm⟩
    · exact .inr ⟨k, by omega, h⟩
    · exact .inr ⟨6, by omega, h.symm⟩
    · exact .inl h
  · intro index member
    simpa using member

/-! ### Integers -/

theorem clamp_word (width : ShortWidth) (signed : Bool) (z : ℤ) :
    let outer (z : ℤ) : ℤ := max (if signed then -2 ^ 31 else 0) (min (if signed then 2 ^ 31 - 1 else 2 ^ 32 - 1) z)
    (if signed then VOp2.maxI32 else VOp2.maxU32).eval (BitVec.ofInt 32 (width.low signed))
      ((if signed then VOp2.minI32 else VOp2.minU32).eval (BitVec.ofInt 32 (width.high signed)) (BitVec.ofInt 32 (outer z))) =
        BitVec.ofInt 32 (max (width.low signed) (min (width.high signed) z)) := by
  intro outer
  cases signed with
  | true =>
    have toInt : ∀ t : ℤ, -2 ^ 31 ≤ t → t < 2 ^ 31 → (BitVec.ofInt 32 t).toInt = t := fun t low high => by
      rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]
    have small : ∀ a b : ℤ, -2 ^ 31 ≤ a → a < 2 ^ 31 → -2 ^ 31 ≤ b → b < 2 ^ 31 →
        VOp2.minI32.eval (BitVec.ofInt 32 a) (BitVec.ofInt 32 b) = BitVec.ofInt 32 (min a b) ∧
          VOp2.maxI32.eval (BitVec.ofInt 32 a) (BitVec.ofInt 32 b) = BitVec.ofInt 32 (max a b) := fun a b al ah bl bh => by
      change (if _ then _ else _) = _ ∧ (if _ then _ else _) = _
      simp only [BitVec.slt, BitVec.sle, toInt a al ah, toInt b bl bh, decide_eq_true_eq]
      constructor <;> split_ifs <;> congr 1 <;> omega
    have bounds : -2 ^ 31 ≤ width.low true ∧ width.low true ≤ 0 ∧ 0 ≤ width.high true ∧ width.high true < 2 ^ 31 := by
      cases width <;> decide
    have outside : outer z = max (-2 ^ 31) (min (2 ^ 31 - 1) z) := rfl
    simp only [ite_true]
    rw [(small _ _ (by omega) (by omega) (by omega) (by omega)).1, (small _ _ (by omega) (by omega) (by omega) (by omega)).2]
    congr 1
    omega
  | false =>
    have toNat : ∀ t : ℤ, 0 ≤ t → t < 2 ^ 32 → ((BitVec.ofInt 32 t).toNat : ℤ) = t := fun t low high => by
      rw [BitVec.toNat_ofInt]
      omega
    have small : ∀ a b : ℤ, 0 ≤ a → a < 2 ^ 32 → 0 ≤ b → b < 2 ^ 32 →
        VOp2.minU32.eval (BitVec.ofInt 32 a) (BitVec.ofInt 32 b) = BitVec.ofInt 32 (min a b) ∧
          VOp2.maxU32.eval (BitVec.ofInt 32 a) (BitVec.ofInt 32 b) = BitVec.ofInt 32 (max a b) := fun a b al ah bl bh => by
      have first := toNat a al ah
      have second := toNat b bl bh
      change (if _ then _ else _) = _ ∧ (if _ then _ else _) = _
      simp only [BitVec.ult, BitVec.ule, decide_eq_true_eq]
      constructor <;> split_ifs <;> congr 1 <;> omega
    have bounds : width.low false = 0 ∧ 0 ≤ width.high false ∧ width.high false < 2 ^ 32 := by
      cases width <;> decide
    have outside : outer z = max 0 (min (2 ^ 32 - 1) z) := rfl
    simp only [Bool.false_eq_true, ite_false]
    rw [(small _ _ (by omega) (by omega) (by omega) (by omega)).1, (small _ _ (by omega) (by omega) (by omega) (by omega)).2]
    congr 1
    omega

theorem to_integer_expected : ToIntegerExpected := by
  intro target source mode width signed dst a temp r wide apart
  obtain ⟨r₁, run₁, value₁, keeps₁⟩ := load_element target source wide temp a false (fun _ => rfl) r
  obtain ⟨r₂, word, run₂, writes₂, value₂, keeps₂⟩ := float_to_integer_expected target mode signed temp (.vgpr temp) r₁
  obtain ⟨r₃, run₃, writes₃, keeps₃⟩ := vector_step (r := r₂)
    (instr := .vop2 (if signed then .minI32 else .minU32) temp (.scalar (.lit (BitVec.ofInt 32 (width.high signed)))) (.vgpr temp))
    (value := fun lane => (if signed then VOp2.minI32 else VOp2.minU32).eval (BitVec.ofInt 32 (width.high signed)) (r₂.vgpr temp)[lane])
    fun _ => rfl
  obtain ⟨r₄, run₄, writes₄, keeps₄⟩ := vector_step (r := r₃)
    (instr := .vop2 (if signed then .maxI32 else .maxU32) dst (.scalar (.lit (BitVec.ofInt 32 (width.low signed)))) (.vgpr temp))
    (value := fun lane => (if signed then VOp2.maxI32 else VOp2.maxU32).eval (BitVec.ofInt 32 (width.low signed)) (r₃.vgpr temp)[lane])
    fun _ => rfl
  have e₁ : r₁.exec = r.exec := keeps₁.sameExec (by simp)
  have e₂ : r₂.exec = r.exec := (keeps₂.sameExec (by simp)).trans e₁
  have e₃ : r₃.exec = r.exec := (keeps₃.sameExec (by simp)).trans e₂
  have before := (keeps₁.append keeps₂).append keeps₃
  have result : ∀ lane : Fin 64, r.exec[lane] = true → (r₄.vgpr dst)[lane] =
      (if signed then VOp2.maxI32 else VOp2.maxU32).eval (BitVec.ofInt 32 (width.low signed))
        ((if signed then VOp2.minI32 else VOp2.minU32).eval (BitVec.ofInt 32 (width.high signed)) (word lane)) := fun lane on => by
    rw [writes₄.active lane (by rw [e₃]; exact on), writes₃.active lane (by rw [e₂]; exact on),
      writes₂.active lane (by rw [e₁]; exact on)]
  refine ⟨r₄, fun lane => (r₄.vgpr dst)[lane], run₁.append (run₂.append (run₃.append run₄)), fun lane => ?_, fun lane on => ?_,
    (before.append keeps₄).mono (by simp) (by simp)⟩
  · cases on : r.exec[lane] with
    | true => rfl
    | false =>
      have := writes₄ lane
      rw [e₃, on, before.1 dst (by simpa using apart)] at this
      exact this
  · have loaded := value₁ lane on
    obtain ⟨finite, infinite, nan⟩ := value₂ lane
    simp only [result lane on]
    change decode (r₁.vsrc lane (.vgpr temp)) = _ at loaded
    refine ⟨fun negative magnitude value => ?_, fun negative value => ?_, fun value => ?_⟩
    · obtain ⟨z, takes, same⟩ := finite _ (by rw [F32.number?, loaded, value])
      exact ⟨z, takes, by rw [same]; exact clamp_word width signed z⟩
    · rw [infinite negative (loaded.trans value)]
      cases width <;> cases signed <;> cases negative <;> decide
    · rw [nan (loaded.trans value)]
      cases width <;> cases signed <;> decide

theorem from_integer_expected : FromIntegerExpected := by
  intro target signed result dst a temp p r wide _ free apart
  obtain ⟨r₁, word, run₁, writes₁, value₁, keeps₁⟩ := integer_to_float_expected target signed temp a r
  obtain ⟨r₂, value, run₂, writes₂, value₂, keeps₂⟩ := store_element target result wide dst temp (temp + 1) p r₁ free
    (by omega) (by omega)
  have e₁ : r₁.exec = r.exec := keeps₁.sameExec (by simp)
  refine ⟨r₂, value, run₁.append run₂, fun lane => ?_, fun lane on => ⟨word lane, value₁ lane, ?_⟩, (keeps₁.append keeps₂).mono ?_ (by simp)⟩
  · rw [writes₂ lane, e₁, keeps₁.1 dst (by simp; omega)]
  · rw [← writes₁.active lane on]
    exact value₂ lane
  · intro index member
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map, List.mem_range] at member ⊢
    rcases member with h | h | ⟨k, small, h⟩
    · exact .inr ⟨0, by omega, h.symm⟩
    · exact .inl h
    · exact .inr ⟨k + 1, by omega, by omega⟩

/-! ### Bytes -/

/-- The low byte of a word, extended to 32 bits. -/
def extendedByte (signed : Bool) (a : Word) : Word := if signed then bfeI32 a 0 8 else 0xff &&& a

theorem extended_byte (signed : Bool) (a : Word) :
    reading signed (extendedByte signed a) = byteValue signed a.toNat := by
  cases signed
  · have : ((0xff : Word) &&& a).toNat = a.toNat % 2 ^ 8 := by
      rw [BitVec.toNat_and, Nat.and_comm]
      exact Nat.and_two_pow_sub_one_eq_mod a.toNat 8
    simp only [reading, extendedByte, byteValue, Bool.false_eq_true, ite_false, this]
  · have shifted : (a <<< 24).toNat = a.toNat % 2 ^ 8 * 2 ^ 24 := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      omega
    have value : extendedByte true a = (a <<< 24).sshiftRight 24 := by
      change ((a.sshiftRight 0) <<< 24).sshiftRight 24 = _
      rw [BitVec.sshiftRight_zero]
    simp only [reading, byteValue, ite_true, value]
    rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow, toInt_cases, shifted]
    split_ifs <;> omega

theorem convert_byte_expected : ConvertByteExpected := by
  intro signed result
  refine implements_word (result := fun operands => match operands with
    | [a] => some ([result.wrap (byteValue signed a)], [])
    | _ => none) (by cases signed <;> cases result <;> decide) (by cases result <;> rfl)
    (by cases signed <;> cases result <;> decide) (by cases result <;> rfl) ?_
  intro sources count
  match sources, count with
  | [a], _ =>
    change some ([result.wrap (byteValue signed a.toNat)], []) = _
    rw [← extended_byte]
    cases result with
    | w16 =>
      rw [wrap_reading_half]
      cases signed <;> rfl
    | w32 =>
      rw [wrap_reading]
      cases signed <;> rfl
    | w64 =>
      rw [← sign_word, wrap_readingWide]
      cases signed <;> rfl

end AMDGPU.Lowering.Rows
