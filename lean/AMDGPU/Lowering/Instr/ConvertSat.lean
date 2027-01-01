import AMDGPU.Lowering.Instr.ConvertSatSpec
import AMDGPU.Lowering.Instr.ConvertOnce
import AMDGPU.Lowering.Instr.Divide

/-! Proofs for `cvt.sat` from integers. -/

namespace AMDGPU.Lowering.Rows

theorem sat_positive (signed_ : Bool) (a b c d : Word) : 0 < satWords signed_ a b c d ↔
    (a ||| b ||| c ||| d) ≠ 0 ∧ (signed_ = true → (0 : Word).sle d = true) := by
  have zero : (d ++ c ++ b ++ a : BitVec 128) = 0 ↔ (a ||| b ||| c ||| d) = 0 := by
    have parts : (d ++ c ++ b ++ a : BitVec 128).toNat = ((d.toNat * 2 ^ 32 + c.toNat) * 2 ^ 32 + b.toNat) * 2 ^ 32 + a.toNat := by
      have join {n : Nat} (high : BitVec n) (low : Word) : (high ++ low).toNat = high.toNat * 2 ^ 32 + low.toNat := by
        rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt low.isLt, Nat.shiftLeft_eq]
      rw [join, join, join]
    have ors : (a ||| b ||| c ||| d) = 0 ↔ a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
      constructor
      · intro all
        have each (index : Nat) := congrArg (fun word : Word => word.getLsbD index) all
        refine ⟨?_, ?_, ?_, ?_⟩ <;> refine BitVec.eq_of_getLsbD_eq fun index _ => ?_ <;>
        · have := each index
          simp only [BitVec.getLsbD_or, Bool.or_eq_false_iff, show (0 : Word).getLsbD index = false from BitVec.getLsbD_zero] at this ⊢
          simp [this]
      · rintro ⟨rfl, rfl, rfl, rfl⟩
        rfl
    rw [ors, ← BitVec.toNat_inj, parts, ← BitVec.toNat_inj (x := a), ← BitVec.toNat_inj (x := b), ← BitVec.toNat_inj (x := c),
      ← BitVec.toNat_inj (x := d), show (0 : BitVec 128).toNat = 0 from rfl, show (0 : Word).toNat = 0 from rfl]
    omega
  cases signed_ with
  | false =>
    simp only [satWords, Bool.false_eq_true, ite_false, false_imp_iff, and_true, ne_eq, ← zero, ← BitVec.toNat_inj,
      show (0 : BitVec 128).toNat = 0 from rfl]
    omega
  | true =>
    have sign : (d ++ c ++ b ++ a : BitVec 128).msb = d.msb := by
      rw [BitVec.msb_append, BitVec.msb_append, BitVec.msb_append]
      rfl
    have top : (0 : Word).sle d = !d.msb := by
      rw [BitVec.sle_eq_decide, show (0 : Word).toInt = 0 from rfl, BitVec.toInt_eq_msb_cond]
      have := d.isLt
      cases d.msb <;> simp <;> omega
    simp only [satWords, ite_true, forall_const, ne_eq, ← zero, top, Bool.not_eq_true', ← sign, ← BitVec.toNat_inj,
      show (0 : BitVec 128).toNat = 0 from rfl]
    have small := (d ++ c ++ b ++ a : BitVec 128).isLt
    rw [BitVec.toInt_eq_msb_cond]
    cases (d ++ c ++ b ++ a : BitVec 128).msb <;> simp <;> omega

theorem shift_literal (above : Nat) (small : above < 32) (word : Word) :
    VOp2.lshlrev.eval (BitVec.ofNat 32 above) word = word <<< above := by
  have amount : (BitVec.ofNat 32 above).toNat % 32 = above := by rw [BitVec.toNat_ofNat]; omega
  change word <<< ((BitVec.ofNat 32 above).toNat % 32) = _
  rw [amount]

theorem sat_code : (∀ (result : Element) (signed : Bool) (above : Nat) (dst : Nat) (a b c d : VSrc) (temp p : Nat) (r : Regs), above < 32 →
    p + 4 ≤ execReg → dst ≠ temp → dst ≠ temp + 1 → (∀ source ∈ [a, b, c, d], source ≠ .vgpr temp ∧ source ≠ .vgpr (temp + 1)) →
    TypedResult (positiveCode signed above a b c d temp p ++ [.vcndmask dst (.scalar (.lit 0)) (.scalar (.lit result.oneWord)) p])
      r dst [temp, temp + 1] ((List.range 4).map (p + ·)) fun lane value =>
        value = if 0 < satWords signed (r.vsrc lane a) (r.vsrc lane b) (r.vsrc lane c) (r.vsrc lane d <<< above) then result.oneWord
          else 0) := by
  intro result signed_ above dst a b c d temp p r small free low high away
  have a_ := away a (by simp)
  have b_ := away b (by simp)
  have c_ := away c (by simp)
  have d_ := away d (by simp)
  obtain ⟨r₁, run₁, value₁, keeps₁⟩ := vector_step (r := r)
    (instr := .vop2 .lshlrev (temp + 1) (.scalar (.lit (BitVec.ofNat 32 above))) d)
    (value := fun lane => VOp2.lshlrev.eval (BitVec.ofNat 32 above) (r.vsrc lane d)) fun _ => rfl
  obtain ⟨r₂, run₂, value₂, keeps₂⟩ := vector_step (r := r₁) (instr := .vop3 .or3 temp a b c)
    (value := fun lane => r₁.vsrc lane a ||| r₁.vsrc lane b ||| r₁.vsrc lane c) fun _ => rfl
  obtain ⟨r₃, run₃, value₃, keeps₃⟩ := vector_step (r := r₂) (instr := .vop2 .or temp (.vgpr temp) (.vgpr (temp + 1)))
    (value := fun lane => (r₂.vgpr temp)[lane] ||| (r₂.vgpr (temp + 1))[lane]) fun _ => rfl
  obtain ⟨r₄, run₄, some_, keeps₄⟩ := compare_lanes (.u32 .ne) r₃ p (.scalar (.lit 0)) (.vgpr temp)
  obtain ⟨r₅, run₅, sign, keeps₅⟩ := compare_lanes (if signed_ then .i32 .le else .u32 .le) r₄ (p + 2) (.scalar (.lit 0))
    (.vgpr (temp + 1))
  obtain ⟨r₆, run₆, both, keeps₆⟩ := and_pair r₅ p p (p + 2)
  obtain ⟨r₇, run₇, value₇, keeps₇⟩ := vector_step (r := r₆)
    (instr := .vcndmask dst (.scalar (.lit 0)) (.scalar (.lit result.oneWord)) p)
    (value := fun lane => if r₆.mask p lane then result.oneWord else 0) fun _ => rfl
  have e₁ : r₁.exec = r.exec := keeps₁.sameExec (by simp)
  have e₂ : r₂.exec = r.exec := (keeps₂.sameExec (by simp)).trans e₁
  have e₃ : r₃.exec = r.exec := (keeps₃.sameExec (by simp)).trans e₂
  have e₄ : r₄.exec = r.exec := (keeps₄.sameExec (by simp; omega)).trans e₃
  have e₅ : r₅.exec = r.exec := (keeps₅.sameExec (by simp; omega)).trans e₄
  have e₆ : r₆.exec = r.exec := (keeps₆.sameExec (by simp; omega)).trans e₅
  have source (s : VSrc) (apart : s ≠ .vgpr temp ∧ s ≠ .vgpr (temp + 1)) (lane : Fin 64) : r₁.vsrc lane s = r.vsrc lane s :=
    keeps₁.sameSource s (fun index same member => apart.2 (by rw [same, List.mem_singleton.mp member])) (by simp) lane
  refine ⟨r₇, fun lane => if r₆.mask p lane then result.oneWord else 0,
    (run₁.append (run₂.append (run₃.append (run₄.append (run₅.append run₆))))).append run₇, fun lane => ?_, fun lane on => ?_,
    ((keeps₁.append (keeps₂.append (keeps₃.append (keeps₄.append (keeps₅.append (keeps₆.append keeps₇)))))).mono ?_ ?_)⟩
  · rw [value₇ lane, e₆, keeps₆.1 dst (by simp), keeps₅.1 dst (by simp), keeps₄.1 dst (by simp), keeps₃.1 dst (by simpa using low),
      keeps₂.1 dst (by simpa using low), keeps₁.1 dst (by simpa using high)]
  · have shift : (r₁.vgpr (temp + 1))[lane] = r.vsrc lane d <<< above := by
      rw [value₁.active lane on]
      exact shift_literal above small _
    have ors : (r₃.vgpr temp)[lane] = r.vsrc lane a ||| r.vsrc lane b ||| r.vsrc lane c ||| r.vsrc lane d <<< above := by
      rw [value₃.active lane (by rw [e₂]; exact on), value₂.active lane (by rw [e₁]; exact on), source a a_, source b b_, source c c_,
        keeps₂.1 (temp + 1) (by simp), shift]
    have top : (r₄.vgpr (temp + 1))[lane] = r.vsrc lane d <<< above := by
      rw [keeps₄.1 _ (by simp), keeps₃.1 _ (by simp), keeps₂.1 _ (by simp), shift]
    have mask : r₆.mask p lane = decide (0 < satWords signed_ (r.vsrc lane a) (r.vsrc lane b) (r.vsrc lane c) (r.vsrc lane d <<< above)) := by
      rw [both, sign, keeps₅.sameMask p (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega), some_, e₃, e₄, on, Bool.true_and, Bool.true_and]
      change ((0 : Word) != (r₃.vgpr temp)[lane] &&
        VCmp.eval (if signed_ then .i32 .le else .u32 .le) 0 (r₄.vgpr (temp + 1))[lane]) = _
      rw [ors, top, Bool.eq_iff_iff, Bool.and_eq_true, bne_iff_ne, decide_eq_true_iff, sat_positive, ne_comm]
      refine and_congr_right fun _ => ?_
      cases signed_ with
      | false => exact iff_of_true (by simp [VCmp.eval, Ops.cmpU32, BitVec.ule_eq_decide]) (by simp)
      | true => exact ⟨fun holds _ => holds, fun holds => holds rfl⟩
    simp only [mask, decide_eq_true_eq]
  · intro index member
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or] at member ⊢
    omega
  · intro index member
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or] at member
    rw [mem_block]
    omega

theorem sat_short (width : ShortWidth) (signed_ : Bool) (x : Word) :
    0 < satWords signed_ 0 0 0 (x <<< (32 - width.bits)) ↔ 0 < width.read signed_ x := by
  rw [sat_positive]
  have small := x.isLt
  have shifted : (x <<< (32 - width.bits)).toNat = x.toNat % 2 ^ width.bits * 2 ^ (32 - width.bits) := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    cases width <;> simp only [ShortWidth.bits, Nat.reduceSub, Nat.reducePow, Nat.mul_one] <;> omega
  have none : ((0 : Word) ||| 0 ||| 0 ||| x <<< (32 - width.bits)) = 0 ↔ x.toNat % 2 ^ width.bits = 0 := by
    rw [show ((0 : Word) ||| 0 ||| 0 ||| x <<< (32 - width.bits)) = x <<< (32 - width.bits) by simp, ← BitVec.toNat_inj, shifted,
      show (0 : Word).toNat = 0 from rfl, Nat.mul_eq_zero]
    exact or_iff_left (Nat.two_pow_pos _).ne'
  rw [ne_eq, none, BitVec.sle_eq_decide, show (0 : Word).toInt = 0 from rfl, decide_eq_true_iff, BitVec.toInt_eq_toNat_cond, shifted]
  cases signed_ <;> cases width <;>
    simp only [ShortWidth.read, ShortWidth.bits, Nat.reduceSub, Nat.reducePow, Nat.mul_one, Bool.false_eq_true, false_and, true_and,
      false_imp_iff, and_true, forall_const, ite_false] <;> (try split_ifs) <;> push_cast at * <;> omega

theorem sat_wide (signed_ : Bool) (x : BitVec 64) :
    0 < satWords signed_ 0 0 (x.extractLsb' 0 32) (x.extractLsb' 32 32) ↔ 0 < readWide signed_ x := by
  have join : (x.extractLsb' 32 32 ++ x.extractLsb' 0 32 ++ (0 : Word) ++ (0 : Word) : BitVec 128).toNat = x.toNat * 2 ^ 64 := by
    have append {n : Nat} (high : BitVec n) (low : Word) : (high ++ low).toNat = high.toNat * 2 ^ 32 + low.toNat := by
      rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt low.isLt, Nat.shiftLeft_eq]
    have := x.isLt
    rw [append, append, append, BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.shiftRight_zero,
      show (0 : Word).toNat = 0 from rfl]
    omega
  have := x.isLt
  cases signed_ <;> simp only [satWords, readWide, Bool.false_eq_true, ite_true, ite_false, BitVec.toInt_eq_toNat_cond, join] <;>
    (try split_ifs) <;> omega

theorem sat_values (result : Element) : result.value (if result = .f64 then 0 else result.oneWord) (if result = .f64 then result.oneWord else 0) =
    .finite false 1 ∧ result.value 0 0 = .finite false 0 := by
  cases result <;> decide +kernel

theorem convert_sat_expected : ConvertSatExpected := ⟨sat_code, sat_short, sat_wide, sat_values⟩

end AMDGPU.Lowering.Rows
