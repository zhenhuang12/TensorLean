import AMDGPU.Lowering.Instr.GroupProductSpec
import AMDGPU.Lowering.Instr.LaneSteps

/-! The address of an element under a shared memory descriptor, as the code of `wgmma` computes it. -/

namespace AMDGPU.Lowering.Rows

/-- The instructions of `GroupProduct.addressCode` on the words of one lane. -/
def addressWord (kMajor : Bool) (low high line row : Word) : Word :=
  let mode := high >>> 30
  let power := 15 &&& (0x5674 : Word) >>> ((mode <<< 2).toNat % 32)
  let stride := Ops.bfeU32 high 0 14 <<< 4
  let leading := Ops.bfeU32 low 16 14 <<< 4
  let group := if kMajor then stride else if mode = 0 then leading else stride
  let along := if kMajor then (if mode = 0 then leading else (1 : Word) <<< (power.toNat % 32)) else if mode = 0 then stride else leading
  let flat := Ops.bfeU32 low 0 14 <<< 4 + (Ops.bfeU32 row 0 power + (row >>> (power.toNat % 32) * along +
    (line >>> 3 * group + (7 &&& line) <<< (power.toNat % 32))))
  Ops.bfeU32 flat 7 (power - 4) <<< 4 ^^^ flat

theorem ofNat_shift (n k : Nat) (small : n < 2 ^ 32) : (BitVec.ofNat 32 n) >>> k = BitVec.ofNat 32 (n / 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) small)]

theorem ofNat_shl (n k : Nat) : (BitVec.ofNat 32 n) <<< k = BitVec.ofNat 32 (n * 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_mul_mod]

theorem ofNat_low (n k : Nat) (small : k ≤ 32) : BitVec.ofNat 32 n &&& BitVec.ofNat 32 (2 ^ k - 1) = BitVec.ofNat 32 (n % 2 ^ k) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i inside
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow, inside, decide_true,
    Bool.true_and]
  exact Bool.and_comm _ _

theorem ofNat_xor (a b : Nat) : BitVec.ofNat 32 a ^^^ BitVec.ofNat 32 b = BitVec.ofNat 32 (a ^^^ b) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i inside
  simp [BitVec.getLsbD_xor, BitVec.getLsbD_ofNat, Nat.testBit_xor, inside]

/-- A field of a word that may have been reduced. -/
theorem ofNat_field (n from' k : Nat) (small : from' + k ≤ 32) :
    (BitVec.ofNat 32 n >>> from') &&& BitVec.ofNat 32 (2 ^ k - 1) = BitVec.ofNat 32 (n / 2 ^ from' % 2 ^ k) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i inside
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one,
    Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, inside, decide_true, Bool.true_and]
  by_cases short : i < k
  · simp [short, show from' + i < 32 by omega, Nat.add_comm]
  · simp [short]

theorem bfe_field (n from' k : Nat) (small : from' + k ≤ 32) (width : k < 32) (low : from' < 32) :
    Ops.bfeU32 (BitVec.ofNat 32 n) (BitVec.ofNat 32 from') (BitVec.ofNat 32 k) = BitVec.ofNat 32 (n / 2 ^ from' % 2 ^ k) := by
  unfold Ops.bfeU32
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := from') (by omega), Nat.mod_eq_of_lt low,
    Nat.mod_eq_of_lt (a := k) (by omega), Nat.mod_eq_of_lt width, ← ofNat_field n from' k small]
  congr 1
  apply BitVec.eq_of_toNat_eq
  have bound : 2 ^ k < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) width
  have positive := Nat.two_pow_pos k
  rw [BitVec.toNat_sub, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  change (2 ^ 32 - 1 + 1 <<< k % 2 ^ 32) % 2 ^ 32 = _
  rw [Nat.one_shiftLeft]
  omega

/-- The binary logarithm of a line. -/
def linePower : Nat → Nat | 1 => 7 | 2 => 6 | 3 => 5 | _ => 4

theorem address_word (kMajor : Bool) (low high : Word) (size mn k : Nat) (first : mn * size < 2 ^ 32) (second : k * size < 2 ^ 32)
    (positive : 0 < size) :
    addressWord kMajor low high (BitVec.ofNat 32 (if kMajor then mn else k)) (BitVec.ofNat 32 (if kMajor then k * size else mn * size)) =
      BitVec.ofNat 32 (Descriptor.address ⟨low, high⟩ kMajor size mn k) := by
  have row : mn < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ positive) first
  have column : k < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ positive) second
  have lowSelf : low = BitVec.ofNat 32 low.toNat := by simp
  have highSelf : high = BitVec.ofNat 32 high.toNat := by simp
  have highSmall := high.isLt
  have strides : Ops.bfeU32 high 0 14 <<< 4 = BitVec.ofNat 32 (high.toNat % 2 ^ 14 * 16) := by
    conv_lhs => rw [highSelf]
    rw [show (0 : Word) = BitVec.ofNat 32 0 from rfl, show (14 : Word) = BitVec.ofNat 32 14 from rfl,
      bfe_field _ 0 14 (by decide) (by decide) (by decide), ofNat_shl, Nat.pow_zero, Nat.div_one]
    rfl
  have leadings : Ops.bfeU32 low 16 14 <<< 4 = BitVec.ofNat 32 (low.toNat / 2 ^ 16 % 2 ^ 14 * 16) := by
    conv_lhs => rw [lowSelf]
    rw [show (16 : Word) = BitVec.ofNat 32 16 from rfl, show (14 : Word) = BitVec.ofNat 32 14 from rfl,
      bfe_field _ 16 14 (by decide) (by decide) (by decide), ofNat_shl]
    rfl
  have starts : Ops.bfeU32 low 0 14 <<< 4 = BitVec.ofNat 32 (low.toNat % 2 ^ 14 * 16) := by
    conv_lhs => rw [lowSelf]
    rw [show (0 : Word) = BitVec.ofNat 32 0 from rfl, show (14 : Word) = BitVec.ofNat 32 14 from rfl,
      bfe_field _ 0 14 (by decide) (by decide) (by decide), ofNat_shl, Nat.pow_zero, Nat.div_one]
    rfl
  have modes : high >>> 30 = BitVec.ofNat 32 (high.toNat / 2 ^ 30) := by
    conv_lhs => rw [highSelf]
    exact ofNat_shift _ 30 highSmall
  have modeSmall : high.toNat / 2 ^ 30 < 4 := by omega
  unfold addressWord Descriptor.address Descriptor.swizzle Descriptor.offset Descriptor.line Descriptor.start Descriptor.stride
    Descriptor.leading Descriptor.mode
  simp only [strides, leadings, starts, modes]
  generalize high.toNat / 2 ^ 30 = mode at modeSmall ⊢
  generalize high.toNat % 2 ^ 14 * 16 = stride
  generalize low.toNat / 2 ^ 16 % 2 ^ 14 * 16 = leading
  generalize low.toNat % 2 ^ 14 * 16 = start
  have bits (n from' k : Nat) (h : from' + k ≤ 32) : n >>> from' &&& (2 ^ k - 1) = n / 2 ^ from' % 2 ^ k := by
    rw [Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod]
  have final (flat : Nat) (count : Nat) (h : count ≤ 3) :
      Ops.bfeU32 (BitVec.ofNat 32 flat) 7 (BitVec.ofNat 32 count) <<< 4 ^^^ BitVec.ofNat 32 flat =
        BitVec.ofNat 32 (flat ^^^ (flat >>> 7 &&& (2 ^ count - 1)) <<< 4) := by
    rw [show (7 : Word) = BitVec.ofNat 32 7 from rfl, BitVec.xor_comm, bfe_field _ 7 count (by omega) (by omega) (by decide), ofNat_shl, ofNat_xor,
      bits _ _ _ (by omega), Nat.shiftLeft_eq]
  have line (n power : Nat) (h : power < 32) :
      (7 &&& BitVec.ofNat 32 n) <<< power = BitVec.ofNat 32 (n % 8 * 2 ^ power) := by
    rw [BitVec.and_comm, show (7 : Word) = BitVec.ofNat 32 (2 ^ 3 - 1) from rfl, ofNat_low _ 3 (by decide), ofNat_shl]
    rfl
  have tail (n power : Nat) (h : power < 32) :
      Ops.bfeU32 (BitVec.ofNat 32 n) 0 (BitVec.ofNat 32 power) = BitVec.ofNat 32 (n % 2 ^ power) := by
    rw [show (0 : Word) = BitVec.ofNat 32 0 from rfl, bfe_field _ 0 power (by omega) h (by decide), Nat.pow_zero, Nat.div_one]
  have power (n : Nat) (h : n < 4) : 15 &&& (0x5674 : Word) >>> (((BitVec.ofNat 32 n) <<< 2).toNat % 32) =
      BitVec.ofNat 32 (linePower n) := by
    have table : ∀ n : Fin 4, 15 &&& (0x5674 : Word) >>> (((BitVec.ofNat 32 n.val) <<< 2).toNat % 32) =
        BitVec.ofNat 32 (linePower n.val) := by decide
    exact table ⟨n, h⟩
  rw [power mode modeSmall]
  interval_cases mode <;> cases kMajor <;>
    simp only [linePower, Bool.false_eq_true, ite_true, ite_false, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow,
      show (BitVec.ofNat 32 0 = (0 : Word)) = True from eq_true rfl, show (BitVec.ofNat 32 1 = (0 : Word)) = False from eq_false (by decide),
      show (BitVec.ofNat 32 2 = (0 : Word)) = False from eq_false (by decide), show (BitVec.ofNat 32 3 = (0 : Word)) = False from eq_false (by decide),
      decide_true, decide_false, show (1 : Nat) = 0 ↔ False by decide, show (2 : Nat) = 0 ↔ False by decide, show (3 : Nat) = 0 ↔ False by decide] <;>
    rw [line _ _ (by decide), tail _ _ (by decide), ofNat_shift _ 3 (by assumption), ofNat_shift _ _ (by assumption)]
  all_goals
    simp only [show (1 : Word) <<< 7 = BitVec.ofNat 32 128 from rfl, show (1 : Word) <<< 6 = BitVec.ofNat 32 64 from rfl,
      show (1 : Word) <<< 5 = BitVec.ofNat 32 32 from rfl, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
  all_goals first
    | rw [show BitVec.ofNat 32 4 - (4 : Word) = BitVec.ofNat 32 0 from rfl, final _ 0 (by decide)]
    | rw [show BitVec.ofNat 32 5 - (4 : Word) = BitVec.ofNat 32 1 from rfl, final _ 1 (by decide)]
    | rw [show BitVec.ofNat 32 6 - (4 : Word) = BitVec.ofNat 32 2 from rfl, final _ 2 (by decide)]
    | rw [show BitVec.ofNat 32 7 - (4 : Word) = BitVec.ofNat 32 3 from rfl, final _ 3 (by decide)]
  all_goals
    refine congrArg (BitVec.ofNat 32) ?_
    norm_num only
    first
    | refine congrArg (fun flat : Nat => flat ^^^ (flat >>> 7 &&& 0) <<< 4) ?_; omega
    | refine congrArg (fun flat : Nat => flat ^^^ (flat >>> 7 &&& 1) <<< 4) ?_; omega
    | refine congrArg (fun flat : Nat => flat ^^^ (flat >>> 7 &&& 3) <<< 4) ?_; omega
    | refine congrArg (fun flat : Nat => flat ^^^ (flat >>> 7 &&& 7) <<< 4) ?_; omega

end AMDGPU.Lowering.Rows
