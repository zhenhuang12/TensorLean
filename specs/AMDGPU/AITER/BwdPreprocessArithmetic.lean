import AMDGPU.AITER.BwdPreprocess
import AMDGPU.Reconstruct.Numerics.Approximate
import AMDGPU.Reconstruct.StraightLineMemory
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Word arithmetic of `_bwd_preprocess`, whichever registers a compiled version uses: indices, BF16
extraction and the reduction across a row.
-/

namespace AMDGPU.AITER.BwdPreprocess.Common

open StraightLine
open Lowering AITER.BwdPreprocess

theorem ofInt_natCast (n : Nat) : BitVec.ofInt 32 (n : Int) = BitVec.ofNat 32 n := by
  simp

theorem shift_one (w : Word) : w <<< 1 = w * BitVec.ofInt 32 2 := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]; rfl

theorem shift_two (w : Word) : w <<< 2 = w * BitVec.ofInt 32 4 := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]; rfl

theorem shift_six (w : Word) : w <<< 6 = w * BitVec.ofInt 32 64 := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]; rfl

/-- The byte offset of an input element, as the kernel computes it. -/
theorem input_offset (strideB strideH strideM : Word) (b h x r c : Nat) :
    (strideH * BitVec.ofNat 32 h + strideB * BitVec.ofNat 32 b +
        strideM * BitVec.ofNat 32 x <<< 6 + BitVec.ofNat 32 c +
        BitVec.ofNat 32 r * strideM) <<< 1 =
      BitVec.ofInt 32 (2 * (b * strideB.toInt + h * strideH.toInt +
        ((64 * x + r : Nat) : Int) * strideM.toInt + c)) := by
  rw [shift_one, shift_six]
  conv_lhs => rw [← BitVec.ofInt_toInt (x := strideB), ← BitVec.ofInt_toInt (x := strideH),
    ← BitVec.ofInt_toInt (x := strideM)]
  simp only [← ofInt_natCast, ← BitVec.ofInt_mul, ← BitVec.ofInt_add]
  congr 1
  push_cast
  ring

/-- The byte offset of a `Delta` entry, as the kernel computes it. -/
theorem delta_offset (strideB strideH : Word) (b h m : Nat) :
    (strideH * BitVec.ofNat 32 h + strideB * BitVec.ofNat 32 b + BitVec.ofNat 32 m) <<< 2 =
      BitVec.ofInt 32 (4 * (b * strideB.toInt + h * strideH.toInt + m)) := by
  rw [shift_two]
  conv_lhs => rw [← BitVec.ofInt_toInt (x := strideB), ← BitVec.ofInt_toInt (x := strideH)]
  simp only [← ofInt_natCast, ← BitVec.ofInt_mul, ← BitVec.ofInt_add]
  congr 1
  ring

theorem toNat_ofInt {z : Int} (low : 0 ≤ z) (high : z < 2 ^ 32) :
    (BitVec.ofInt 32 z).toNat = z.toNat := by
  rw [BitVec.toNat_ofInt, Int.emod_eq_of_lt low (by simpa using high)]

theorem toNat_of_lt {n : Nat} (lt : n < 2 ^ 32) : (BitVec.ofNat 32 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt]

/-- The query index from a workgroup id and an index below 64. -/
theorem query_or (x r : Nat) (lt : r < 64) :
    BitVec.ofNat 32 x <<< 6 ||| BitVec.ofNat 32 r = BitVec.ofNat 32 (64 * x + r) := by
  have small : BitVec.ofNat 32 r = (BitVec.ofNat 6 r).setWidth 32 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth]
    omega
  have disjoint : BitVec.ofNat 32 x <<< 6 &&& BitVec.ofNat 32 r = 0#32 := by
    rw [small]
    ext i hi
    simp only [BitVec.getElem_and, BitVec.getElem_shiftLeft, BitVec.getElem_setWidth,
      BitVec.getElem_zero]
    by_cases low : i < 6
    · simp [low]
    · simp [BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_lt low)]
  rw [← BitVec.add_eq_or_of_and_eq_zero _ _ disjoint]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
  omega

/-- The signed comparison that masks a row. -/
theorem slt_query {m : Nat} (lt : m < 2 ^ 31) (limit : Word) :
    (BitVec.ofNat 32 m).slt limit = decide ((m : Int) < limit.toInt) := by
  have : (BitVec.ofNat 32 m).toInt = m := by
    rw [BitVec.toInt_eq_toNat_of_lt (by simp only [BitVec.toNat_ofNat]; omega)]
    simp only [BitVec.toNat_ofNat]
    omega
  rw [BitVec.slt, this]

theorem toNat_append {n m : Nat} (a : BitVec n) (b : BitVec m) :
    (a ++ b).toNat = a.toNat * 2 ^ m + b.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt b.isLt, Nat.shiftLeft_eq]

theorem toNat_read (memory : Memory) (address : Nat) :
    (memory.read address).toNat = (((memory (address + 3)).toNat * 2 ^ 8 +
      (memory (address + 2)).toNat) * 2 ^ 8 + (memory (address + 1)).toNat) * 2 ^ 8 +
      (memory address).toNat := by
  show BitVec.toNat (w := 8 + 8 + 8 + 8) (memory (address + 3) ++ memory (address + 2) ++
    memory (address + 1) ++ memory address) = _
  rw [toNat_append, toNat_append, toNat_append]

theorem toNat_bf16 (memory : Memory) (address : Nat) :
    (bf16 memory address).toNat =
      ((memory (address + 1)).toNat * 2 ^ 8 + (memory address).toNat) * 2 ^ 16 := by
  show BitVec.toNat (w := 8 + 8 + 16) (memory (address + 1) ++ memory address ++ 0#16) = _
  rw [toNat_append, toNat_append]
  simp

/-- Halves of a dword as BF16 numbers. -/
theorem low_half (memory : Memory) (address : Nat) :
    memory.read address <<< 16 = bf16 memory address := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, toNat_read, toNat_bf16]
  have := (memory address).isLt
  have := (memory (address + 1)).isLt
  omega

theorem mask_high (w : Word) : 0xffff0000#32 &&& w = (w >>> 16) <<< 16 := by
  have mask : ∀ i, (hi : i < 32) → (0xffff0000#32)[i] = decide (16 ≤ i) := by decide
  ext i hi
  simp only [BitVec.getElem_and, mask i hi, BitVec.getElem_shiftLeft]
  by_cases h : i < 16
  · simp [h]
  · simp [h, show 16 ≤ i by omega, show 16 + (i - 16) = i by omega,
      BitVec.getLsbD_eq_getElem hi]

theorem high_half (memory : Memory) (address : Nat) :
    0xffff0000#32 &&& memory.read address = bf16 memory (address + 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [mask_high, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, toNat_read, toNat_bf16]
  have := (memory address).isLt
  have := (memory (address + 1)).isLt
  have := (memory (address + 2)).isLt
  have := (memory (address + 3)).isLt
  rw [show address + 2 + 1 = address + 3 from rfl]
  omega

/-- Two words with one value are the same word, unless the value is a NaN. -/
theorem sameNumber_of_decode {actual computed : Word} (same : F32.decode actual = F32.decode computed) :
    F32.SameNumber actual computed := by
  refine ⟨same, fun number => ?_⟩
  cases value : F32.decode computed with
  | nan => exact absurd value number
  | finite s m => exact Reconstruct.Numerics.code_injective (same.trans value) value
  | inf s =>
    have fields (bits : Word) (h : F32.decode bits = .inf s) :
        bits.toNat = s.toNat * 2 ^ 31 + 0x7f800000 := by
      unfold F32.decode at h
      dsimp only at h
      split at h
      · rename_i exponent
        split at h
        · rename_i mantissa
          cases h
          rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow] at exponent mantissa
          rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
          have := bits.isLt
          by_cases sign : bits.toNat / 2 ^ 31 % 2 = 1 <;> simp only [sign, decide_true, decide_false,
            Bool.toNat_true, Bool.toNat_false] <;> omega
        · cases h
      · split at h <;> cases h
    exact BitVec.eq_of_toNat_eq ((fields _ (same.trans value)).trans (fields _ value).symm)

/-- Partner lanes of the four reduction steps, within a row of 16. -/
def partner8 (c : Nat) : Nat := (c + 8) % 16
def partner4 (c : Nat) : Nat := c / 8 * 8 + (c + 4) % 8
def partner2 (c : Nat) : Nat := c / 4 * 4 + (c + 2) % 4
def partner1 (c : Nat) : Nat := c / 2 * 2 + (c + 1) % 2

theorem ror_source : ∀ l : Fin 64,
    ((Dpp.rowRor 8).source l).val = 16 * (l.val / 16) + partner8 (l.val % 16) := by
  decide +kernel

theorem mirror_source : ∀ l : Fin 64,
    (Dpp.rowHalfMirror.source ((Dpp.quadPerm 3 2 1 0).source l)).val =
      16 * (l.val / 16) + partner4 (l.val % 16) := by
  decide +kernel

theorem swap2_source : ∀ l : Fin 64,
    ((Dpp.quadPerm 2 3 0 1).source l).val = 16 * (l.val / 16) + partner2 (l.val % 16) := by
  decide +kernel

theorem swap1_source : ∀ l : Fin 64,
    ((Dpp.quadPerm 1 0 3 2).source l).val = 16 * (l.val / 16) + partner1 (l.val % 16) := by
  decide +kernel

/-- One reduction step on the lanes of a row. -/
def exchange (target : Target) (partner : Nat → Nat) (f : Nat → Word) (c : Nat) : Word :=
  F32.add target (f c) (f (partner c))

/-- The same step on the values of the lanes. -/
def exchangeValue (partner : Nat → Nat) (f : Nat → Value) (c : Nat) : Value :=
  F32.decode (F32.addValue (f c) (f (partner c)))

theorem decode_exchange (target : Target) (partner : Nat → Nat) (f : Nat → Word) :
    (fun c => F32.decode (exchange target partner f c)) =
      exchangeValue partner fun c => F32.decode (f c) :=
  funext fun _ => F32.decode_add ..

/-- Every lane ends with the same value, because binary32 addition commutes. The bits of a NaN may differ
between lanes, because the target may choose them by the order of the operands. -/
theorem reduce_row (target : Target) (x y : Nat → Word) {c : Nat} (lt : c < 16) :
    F32.decode (exchange target partner1 (exchange target partner2 (exchange target partner4
      (exchange target partner8 fun lane => (laneTree lane).eval target x y))) c) =
      F32.decode (deltaTree.eval target x y) := by
  generalize h : (fun lane => (laneTree lane).eval target x y) = words
  have eval : deltaTree.eval target x y = exchange target partner1 (exchange target partner2
      (exchange target partner4 (exchange target partner8 words))) 0 := by
    subst h; rfl
  have values (c : Nat) : F32.decode (exchange target partner1 (exchange target partner2
      (exchange target partner4 (exchange target partner8 words))) c) =
      exchangeValue partner1 (exchangeValue partner2 (exchangeValue partner4
        (exchangeValue partner8 fun c => F32.decode (words c)))) c := by
    rw [← decode_exchange target, ← decode_exchange target, ← decode_exchange target,
      ← decode_exchange target]
  rw [eval, values, values]
  clear eval h values
  generalize (fun c => F32.decode (words c)) = f
  have comm8 : ∀ c < 16, exchangeValue partner8 f (partner8 c) = exchangeValue partner8 f c := by
    intro c lt
    rw [exchangeValue, exchangeValue, F32.addValue_comm, show partner8 (partner8 c) = c by
      simp only [partner8]; omega]
  generalize exchangeValue partner8 f = f at comm8
  have comm4 : ∀ c < 16, exchangeValue partner4 f (partner4 c) = exchangeValue partner4 f c ∧
      exchangeValue partner4 f (partner8 c) = exchangeValue partner4 f c := by
    intro c lt
    constructor
    · rw [exchangeValue, exchangeValue, F32.addValue_comm, show partner4 (partner4 c) = c by
        simp only [partner4]; omega]
    · rw [exchangeValue, exchangeValue, comm8 c lt, show partner4 (partner8 c) = partner8 (partner4 c) by
        simp only [partner4, partner8]; omega, comm8 _ (by simp only [partner4]; omega)]
  generalize exchangeValue partner4 f = f at comm4
  have comm2 : ∀ c < 16, exchangeValue partner2 f (partner2 c) = exchangeValue partner2 f c ∧
      exchangeValue partner2 f (partner4 c) = exchangeValue partner2 f c ∧
      exchangeValue partner2 f (partner8 c) = exchangeValue partner2 f c := by
    intro c lt
    have bound : partner2 c < 16 := by simp only [partner2]; omega
    refine ⟨?_, ?_, ?_⟩
    · rw [exchangeValue, exchangeValue, F32.addValue_comm, show partner2 (partner2 c) = c by
        simp only [partner2]; omega]
    · rw [exchangeValue, exchangeValue, (comm4 c lt).1, show partner2 (partner4 c) = partner4 (partner2 c) by
        simp only [partner2, partner4]; omega, (comm4 _ bound).1]
    · rw [exchangeValue, exchangeValue, (comm4 c lt).2, show partner2 (partner8 c) = partner8 (partner2 c) by
        simp only [partner2, partner8]; omega, (comm4 _ bound).2]
  generalize exchangeValue partner2 f = f at comm2
  have h1 : f 2 = f 0 ∧ f 4 = f 0 ∧ f 8 = f 0 := ⟨(comm2 0 lt.pos).1, (comm2 0 lt.pos).2.1, (comm2 0 lt.pos).2.2⟩
  have even : ∀ c < 16, c % 2 = 0 → f c = f 0 := by
    intro c lt even
    have a := comm2 2 (by omega)
    have b := comm2 4 (by omega)
    have c4 := comm2 6 (by omega)
    simp only [partner2, partner4, partner8] at a b c4 h1
    norm_num at a b c4 h1
    interval_cases c <;> first | omega | grind
  have odd : ∀ c < 16, c % 2 = 1 → f c = f 1 := by
    intro c lt odd
    have z := comm2 1 (by omega)
    have a := comm2 3 (by omega)
    have b := comm2 5 (by omega)
    have c4 := comm2 7 (by omega)
    simp only [partner2, partner4, partner8] at z a b c4
    norm_num at z a b c4
    interval_cases c <;> first | omega | grind
  rcases Nat.mod_two_eq_zero_or_one c with h | h
  · rw [exchangeValue, exchangeValue, even c lt h, odd (partner1 c) (by simp only [partner1]; omega)
      (by simp only [partner1]; omega)]
    rfl
  · rw [exchangeValue, exchangeValue, odd c lt h, even (partner1 c) (by simp only [partner1]; omega)
      (by simp only [partner1]; omega), F32.addValue_comm]
    rfl

/-! Work-item indices. Lane `l` of wave `i` is work-item `64 * i + l`. -/

theorem workitem_or : ∀ (i : Fin 8) (l : Fin 64),
    BitVec.ofNat 32 (64 * i + (0 : Fin 64)) &&& (448 : Word) |||
      (63 : Word) &&& BitVec.ofNat 32 (64 * i + l) = BitVec.ofNat 32 (64 * i + l) := by decide +kernel

theorem row_shift : ∀ (i : Fin 8) (l : Fin 64),
    BitVec.ofNat 32 (64 * i + l) >>> 4 = BitVec.ofNat 32 (4 * i + l / 16) := by decide +kernel

theorem row_or : ∀ (i : Fin 8) (l : Fin 64),
    (32 : Word) ||| BitVec.ofNat 32 (4 * i + l / 16) = BitVec.ofNat 32 (4 * i + l / 16 + 32) := by
  decide +kernel

theorem element_index : ∀ (i : Fin 8) (l : Fin 64),
    (120 : Word) &&& BitVec.ofNat 32 (64 * i + l) <<< 3 = BitVec.ofNat 32 (8 * (l % 16)) := by
  decide +kernel

theorem lane_and : ∀ (i : Fin 8) (l : Fin 64),
    (63 : Word) &&& BitVec.ofNat 32 (64 * i + l) = BitVec.ofNat 32 l := by decide +kernel

theorem first_wave : ∀ i : Fin 8,
    (BitVec.ofNat 32 (64 * i + (0 : Fin 64)) >>> 6 == (0 : Word)) = decide (i = 0) := by
  decide +kernel

/-! Pointers in register pairs, and words in memory. -/

theorem pair_halves (r : Regs) (low : SReg) {p : BitVec 64} (h : r.pair low = p) :
    r.sgpr low = p.extractLsb' 0 32 ∧ r.sgpr (low + 1) = p.extractLsb' 32 32 := by
  subst h
  unfold Regs.pair
  constructor <;> apply BitVec.eq_of_toNat_eq
  all_goals
    rw [BitVec.extractLsb'_toNat, toNat_append, Nat.shiftRight_eq_div_pow]
    have := (r.sgpr low).isLt
    have := (r.sgpr (low + 1)).isLt
    omega

theorem pair_of_halves {r : Regs} {low : SReg} {p : BitVec 64}
    (h : r.sgpr low = p.extractLsb' 0 32) (h' : r.sgpr (low + 1) = p.extractLsb' 32 32) :
    r.pair low = p := by
  apply BitVec.eq_of_toNat_eq
  rw [Regs.pair, toNat_append, h, h', BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat]
  simp only [Nat.shiftRight_eq_div_pow]
  have := p.isLt
  omega

theorem read_of_bytes {memory : Memory} {address : Nat} {value : Word}
    (bytes : ∀ k < 4, memory (address + k) = wordByte value k) : memory.read address = value := by
  apply BitVec.eq_of_toNat_eq
  have byte (k : Nat) : (wordByte value k).toNat = value.toNat / 2 ^ (8 * k) % 2 ^ 8 := by
    rw [wordByte, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  rw [toNat_read, bytes 3 (by omega), bytes 2 (by omega), bytes 1 (by omega),
    show memory address = _ from bytes 0 (by omega)]
  simp only [byte]
  have := value.isLt
  omega

end AMDGPU.AITER.BwdPreprocess.Common
