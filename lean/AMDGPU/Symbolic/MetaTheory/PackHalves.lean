import AMDGPU.Semantics.Float32NaN
import AMDGPU.Symbolic.Meaning.PackHalves
import Mathlib.Tactic

/-! The integer sequence that packs bf16 halves on gfx942 agrees with `V_CVT_PK_BF16_F32`. -/

namespace AMDGPU.Symbolic

/-- `V_PERM_B32` with this selector joins the lower halves of its operands. -/
theorem perm_low_halves (high low : Word) :
    perm high low 0x05040100 = high.extractLsb' 0 16 ++ low.extractLsb' 0 16 := by
  have byte (index : Nat) (small : index < 8) :
      permByte high low (BitVec.ofNat 8 index) = (high ++ low).extractLsb' (8 * index) 8 := by
    have value : (BitVec.ofNat 8 index).toNat = index := by
      rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by omega)
    simp only [permByte, value]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  change permByte high low (BitVec.ofNat 8 5) ++ permByte high low (BitVec.ofNat 8 4) ++
    permByte high low (BitVec.ofNat 8 1) ++ permByte high low (BitVec.ofNat 8 0) =
      high.extractLsb' 0 16 ++ low.extractLsb' 0 16
  rw [byte 5 (by decide), byte 4 (by decide), byte 1 (by decide), byte 0 (by decide)]
  apply BitVec.eq_of_getLsbD_eq
  intro k small
  interval_cases k <;> simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb'] <;> norm_num

theorem round_half_value (env : Env) (refs : Id → LaneWord) (x : Term) (lane : Fin 64) (target : Target)
    (number : F32.isNaN (x.eval env refs lane) = false) :
    ((roundHalfTerm x).eval env refs lane).extractLsb' 0 16 = F32.toBf16 target (x.eval env refs lane) := by
  have decoded : F32.decode (x.eval env refs lane) ≠ .nan := by simpa [F32.isNaN] using number
  rw [F32.toBf16_number target decoded]
  simp only [roundHalfTerm, Term.eval, Op.eval, List.map_cons, List.map_nil, LaneOp.eval, VCmp.eval, number, BinOp.eval]
  generalize x.eval env refs lane = bits
  change ((bits + (bits >>> 16 &&& 1) + 0x7fff) >>> 16).extractLsb' 0 16 = _
  rw [BitVec.add_assoc, BitVec.add_comm (bits >>> 16 &&& 1), ← BitVec.add_assoc]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.extractLsb'_toNat]

/-- For numbers the sequence gives the bits of the instruction. -/
theorem pack_halves_value (env : Env) (refs : Id → LaneWord) (low high : Term) (lane : Fin 64) (target : Target)
    (lowNumber : F32.isNaN (low.eval env refs lane) = false) (highNumber : F32.isNaN (high.eval env refs lane) = false) :
    (packHalvesTerm low high).eval env refs lane =
      VOp2.eval (.cvtPkBf16 target) (low.eval env refs lane) (high.eval env refs lane) := by
  change perm ((roundHalfTerm high).eval env refs lane) ((roundHalfTerm low).eval env refs lane) 0x05040100 = _
  rw [perm_low_halves, round_half_value env refs high lane target highNumber,
    round_half_value env refs low lane target lowNumber]
  rfl

end AMDGPU.Symbolic
