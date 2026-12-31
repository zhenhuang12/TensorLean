import AMDGPU.AITER.BwdPreprocess
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Facts about the arguments alone, for launches of any compiled `_bwd_preprocess`. -/

namespace AMDGPU.AITER.BwdPreprocess.Common

/-- The arguments as the 15 dwords that the kernel loads. -/
def argumentWords (a : Args) : List Word :=
  [a.out.extractLsb' 0 32, a.out.extractLsb' 32 32, a.dOut.extractLsb' 0 32,
    a.dOut.extractLsb' 32 32, a.delta.extractLsb' 0 32, a.delta.extractLsb' 32 32, a.strideOutB,
    a.strideOutH, a.strideOutM, a.strideDOutB, a.strideDOutH, a.strideDOutM, a.strideDeltaB,
    a.strideDeltaH, a.maxSeqlen]

theorem nested_strides_suffice : NestedStridesSuffice := by
  intro a grid queries heads t u ht hu same
  have hq := ht.trans_le queries
  have hq' := hu.trans_le queries
  have nonneg : (0 : Int) ≤ t.query := Int.natCast_nonneg _
  have nonneg' : (0 : Int) ≤ u.query := Int.natCast_nonneg _
  have head : (t.head : Int) + 1 ≤ grid.z := by have := t.head.isLt; omega
  have head' : (u.head : Int) + 1 ≤ grid.z := by have := u.head.isLt; omega
  have headNonneg : (0 : Int) ≤ t.head := Int.natCast_nonneg _
  have headNonneg' : (0 : Int) ≤ u.head := Int.natCast_nonneg _
  simp only [Args.deltaIndex] at same
  generalize a.strideDeltaH.toInt = strideH at *
  generalize a.strideDeltaB.toInt = strideB at *
  have strideH_pos : 0 < strideH := lt_of_le_of_lt nonneg hq
  have inner : t.head * strideH + t.query < strideB := by nlinarith
  have inner' : u.head * strideH + u.query < strideB := by nlinarith
  have innerNonneg : 0 ≤ t.head * strideH + t.query := by positivity
  have innerNonneg' : 0 ≤ u.head * strideH + u.query := by positivity
  have batch : (t.batch : Int) = u.batch := by
    rcases lt_trichotomy (t.batch : Int) u.batch with less | equal | less
    · nlinarith
    · exact equal
    · nlinarith
  rw [batch] at same
  have heads : (t.head : Int) = u.head := by
    rcases lt_trichotomy (t.head : Int) u.head with less | equal | less
    · nlinarith
    · exact equal
    · nlinarith
  rw [heads] at same
  refine Row.ext (Fin.ext (by exact_mod_cast batch)) (Fin.ext (by exact_mod_cast heads))
    (Fin.ext ?_)
  omega

end AMDGPU.AITER.BwdPreprocess.Common
