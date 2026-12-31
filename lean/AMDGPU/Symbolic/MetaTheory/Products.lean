import AMDGPU.Symbolic.Meaning.Products
import AMDGPU.Symbolic.MetaTheory.CodeNumbers
import AMDGPU.Symbolic.MetaTheory.TermEval
import AMDGPU.Reconstruct.Numerics.Division

/-! What patterns and chains compute, and how far a chain is from the exact sum of products. -/

namespace AMDGPU.Symbolic

open Reconstruct.Numerics

variable {G : Graph}

theorem Graph.matches_sound (wf : G.Wf) (env : Env) : ∀ (term : Term) (id : Id), G.matches term id = true →
    G.value env id = term.eval env (G.value env)
  | .ref node, id, h => by
    cases Nat.eq_of_beq_eq_true h
    rfl
  | .app0 op, id, h => by
    unfold Graph.matches at h
    split at h
    · rename_i found
      cases of_decide_eq_true h
      rw [value_of_get env wf found]
      rfl
    · cases h
  | .app1 op a, id, h => by
    unfold Graph.matches at h
    split at h
    · rename_i found
      rw [Bool.and_eq_true] at h
      cases of_decide_eq_true h.1
      rw [value_of_get env wf found]
      simp only [Term.eval, ← matches_sound wf env a _ h.2, List.map_cons, List.map_nil]
    · cases h
  | .app2 op a b, id, h => by
    unfold Graph.matches at h
    split at h
    · rename_i found
      simp only [Bool.and_eq_true] at h
      cases of_decide_eq_true h.1
      rw [value_of_get env wf found]
      simp only [Term.eval, ← matches_sound wf env a _ h.2.1, ← matches_sound wf env b _ h.2.2, List.map_cons,
        List.map_nil]
    · cases h
  | .app3 op a b c, id, h => by
    unfold Graph.matches at h
    split at h
    · rename_i found
      simp only [Bool.and_eq_true] at h
      cases of_decide_eq_true h.1
      rw [value_of_get env wf found]
      simp only [Term.eval, ← matches_sound wf env a _ h.2.1, ← matches_sound wf env b _ h.2.2.1,
        ← matches_sound wf env c _ h.2.2.2, List.map_cons, List.map_nil]
    · cases h
  | .app4 op a b c d, id, h => by
    unfold Graph.matches at h
    split at h
    · rename_i found
      simp only [Bool.and_eq_true] at h
      cases of_decide_eq_true h.1
      rw [value_of_get env wf found]
      simp only [Term.eval, ← matches_sound wf env a _ h.2.1, ← matches_sound wf env b _ h.2.2.1,
        ← matches_sound wf env c _ h.2.2.2.1, ← matches_sound wf env d _ h.2.2.2.2, List.map_cons, List.map_nil]
    · cases h

theorem Graph.chain_sound (wf : G.Wf) (env : Env) {target : AMDGPU.Target} {reg : Nat} {steps : Nat → FactorIds}
    {base : Id} (lane : Fin 64) : ∀ (count : Nat) (id : Id), G.chainOk target reg steps base count id = true →
    G.value env id lane = chain (fun s => (device target).dot
      (G.pairs env (steps s) (MfmaShape.m32x32x16.row reg lane) (lane % 32))) (G.value env base lane) count
  | 0, id, h => by
    cases Nat.eq_of_beq_eq_true h
    rfl
  | count + 1, id, h => by
    unfold Graph.chainOk at h
    split at h
    · rename_i a0 a1 a2 a3 b0 b1 b2 b3 prev found
      simp only [Bool.and_eq_true] at h
      obtain ⟨sameTarget, sameReg, factors, rest⟩ := h
      cases of_decide_eq_true sameTarget
      cases Nat.eq_of_beq_eq_true sameReg
      have factors := of_decide_eq_true factors
      rw [value_of_get env wf found, chain, ← chain_sound wf env lane count prev rest]
      simp only [Op.eval, mfmaValue, MfmaShape.result, Fin.getElem_fin, Vector.getElem_ofFn]
      have last : (operand ([a0, a1, a2, a3, b0, b1, b2, b3, prev].map (G.value env))
          (2 * MfmaShape.m32x32x16.inputRegs))[lane.val] = G.value env prev lane := by
        simp [operand, MfmaShape.inputRegs, MfmaShape.perLane, MfmaShape.depth, MfmaShape.side]
      rw [last]
      refine congrArg (fun pairs => (device target).dot pairs (G.value env prev lane)) ?_
      unfold Graph.pairs
      refine List.map_congr_left fun k small => ?_
      have small : k < 16 := List.mem_range.mp small
      have cases4 : k % 8 / 2 = 0 ∨ k % 8 / 2 = 1 ∨ k % 8 / 2 = 2 ∨ k % 8 / 2 = 3 := by omega
      rw [factors]
      simp only [MfmaShape.factor, factorRegs, MfmaShape.inputRegs, MfmaShape.perLane, MfmaShape.depth, MfmaShape.side,
        Nat.reduceMul, Nat.reduceDiv, Graph.half]
      rcases cases4 with same | same | same | same <;> simp [same, operand] <;> exact ⟨rfl, rfl⟩
    · cases h

theorem Graph.shortChain_sound (wf : G.Wf) (env : Env) {target : AMDGPU.Target} {reg : Nat} {steps : Nat → FactorIds}
    {base : Id} (lane : Fin 64) : ∀ (count : Nat) (id : Id), G.shortChainOk target reg steps base count id = true →
    G.value env id lane = chain (fun s => (device target).dot
      (G.shortPairs env (steps s) (MfmaShape.m32x32x8.row reg lane) (lane % 32))) (G.value env base lane) count
  | 0, id, h => by
    cases Nat.eq_of_beq_eq_true h
    rfl
  | count + 1, id, h => by
    unfold Graph.shortChainOk at h
    split at h
    · rename_i a0 a1 b0 b1 prev found
      simp only [Bool.and_eq_true] at h
      obtain ⟨sameTarget, sameReg, factors, rest⟩ := h
      cases of_decide_eq_true sameTarget
      cases Nat.eq_of_beq_eq_true sameReg
      have factors := of_decide_eq_true factors
      rw [value_of_get env wf found, chain, ← shortChain_sound wf env lane count prev rest]
      simp only [Op.eval, mfmaValue, MfmaShape.result, Fin.getElem_fin, Vector.getElem_ofFn]
      have last : (operand ([a0, a1, b0, b1, prev].map (G.value env))
          (2 * MfmaShape.m32x32x8.inputRegs))[lane.val] = G.value env prev lane := by
        simp [operand, MfmaShape.inputRegs, MfmaShape.perLane, MfmaShape.depth, MfmaShape.side]
      rw [last]
      refine congrArg (fun pairs => (device target).dot pairs (G.value env prev lane)) ?_
      unfold Graph.shortPairs
      refine List.map_congr_left fun k small => ?_
      have small : k < 8 := List.mem_range.mp small
      have cases2 : k % 4 / 2 = 0 ∨ k % 4 / 2 = 1 := by omega
      rw [factors]
      simp only [MfmaShape.factor, factorRegs, MfmaShape.inputRegs, MfmaShape.perLane, MfmaShape.depth, MfmaShape.side,
        Nat.reduceMul, Nat.reduceDiv, Graph.shortHalf]
      rcases cases2 with same | same <;> simp [same, operand] <;> exact ⟨rfl, rfl⟩
    · cases h

/-! ### The error of a chain -/

theorem productSize_le {a b : Half} {x y : ℝ} (ha : IsCode a x) (hb : IsCode b y) :
    ((productSize .bf16 .bf16 a.toNat b.toNat : ℚ) : ℝ) ≤ (|x| + 2 ^ (-126 : ℤ)) * (|y| + 2 ^ (-126 : ℤ)) := by
  obtain ⟨p, hp, rfl⟩ := ha
  obtain ⟨q, hq, rfl⟩ := hb
  rw [← codeNumber?_half] at hp hq
  have h := (product_size_expected .bf16 .bf16 a.toNat b.toNat (by rw [hp]; rfl) (by rw [hq]; rfl)).2.2
  simp only [codeNumber, hp, hq, Option.getD_some] at h
  rw [show Spec.Numerics.FloatFormat.bf16.emin = -126 from rfl] at h
  refine ((Rat.cast_le (K := ℝ)).mpr h).trans (le_of_eq ?_)
  push_cast
  rfl

theorem halfProduct_of {a b : Half} {x y : ℝ} (ha : IsCode a x) (hb : IsCode b y) :
    ((halfProduct (a, b) : ℚ) : ℝ) = x * y := by
  obtain ⟨p, hp, rfl⟩ := ha
  obtain ⟨q, hq, rfl⟩ := hb
  simp [halfProduct, numberOf, hp, hq]

/-- The sum over the pairs of all steps. -/
theorem chain_sum (f : Half × Half → ℚ) (pairs : ℕ → ℕ → Half × Half) (depth count : ℕ) :
    ((chainPairs (fun s => (List.range depth).map (pairs s)) count).map f).sum =
      ∑ s ∈ Finset.range count, ∑ k ∈ Finset.range depth, f (pairs s k) := by
  induction count with
  | zero => rfl
  | succ n ih =>
    rw [chainPairs_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ, List.map_map]
    rfl

/-- 128 products of bf16 numbers, added from zero in 8 steps, are within 2 parts in a million of their
magnitudes. -/
theorem chain_error {device : Device} (aligned : AlignedDot device) {a b : ℕ → ℕ → Half} {x y : ℕ → ℕ → ℝ}
    {init : Word} (zero : F32.number? init = some 0)
    (left : ∀ s < 8, ∀ k < 16, IsCode (a s k) (x s k)) (right : ∀ s < 8, ∀ k < 16, IsCode (b s k) (y s k))
    {size : ℝ} (sizes : ∑ s ∈ Finset.range 8, ∑ k ∈ Finset.range 16,
      (|x s k| + 2 ^ (-126 : ℤ)) * (|y s k| + 2 ^ (-126 : ℤ)) ≤ size) (small : size ≤ 2 ^ (100 : ℕ)) :
    ∃ r : ℚ, F32.number? (chain (fun s => device.dot ((List.range 16).map fun k => (a s k, b s k))) init 8) = some r ∧
      |(r : ℝ) - ∑ s ∈ Finset.range 8, ∑ k ∈ Finset.range 16, x s k * y s k| ≤
        2 / 1000000 * size + 2 ^ (-140 : ℤ) := by
  let pairs := chainPairs (fun s => (List.range 16).map fun k => (a s k, b s k)) 8
  have length : pairs.length = 128 := by simp [pairs, chainPairs, List.length_flatMap]
  have total : ((exactSum pairs : ℚ) : ℝ) = ∑ s ∈ Finset.range 8, ∑ k ∈ Finset.range 16, x s k * y s k := by
    rw [exactSum, chain_sum]
    push_cast
    exact Finset.sum_congr rfl fun s hs => Finset.sum_congr rfl fun k hk =>
      halfProduct_of (left s (Finset.mem_range.mp hs) k (Finset.mem_range.mp hk))
        (right s (Finset.mem_range.mp hs) k (Finset.mem_range.mp hk))
  have bounded : ((sizeSum pairs : ℚ) : ℝ) ≤ size := by
    refine le_trans ?_ sizes
    rw [sizeSum, chain_sum]
    push_cast
    exact Finset.sum_le_sum fun s hs => Finset.sum_le_sum fun k hk =>
      productSize_le (left s (Finset.mem_range.mp hs) k (Finset.mem_range.mp hk))
        (right s (Finset.mem_range.mp hs) k (Finset.mem_range.mp hk))
  have nonneg : 0 ≤ sizeSum pairs := sizeSum_nonneg _
  have error : halvesError pairs.length |0| (sizeSum pairs) ≤ 2 / 1000000 * sizeSum pairs + 2 ^ (-140 : ℤ) := by
    rw [length, halvesError, alignedError, abs_zero, zero_add]
    have grown : addendGrowth ^ (128 / Grouping.whole.size) ≤ 1 + 1 / 1000000 := by
      norm_num [addendGrowth, unit32, addendLoss, Grouping.size]
    have product : productGrowth .whole - 1 ≤ 8 / 10000000 := by
      norm_num [productGrowth, productLoss, Grouping.places, unit32]
    have ge : 1 ≤ addendGrowth ^ (128 / Grouping.whole.size) := one_le_pow₀ addendGrowth_ge
    have ge' := productGrowth_ge .whole
    have tail : ((128 / Grouping.whole.size : ℕ) : ℚ) * addendGrowth ^ (128 / Grouping.whole.size) * eta32 ≤
        2 ^ (-140 : ℤ) := by
      have : ((128 / Grouping.whole.size : ℕ) : ℚ) = 16 := by norm_num [Grouping.size]
      rw [this]
      calc _ ≤ 16 * (1 + 1 / 1000000 : ℚ) * eta32 := by
            refine mul_le_mul_of_nonneg_right (by linarith) (by norm_num [eta32])
        _ ≤ _ := by norm_num [eta32]
    have one := mul_le_mul_of_nonneg_right (sub_le_iff_le_add'.mpr grown) nonneg
    have two : (productGrowth .whole - 1) * addendGrowth ^ (128 / Grouping.whole.size) * sizeSum pairs ≤
        8 / 10000000 * (1 + 1 / 1000000) * sizeSum pairs :=
      mul_le_mul_of_nonneg_right (mul_le_mul product grown (by linarith) (by norm_num)) nonneg
    linarith
  have finite : FiniteHalves pairs := by
    intro pair member
    obtain ⟨s, hs, member⟩ := List.mem_flatMap.mp member
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp member
    obtain ⟨p, hp, -⟩ := left s (List.mem_range.mp hs) k (List.mem_range.mp hk)
    obtain ⟨q, hq, -⟩ := right s (List.mem_range.mp hs) k (List.mem_range.mp hk)
    exact ⟨by rw [hp]; rfl, by rw [hq]; rfl⟩
  have below : sizeSum pairs ≤ 2 ^ (100 : ℕ) := by exact_mod_cast bounded.trans small
  have range : F32.NoOverflow (|0| + sizeSum pairs + halvesError pairs.length |0| (sizeSum pairs)) := by
    have positive : 0 ≤ halvesError pairs.length |0| (sizeSum pairs) :=
      alignedError_nonneg _ _ (abs_nonneg _) nonneg
    refine noOverflow_of_le ?_
    rw [abs_zero, zero_add] at *
    rw [abs_of_nonneg (add_nonneg nonneg positive)]
    refine (add_le_add below (error.trans (add_le_add (mul_le_mul_of_nonneg_left below (by norm_num)) le_rfl))).trans ?_
    norm_num
  obtain ⟨r, number, close⟩ := chain_expected device aligned (fun s => (List.range 16).map fun k => (a s k, b s k))
    init 0 8 (fun _ _ => by simp) zero finite range
  refine ⟨r, number, ?_⟩
  rw [zero_add] at close
  have real : |(r : ℝ) - (exactSum pairs : ℚ)| ≤ ((2 / 1000000 * sizeSum pairs + 2 ^ (-140 : ℤ) : ℚ) : ℝ) := by
    exact_mod_cast close.trans error
  rw [total] at real
  refine real.trans ?_
  push_cast
  linarith

end AMDGPU.Symbolic
