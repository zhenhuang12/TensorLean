import AMDGPU.Symbolic.MetaTheory.Products
import AMDGPU.Symbolic.MetaTheory.Trees

/-!
Registers that hold a number or `-∞`. A kernel that hides keys gives them the score `-∞`, and its running
maximum starts there. Maxima, sums that the compiler has merged and chains of products that continue an
accumulator are read here without assuming that a register is finite.
-/

noncomputable section

namespace AMDGPU.Symbolic

open Reconstruct.Numerics

variable {target : AMDGPU.Target} {G : Graph} {env : Env} {lane : Fin 64} {a b c : Word}

/-- The register holds the number `x`, or `-∞` if `x` is `⊥`. -/
def Level (word : Word) : WithBot ℚ → Prop
  | ⊥ => F32.decode word = .inf true
  | (x : ℚ) => F32.number? word = some x

theorem Level.unique {x y : WithBot ℚ} (hx : Level a x) (hy : Level a y) : x = y := by
  cases x <;> cases y <;> simp only [Level] at hx hy
  · rfl
  · simp [F32.number?, hx] at hy
  · simp [F32.number?, hy] at hx
  · rw [hx] at hy
    cases hy
    rfl

theorem level_congr {x : WithBot ℚ} (same : F32.decode a = F32.decode b) (h : Level b x) : Level a x := by
  cases x
  · exact same.trans h
  · exact (number_congr same).trans h

theorem not_zero_of_inf {negative : Bool} (h : F32.decode a = .inf negative) : F32.isZero a = false := by
  by_contra zero
  have zero : a &&& 0x7fffffff = 0 := by simpa [F32.isZero] using zero
  have low : a.toNat % 2 ^ 31 = 0 := by
    have same := congrArg BitVec.toNat zero
    rw [BitVec.toNat_and] at same
    rw [← Nat.and_two_pow_sub_one_eq_mod]
    exact same
  have exponent : (a.extractLsb' 23 8).toNat = 0 := by
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    omega
  simp [F32.decode, exponent] at h

theorem level_maxValue {x y : WithBot ℚ} (ha : Level a x) (hb : Level b y) : Level (F32.maxValue a b) (max x y) := by
  have nan {w : Word} (h : F32.decode w = .inf true) : F32.isNaN w = false := by simp [F32.isNaN, h]
  have zero {w : Word} (h : F32.decode w = .inf true) : F32.isZero w = false :=
    not_zero_of_inf h
  cases x with
  | bot =>
    have ha : F32.decode a = .inf true := ha
    cases y with
    | bot =>
      have hb : F32.decode b = .inf true := hb
      simp [F32.maxValue, F32.isSignaling, nan ha, nan hb, zero ha, F32.less, ha, hb, F32.lessValue, Level]
    | coe y =>
      obtain ⟨_, _, decoded, -⟩ := decode_of_number hb
      have less : F32.less a b = true := by simp [F32.less, decoded, ha, F32.lessValue]
      simpa [F32.maxValue, F32.isSignaling, nan ha, number_not_nan hb, zero ha, less] using hb
  | coe x =>
    cases y with
    | bot =>
      have hb : F32.decode b = .inf true := hb
      obtain ⟨_, _, decoded, -⟩ := decode_of_number ha
      have less : F32.less a b = false := by simp [F32.less, decoded, hb, F32.lessValue]
      simpa [F32.maxValue, F32.isSignaling, nan hb, number_not_nan ha, zero hb, less] using ha
    | coe y =>
      rw [← WithBot.coe_max]
      exact maxValue_number ha hb

theorem level_max {x y : WithBot ℚ} (ha : Level a x) (hb : Level b y) : Level (F32.max target a b) (max x y) :=
  level_congr (F32.decode_withNaN ..) (level_maxValue ha hb)

theorem level_max3 {x y z : WithBot ℚ} (ha : Level a x) (hb : Level b y) (hc : Level c z) :
    Level (F32.max3 target a b c) (max (max x y) z) :=
  level_congr (F32.decode_withNaN ..) (level_maxValue (level_maxValue ha hb) hc)

/-! ### The largest of some scores -/

/-- `x` is a largest score among the keys that satisfy `p`, up to an error `e` in each score. It is `⊥` if
no key does. -/
def BestOf (e : ℝ) (score : ℕ → ℝ) (p : ℕ → Prop) : WithBot ℚ → Prop
  | ⊥ => ∀ key, ¬p key
  | (x : ℚ) => (∃ key, p key ∧ |(x : ℝ) - score key| ≤ e) ∧ ∀ key, p key → score key ≤ x + e

variable {e : ℝ} {score : ℕ → ℝ} {p q : ℕ → Prop}

theorem BestOf.congr {x : WithBot ℚ} (h : BestOf e score p x) (same : ∀ key, p key ↔ q key) : BestOf e score q x := by
  rwa [show q = p from funext fun key => propext (same key).symm]

theorem BestOf.or {x y : WithBot ℚ} (hp : BestOf e score p x) (hq : BestOf e score q y) :
    BestOf e score (fun key => p key ∨ q key) (max x y) := by
  cases x with
  | bot =>
    rw [max_eq_right bot_le]
    exact hq.congr fun key => (or_iff_right (hp key)).symm
  | coe x =>
    cases y with
    | bot =>
      rw [max_eq_left bot_le]
      exact hp.congr fun key => (or_iff_left (hq key)).symm
    | coe y =>
      rw [← WithBot.coe_max]
      obtain ⟨⟨k, pk, near⟩, above⟩ := hp
      obtain ⟨⟨k', qk, near'⟩, above'⟩ := hq
      refine ⟨?_, ?_⟩
      · rcases max_choice x y with h | h <;> rw [h]
        · exact ⟨k, .inl pk, near⟩
        · exact ⟨k', .inr qk, near'⟩
      · rintro key (h | h)
        · have : (x : ℝ) ≤ (max x y : ℚ) := by exact_mod_cast le_max_left x y
          linarith [above key h]
        · have : (y : ℝ) ≤ (max x y : ℚ) := by exact_mod_cast le_max_right x y
          linarith [above' key h]

/-- A tree of maxima holds the best of what its leaves hold. -/
theorem Graph.max_best (wf : G.Wf) {of : Id → ℕ → Prop} : ∀ (depth : ℕ) (id : Id),
    (∀ leaf ∈ G.maxLeaves target depth id, ∃ x, Level (G.value env leaf lane) x ∧ BestOf e score (of leaf) x) →
    ∃ x, Level (G.value env id lane) x ∧
      BestOf e score (fun key => ∃ leaf ∈ G.maxLeaves target depth id, of leaf key) x
  | 0, id, leaves => by simpa [maxLeaves] using leaves id (by simp [maxLeaves])
  | depth + 1, id, leaves => by
    have single : ∀ list : List Id, list = [id] →
        (∀ leaf ∈ list, ∃ x, Level (G.value env leaf lane) x ∧ BestOf e score (of leaf) x) →
        ∃ x, Level (G.value env id lane) x ∧ BestOf e score (fun key => ∃ leaf ∈ list, of leaf key) x := by
      rintro _ rfl each
      simpa using each id (by simp)
    have ih := Graph.max_best wf (of := of) depth
    unfold maxLeaves at leaves ⊢
    split at leaves
    · rename_i target' a b c found
      by_cases same : target' = target
      · subst same
        simp only [decide_true, Bool.cond_true, List.mem_append] at leaves ⊢
        obtain ⟨x, lx, bx⟩ := ih a fun leaf member => leaves leaf (.inl member)
        obtain ⟨y, ly, by_⟩ := ih b fun leaf member => leaves leaf (.inr (.inl member))
        obtain ⟨z, lz, bz⟩ := ih c fun leaf member => leaves leaf (.inr (.inr member))
        refine ⟨max (max x y) z, ?_, ((bx.or by_).or bz).congr fun key => ?_⟩
        · rw [value_of_get env wf found]
          exact level_max3 lx ly lz
        · constructor
          · rintro ((⟨leaf, member, h⟩ | ⟨leaf, member, h⟩) | ⟨leaf, member, h⟩)
            exacts [⟨leaf, .inl member, h⟩, ⟨leaf, .inr (.inl member), h⟩, ⟨leaf, .inr (.inr member), h⟩]
          · rintro ⟨leaf, member | member | member, h⟩
            exacts [.inl (.inl ⟨leaf, member, h⟩), .inl (.inr ⟨leaf, member, h⟩), .inr ⟨leaf, member, h⟩]
      · simp only [same, decide_false, Bool.cond_false] at leaves ⊢
        exact single _ rfl leaves
    · rename_i target' a b found
      by_cases same : target' = target
      · subst same
        simp only [decide_true, Bool.cond_true, List.mem_append] at leaves ⊢
        obtain ⟨x, lx, bx⟩ := ih a fun leaf member => leaves leaf (.inl member)
        obtain ⟨y, ly, by_⟩ := ih b fun leaf member => leaves leaf (.inr member)
        refine ⟨max x y, ?_, (bx.or by_).congr fun key => ?_⟩
        · rw [value_of_get env wf found]
          exact level_max lx ly
        · constructor
          · rintro (⟨leaf, member, h⟩ | ⟨leaf, member, h⟩)
            exacts [⟨leaf, .inl member, h⟩, ⟨leaf, .inr member, h⟩]
          · rintro ⟨leaf, member | member, h⟩
            exacts [.inl ⟨leaf, member, h⟩, .inr ⟨leaf, member, h⟩]
      · simp only [same, decide_false, Bool.cond_false] at leaves ⊢
        exact single _ rfl leaves
    · exact single _ rfl leaves

/-! ### Sums in which a repeated part is added once with the factor 2 -/

/-- The addends of a sum, where `2 * a + b` counts those of `a` twice. -/
def Graph.addends (G : Graph) (target : AMDGPU.Target) : ℕ → Id → List Id
  | 0, id => [id]
  | depth + 1, id => match G.get id with
    | some ⟨.lanes (.fadd target'), [a, b]⟩ => bif decide (target' = target) then
        G.addends target depth a ++ G.addends target depth b else [id]
    | some ⟨.lanes (.ffma target'), [two, a, b]⟩ =>
      bif decide (target' = target) && decide (G.get two = some ⟨.const 0x40000000, []⟩) then
        G.addends target depth a ++ (G.addends target depth a ++ G.addends target depth b) else [id]
    | _ => [id]

theorem two_number : F32.number? (0x40000000 : Word) = some 2 := by
  simp [F32.number?, F32.decode, F32.signed]
  norm_num

/-- One operation on numbers that already err. -/
theorem fused_grown {a b : Word} {x y exactA exactB sizeA sizeB growth tail : ℚ} (ha : F32.number? a = some x)
    (hb : F32.number? b = some y) (errA : |x - exactA| ≤ (growth - 1) * sizeA + tail)
    (errB : |y - exactB| ≤ (growth - 1) * sizeB + tail) (boundA : |exactA| ≤ sizeA) (boundB : |exactB| ≤ sizeB)
    (tails : 0 ≤ tail) (small : growth * (sizeA + (sizeA + sizeB)) + 3 * tail ≤ 2 ^ (127 : ℕ)) :
    ∃ r, F32.number? (F32.fma target 0x40000000 a b) = some r ∧
      |r - (exactA + (exactA + exactB))| ≤
        (growth * (1 + unit32) - 1) * (sizeA + (sizeA + sizeB)) + (3 * (1 + unit32) * tail + eta32) := by
  have sizeX : |x| ≤ growth * sizeA + tail := by
    have := abs_sub_abs_le_abs_sub x exactA
    linarith
  have sizeY : |y| ≤ growth * sizeB + tail := by
    have := abs_sub_abs_le_abs_sub y exactB
    linarith
  have total : |2 * x + y| ≤ growth * (sizeA + (sizeA + sizeB)) + 3 * tail := by
    have := abs_add_le (2 * x) y
    rw [abs_mul, abs_of_pos (show (0 : ℚ) < 2 by norm_num)] at this
    linarith
  obtain ⟨r, number, close⟩ := (operation_error_expected target 0x40000000 a b 2 x y two_number ha hb).2.2
    (noOverflow_of_real (total.trans small))
  refine ⟨r, number, ?_⟩
  have unit : 0 ≤ unit32 := by norm_num [unit32]
  have scaled := mul_le_mul_of_nonneg_left total unit
  have split := abs_sub_le r (2 * x + y) (exactA + (exactA + exactB))
  have parts : |2 * x + y - (exactA + (exactA + exactB))| ≤
      2 * ((growth - 1) * sizeA + tail) + ((growth - 1) * sizeB + tail) := by
    rw [show 2 * x + y - (exactA + (exactA + exactB)) = 2 * (x - exactA) + (y - exactB) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (show (0 : ℚ) < 2 by norm_num)]
    linarith
  linarith

theorem Graph.addends_sound (wf : G.Wf) {number : Id → ℚ} : ∀ (depth : ℕ) (id : Id),
    (∀ leaf ∈ G.addends target depth id, F32.number? (G.value env leaf lane) = some (number leaf)) →
    (1 + unit32) ^ depth * ((G.addends target depth id).map fun leaf => |number leaf|).sum + 5 ^ depth * eta32 ≤
      2 ^ (126 : ℕ) →
    ∃ r, F32.number? (G.value env id lane) = some r ∧
      |r - ((G.addends target depth id).map number).sum| ≤
        ((1 + unit32) ^ depth - 1) * ((G.addends target depth id).map fun leaf => |number leaf|).sum +
          5 ^ depth * eta32
  | 0, id, leaves, _ => ⟨number id, leaves id (by simp [addends]), by simp [addends]; norm_num [eta32]⟩
  | depth + 1, id, leaves, small => by
    have unit : 0 ≤ unit32 := by norm_num [unit32]
    have eta : 0 < eta32 := by norm_num [eta32]
    have grown : 1 ≤ (1 + unit32) ^ depth := one_le_pow₀ (by linarith)
    have less : (1 + unit32) ^ depth ≤ (1 + unit32) ^ (depth + 1) := pow_le_pow_right₀ (by linarith) (by omega)
    have power : (1 : ℚ) ≤ 5 ^ depth := one_le_pow₀ (by norm_num)
    have tail : 0 ≤ 5 ^ depth * eta32 := by positivity
    have next : (5 : ℚ) ^ (depth + 1) * eta32 = 5 * (5 ^ depth * eta32) := by ring
    have least : eta32 ≤ 5 ^ depth * eta32 := le_mul_of_one_le_left eta.le power
    have twice := mul_le_mul_of_nonneg_right (show 3 * unit32 ≤ 1 / 2 by norm_num [unit32]) tail
    have sizes (list : List Id) : 0 ≤ (list.map fun leaf => |number leaf|).sum :=
      List.sum_nonneg fun _ member => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp member
        exact abs_nonneg _
    have bound (list : List Id) : |(list.map number).sum| ≤ (list.map fun leaf => |number leaf|).sum := by
      induction list with
      | nil => simp
      | cons first rest ih => simpa using (abs_add_le _ _).trans (add_le_add_right ih _)
    have single : ∀ list : List Id, list = [id] →
        (∀ leaf ∈ list, F32.number? (G.value env leaf lane) = some (number leaf)) →
        ∃ r, F32.number? (G.value env id lane) = some r ∧ |r - (list.map number).sum| ≤
          ((1 + unit32) ^ (depth + 1) - 1) * (list.map fun leaf => |number leaf|).sum + 5 ^ (depth + 1) * eta32 := by
      rintro _ rfl each
      refine ⟨number id, each id (by simp), ?_⟩
      have : 1 ≤ (1 + unit32) ^ (depth + 1) := one_le_pow₀ (by linarith)
      simpa using add_nonneg (mul_nonneg (by linarith) (abs_nonneg (number id))) (by linarith)
    have ih := Graph.addends_sound wf (number := number) depth
    unfold addends at leaves small ⊢
    split at leaves
    · rename_i target' a b found
      by_cases same : target' = target
      · subst same
        rw [found] at small
        simp only [decide_true, Bool.cond_true, List.mem_append, List.map_append, List.sum_append] at leaves small ⊢
        have sa := sizes (G.addends target' depth a)
        have sb := sizes (G.addends target' depth b)
        have both := mul_le_mul_of_nonneg_right less (add_nonneg sa sb)
        have partA := mul_nonneg (zero_le_one.trans grown) sa
        have partB := mul_nonneg (zero_le_one.trans grown) sb
        obtain ⟨x, nx, ex⟩ := ih a (fun leaf member => leaves leaf (.inl member)) (by linarith)
        obtain ⟨y, ny, ey⟩ := ih b (fun leaf member => leaves leaf (.inr member)) (by linarith)
        have sizeX : |x| ≤ (1 + unit32) ^ depth * ((G.addends target' depth a).map fun leaf => |number leaf|).sum +
            5 ^ depth * eta32 := by
          have := abs_sub_abs_le_abs_sub x ((G.addends target' depth a).map number).sum
          have := bound (G.addends target' depth a)
          linarith
        have sizeY : |y| ≤ (1 + unit32) ^ depth * ((G.addends target' depth b).map fun leaf => |number leaf|).sum +
            5 ^ depth * eta32 := by
          have := abs_sub_abs_le_abs_sub y ((G.addends target' depth b).map number).sum
          have := bound (G.addends target' depth b)
          linarith
        have total := (abs_add_le x y).trans (add_le_add sizeX sizeY)
        obtain ⟨r, nr, er⟩ := (operation_error_expected target' _ _ 0 x y 0 nx ny
          (by simp [F32.number?, F32.decode, F32.signed])).1 (noOverflow_of_real (total.trans (by
            have : (2 : ℚ) ^ (127 : ℕ) = 2 * 2 ^ (126 : ℕ) := by norm_num
            linarith)))
        refine ⟨r, ?_, ?_⟩
        · rw [value_of_get env wf found]
          exact nr
        · rw [pow_succ, next]
          have scaled := mul_le_mul_of_nonneg_left total unit
          have split := abs_sub_le r (x + y)
            (((G.addends target' depth a).map number).sum + ((G.addends target' depth b).map number).sum)
          have parts := abs_add_le (x - ((G.addends target' depth a).map number).sum)
            (y - ((G.addends target' depth b).map number).sum)
          rw [show x - ((G.addends target' depth a).map number).sum + (y - ((G.addends target' depth b).map number).sum) =
            x + y - (((G.addends target' depth a).map number).sum + ((G.addends target' depth b).map number).sum) by
              ring] at parts
          linarith
      · simp only [same, decide_false, Bool.cond_false] at leaves ⊢
        exact single _ rfl leaves
    · rename_i target' two a b found
      by_cases same : target' = target ∧ G.get two = some ⟨.const 0x40000000, []⟩
      · obtain ⟨rfl, constant⟩ := same
        rw [found] at small
        simp only [constant, decide_true, Bool.and_true, Bool.cond_true, List.mem_append, List.map_append,
          List.sum_append] at leaves small ⊢
        have sa := sizes (G.addends target' depth a)
        have sb := sizes (G.addends target' depth b)
        have both := mul_le_mul_of_nonneg_right less (add_nonneg sa (add_nonneg sa sb))
        have partA := mul_nonneg (zero_le_one.trans grown) sa
        have partB := mul_nonneg (zero_le_one.trans grown) sb
        obtain ⟨x, nx, ex⟩ := ih a (fun leaf member => leaves leaf (.inl member)) (by linarith)
        obtain ⟨y, ny, ey⟩ := ih b (fun leaf member => leaves leaf (.inr (.inr member))) (by linarith)
        obtain ⟨r, nr, er⟩ := fused_grown (target := target') nx ny ex ey (bound _) (bound _) tail (by
          have : (2 : ℚ) ^ (127 : ℕ) = 2 * 2 ^ (126 : ℕ) := by norm_num
          have : (0 : ℚ) < 2 ^ (126 : ℕ) := by norm_num
          linarith)
        refine ⟨r, ?_, ?_⟩
        · rw [value_of_get env wf found]
          simp only [Op.eval, LaneOp.eval, List.map_cons, List.map_nil, value_of_get env wf constant]
          exact nr
        · rw [pow_succ, next]
          refine er.trans (add_le_add le_rfl ?_)
          linarith
      · have closed : (decide (target' = target) && decide (G.get two = some ⟨.const 0x40000000, []⟩)) = false := by
          simpa using same
        simp only [closed, Bool.cond_false] at leaves ⊢
        exact single _ rfl leaves
    · exact single _ rfl leaves

end AMDGPU.Symbolic
