import AMDGPU.Lowering.Instr.DivideSpec
import AMDGPU.Lowering.Instr.ArithmeticRows
import AMDGPU.Lowering.Instr.FloatRows
import AMDGPU.Lowering.Instr.Walk

/-! Proof for `div` and `rem`. -/

namespace AMDGPU.Lowering.Rows

open Instr (wellSpaced maxStates)

/-! ### Numbers in registers -/

theorem mem_block (first k index : Nat) :
    index ∈ (List.range k).map (first + ·) ↔ first ≤ index ∧ index < first + k := by
  simp only [List.mem_map, List.mem_range]
  exact ⟨fun ⟨j, small, same⟩ => by omega, fun bounds => ⟨index - first, by omega, by omega⟩⟩

theorem number_congr (r r' : Regs) (lane : Fin 64) (k : Nat) : ∀ first : Nat,
    (∀ index, first ≤ index → index < first + k → (r'.vgpr index)[lane] = (r.vgpr index)[lane]) →
    number r' lane first k = number r lane first k := by
  induction k with
  | zero => exact fun _ _ => rfl
  | succ k step =>
    intro first same
    rw [number, number, same first (by omega) (by omega),
      step (first + 1) fun index low high => same index (by omega) (by omega)]

theorem Keeps.number {r r' : Regs} {vregs sregs : List Nat} (keeps : Keeps r r' vregs sregs) (lane : Fin 64)
    (first k : Nat) (apart : ∀ index ∈ vregs, index < first ∨ first + k ≤ index) :
    number r' lane first k = number r lane first k :=
  number_congr r r' lane k first fun index low high => by
    rw [keeps.1 index fun member => by have := apart index member; omega]

theorem number_lt (r : Regs) (lane : Fin 64) (k : Nat) : ∀ first : Nat, number r lane first k < 2 ^ (32 * k) := by
  induction k with
  | zero => exact fun _ => Nat.one_pos
  | succ k step =>
    intro first
    have low := (r.vgpr first)[lane].isLt
    have high := step (first + 1)
    rw [number, show 32 * (k + 1) = 32 + 32 * k by omega, pow_add]
    nlinarith

theorem number_top (r : Regs) (lane : Fin 64) (k : Nat) : ∀ first : Nat,
    number r lane first (k + 1) = number r lane first k + 2 ^ (32 * k) * (r.vgpr (first + k))[lane].toNat := by
  induction k with
  | zero => intro first; simp [number]
  | succ k step =>
    intro first
    rw [number, step (first + 1), number, show first + 1 + k = first + (k + 1) by omega,
      show 32 * (k + 1) = 32 + 32 * k by omega, pow_add]
    ring

/-- The value of an operand that is a number or zero. -/
def operand (r : Regs) (lane : Fin 64) (k : Nat) : Option Nat → Nat
  | some first => number r lane first k
  | none => 0

theorem operand_succ (r : Regs) (lane : Fin 64) (k : Nat) (source : Option Nat) :
    operand r lane (k + 1) source =
      (r.vsrc lane (numberWord source)).toNat + 2 ^ 32 * operand r lane k (source.map (· + 1)) := by
  cases source <;> rfl

/-- A chain may write over an operand, but only in the same place. -/
def Aligned (dst k : Nat) (source : Option Nat) : Prop :=
  ∀ first : Nat, source = some first → first = dst ∨ first + k ≤ dst ∨ dst + k ≤ first

theorem Aligned.next {dst k : Nat} {source : Option Nat} (aligned : Aligned dst (k + 1) source) :
    Aligned (dst + 1) k (source.map (· + 1)) := by
  intro first same
  obtain ⟨old, member, rfl⟩ := Option.map_eq_some_iff.mp same
  have := aligned old member
  omega

/-- Writing the first word leaves the rest of an operand. -/
theorem Aligned.kept {dst k : Nat} {source : Option Nat} (aligned : Aligned dst (k + 1) source) {r r' : Regs}
    {sregs : List Nat} (keeps : Keeps r r' [dst] sregs) (lane : Fin 64) :
    operand r' lane k (source.map (· + 1)) = operand r lane k (source.map (· + 1)) := by
  cases source with
  | none => rfl
  | some first =>
    have := aligned first rfl
    refine keeps.number lane (first + 1) k fun index member => ?_
    have := List.mem_singleton.mp member
    omega

/-- One addition with carry. -/
theorem carry_step (subtract : Bool) (r : Regs) (dst carry : Nat) (a b : VSrc) :
    ∃ r', Run [.addCarry subtract dst carry a b (some carry)] r r' ∧
      (∀ lane : Fin 64, r.exec[lane] = true →
        let result := (if subtract then Ops.subbU32 else Ops.addcU32) (r.vsrc lane a) (r.vsrc lane b) (r.mask carry lane)
        (r'.vgpr dst)[lane] = result.1 ∧ r'.mask carry lane = result.2) ∧
      Keeps r r' [dst] [carry, carry + 1] := by
  refine ⟨_, run_single fun _ => rfl, fun lane on => ?_, fun index outside => ?_, fun index outside => ?_⟩
  · refine ⟨?_, ?_⟩
    · rw [setAll_cons, show ∀ (q : Regs) (bits : BitVec 64), (q.setAll (writeS64 carry bits)).vgpr = q.vgpr from
        fun _ _ => rfl]
      simp only [vgpr_set_v, ite_true, Fin.getElem_fin, mergeLanes_get _ _ _ _ lane.isLt]
      rw [show r.exec[lane.val] = true from on]
      simp [Regs.carry]
    · rw [setAll_cons, mask_writeS64, getLsbD_ofFnLE, on, Bool.true_and]
      simp [Regs.carry]
  · have away : index ≠ dst := by simpa using outside
    change (Regs.setAll _ _).vgpr index = _
    rw [setAll_cons, show ∀ (q : Regs) (bits : BitVec 64), (q.setAll (writeS64 carry bits)).vgpr = q.vgpr from
      fun _ _ => rfl, vgpr_set_v, ite_eq_right away]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at outside
    rw [setAll_cons, sgpr_writeS64 _ _ _ _ outside.1 outside.2, sgpr_set_v]

theorem carry_chain (subtract : Bool) (carry : Nat) (free : carry + 1 < execReg) (k : Nat) :
    ∀ (dst : Nat) (a b : Option Nat) (r : Regs), Aligned dst k a → Aligned dst k b →
      ∃ r', Run (carryChain subtract carry dst a b k) r r' ∧
        (∀ lane : Fin 64, r.exec[lane] = true →
          if subtract then
            number r' lane dst k + operand r lane k b + (r.mask carry lane).toNat =
              operand r lane k a + 2 ^ (32 * k) * (r'.mask carry lane).toNat
          else
            number r' lane dst k + 2 ^ (32 * k) * (r'.mask carry lane).toNat =
              operand r lane k a + operand r lane k b + (r.mask carry lane).toNat) ∧
        Keeps r r' ((List.range k).map (dst + ·)) [carry, carry + 1] := by
  induction k with
  | zero =>
    intro dst a b r _ _
    refine ⟨r, .nil r, fun lane _ => ?_, fun _ _ => rfl, fun _ _ => rfl⟩
    cases subtract <;> cases a <;> cases b <;> simp [number, operand]
  | succ k step =>
    intro dst a b r alignedA alignedB
    obtain ⟨r₁, run₁, word, keeps₁⟩ := carry_step subtract r dst carry (numberWord a) (numberWord b)
    obtain ⟨r₂, run₂, rest, keeps₂⟩ := step (dst + 1) (a.map (· + 1)) (b.map (· + 1)) r₁ alignedA.next alignedB.next
    have exec : r₁.exec = r.exec := keeps₁.sameExec (by simp; omega)
    refine ⟨r₂, run₁.append run₂, fun lane on => ?_, (keeps₁.append keeps₂).mono ?_ (by simp)⟩
    · obtain ⟨low, flag⟩ := word lane on
      have high := rest lane (by rw [exec]; exact on)
      rw [alignedA.kept keeps₁, alignedB.kept keeps₁, flag] at high
      have first : (r₂.vgpr dst)[lane] = (r₁.vgpr dst)[lane] := by
        rw [keeps₂.1 dst fun member => by have := (mem_block _ _ _).mp member; omega]
      rw [number, first, low, operand_succ, operand_succ, show 32 * (k + 1) = 32 + 32 * k by omega, pow_add]
      have exact := Ops.carry_expected (r.vsrc lane (numberWord a)) (r.vsrc lane (numberWord b)) (r.mask carry lane)
      cases subtract with
      | false =>
        simp only [Bool.false_eq_true, ite_false] at high ⊢
        have sum := exact.1
        linear_combination sum + 2 ^ 32 * high
      | true =>
        simp only [ite_true] at high ⊢
        have difference := exact.2
        zify at high ⊢
        linear_combination difference + 2 ^ 32 * high
    · intro index member
      simp only [List.mem_append, List.mem_singleton, mem_block] at member ⊢
      omega

theorem choose_words (mask : Nat) (k : Nat) : ∀ (dst no yes : Nat) (r : Regs), Aligned dst k (some no) →
    Aligned dst k (some yes) →
    ∃ r', Run (chooseWords mask dst no yes k) r r' ∧
      (∀ lane : Fin 64, r.exec[lane] = true →
        number r' lane dst k = if r.mask mask lane then number r lane yes k else number r lane no k) ∧
      Keeps r r' ((List.range k).map (dst + ·)) [] := by
  induction k with
  | zero => exact fun dst no yes r _ _ => ⟨r, .nil r, fun lane _ => by simp [number], fun _ _ => rfl, fun _ _ => rfl⟩
  | succ k step =>
    intro dst no yes r alignedNo alignedYes
    obtain ⟨r₁, run₁, word, keeps₁⟩ := vector_step (r := r) (instr := .vcndmask dst (.vgpr no) (.vgpr yes) mask)
      (value := fun lane => if r.mask mask lane then (r.vgpr yes)[lane] else (r.vgpr no)[lane]) fun _ => rfl
    obtain ⟨r₂, run₂, rest, keeps₂⟩ := step (dst + 1) (no + 1) (yes + 1) r₁ alignedNo.next alignedYes.next
    refine ⟨r₂, run₁.append run₂, fun lane on => ?_, (keeps₁.append keeps₂).mono ?_ (by simp)⟩
    · have high := rest lane (by rw [keeps₁.sameExec (by simp)]; exact on)
      have keptNo := alignedNo.kept keeps₁ lane
      have keptYes := alignedYes.kept keeps₁ lane
      simp only [operand, Option.map_some] at keptNo keptYes
      rw [keptNo, keptYes, keeps₁.sameMask mask (by simp) (by simp)] at high
      have first : (r₂.vgpr dst)[lane] = (r₁.vgpr dst)[lane] := by
        rw [keeps₂.1 dst fun member => by have := (mem_block _ _ _).mp member; omega]
      rw [number, first, word.active lane on, high, number, number]
      cases r.mask mask lane <;> rfl
    · intro index member
      simp only [List.mem_append, List.mem_singleton, mem_block] at member ⊢
      omega

/-- Copies to registers that no operand uses. Inactive lanes keep the destination. -/
theorem copy_words (sources : List VSrc) : ∀ (dst : Nat) (r : Regs),
    (∀ index : Nat, VSrc.vgpr index ∈ sources → index < dst ∨ dst + sources.length ≤ index) →
    ∃ r', Run (copyWords dst sources) r r' ∧
      (∀ lane : Fin 64, r.exec[lane] = true → number r' lane dst sources.length = sourceNumber r lane sources) ∧
      (∀ lane : Fin 64, r.exec[lane] = false → ∀ index : Nat, (r'.vgpr index)[lane] = (r.vgpr index)[lane]) ∧
      Keeps r r' ((List.range sources.length).map (dst + ·)) [] := by
  induction sources with
  | nil => exact fun dst r _ => ⟨r, .nil r, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  | cons source sources step =>
    intro dst r apart
    simp only [List.length_cons] at apart ⊢
    obtain ⟨r₁, run₁, word, keeps₁⟩ := vector_step (r := r) (instr := .vop1 .mov dst source)
      (value := fun lane => r.vsrc lane source) fun _ => rfl
    obtain ⟨r₂, run₂, rest, off₂, keeps₂⟩ := step (dst + 1) r₁ fun index member => by
      have := apart index (List.mem_cons_of_mem _ member)
      omega
    have same : ∀ (lane : Fin 64) (list : List VSrc), (∀ index : Nat, VSrc.vgpr index ∈ list → index ≠ dst) →
        sourceNumber r₁ lane list = sourceNumber r lane list := by
      intro lane list away
      induction list with
      | nil => rfl
      | cons first list more =>
        rw [sourceNumber, sourceNumber, more fun index member => away index (List.mem_cons_of_mem _ member),
          keeps₁.sameSource first (fun index here => by simpa using away index (here ▸ List.mem_cons_self))
            (fun _ _ => List.not_mem_nil) lane]
    refine ⟨r₂, run₁.append run₂, fun lane on => ?_, fun lane off index => ?_, (keeps₁.append keeps₂).mono ?_ (by simp)⟩
    · have high := rest lane (by rw [keeps₁.sameExec (by simp)]; exact on)
      rw [same lane sources fun index member => by have := apart index (List.mem_cons_of_mem _ member); omega] at high
      have first : (r₂.vgpr dst)[lane] = (r₁.vgpr dst)[lane] := by
        rw [keeps₂.1 dst fun member => by have := (mem_block _ _ _).mp member; omega]
      rw [number, first, word.active lane on, high, sourceNumber]
    · rw [off₂ lane (by rw [keeps₁.sameExec (by simp)]; exact off), word.inactive keeps₁ lane off]
    · intro index member
      simp only [List.mem_append, List.mem_singleton, mem_block] at member ⊢
      omega

/-- A mask that is clear in every lane. -/
theorem clear_mask (r : Regs) (dst : Nat) :
    ∃ r', Run [.smov64 dst (.lit 0)] r r' ∧ (∀ lane, r'.mask dst lane = false) ∧ Keeps r r' [] [dst, dst + 1] := by
  refine ⟨_, run_single fun _ => rfl, fun lane => ?_, fun _ _ => rfl, fun index outside => ?_⟩
  · rw [mask_writeS64]
    exact BitVec.getLsbD_zero
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at outside
    exact sgpr_writeS64 _ _ _ _ outside.1 outside.2

/-- `X` or its negative modulo `2 ^ (32 k)`. -/
theorem negate_where (mask x temp carry k : Nat) (free : carry + 1 < execReg)
    (apartMask : mask + 1 < carry ∨ carry + 1 < mask) (apart : x + k ≤ temp ∨ temp + k ≤ x) (r : Regs) :
    ∃ r', Run (negateWhere mask x temp carry k) r r' ∧
      (∀ lane : Fin 64, r.exec[lane] = true → number r' lane x k =
        if r.mask mask lane then (2 ^ (32 * k) - number r lane x k) % 2 ^ (32 * k) else number r lane x k) ∧
      Keeps r r' ((List.range k).map (temp + ·) ++ (List.range k).map (x + ·)) [carry, carry + 1] := by
  obtain ⟨r₁, run₁, zero, keeps₁⟩ := clear_mask r carry
  obtain ⟨r₂, run₂, differ, keeps₂⟩ := carry_chain true carry free k temp none (some x) r₁ (by intro _ h; cases h)
    (by intro first h; cases h; omega)
  obtain ⟨r₃, run₃, chosen, keeps₃⟩ := choose_words mask k x x temp r₂ (by intro first h; cases h; omega)
    (by intro first h; cases h; omega)
  have e₁ : r₁.exec = r.exec := keeps₁.sameExec (by simp; omega)
  have e₂ : r₂.exec = r.exec := (keeps₂.sameExec (by simp; omega)).trans e₁
  refine ⟨r₃, (run₁.append run₂).append run₃, fun lane on => ?_, ((keeps₁.append keeps₂).append keeps₃).mono (by simp) (by simp)⟩
  have value := differ lane (by rw [e₁]; exact on)
  have old : number r₂ lane x k = number r lane x k := by
    rw [keeps₂.number lane x k fun index member => by have := (mem_block _ _ _).mp member; omega,
      keeps₁.number lane x k (by simp)]
  have start : number r₁ lane x k = number r lane x k := keeps₁.number lane x k (by simp)
  simp only [ite_true, operand, zero, Bool.toNat_false, start] at value
  rw [chosen lane (by rw [e₂]; exact on), old, keeps₂.sameMask mask (by simp; omega) (by simp; omega),
    keeps₁.sameMask mask (by simp; omega) (by simp; omega)]
  have small := number_lt r lane k x
  have small' := number_lt r₂ lane k temp
  cases r.mask mask lane with
  | false => rfl
  | true =>
    simp only [ite_true]
    rcases flag : r₂.mask carry lane with _ | _ <;> rw [flag] at value
    · simp only [Bool.toNat_false] at value
      rw [show number r lane x k = 0 by omega, Nat.sub_zero, Nat.mod_self]
      omega
    · simp only [Bool.toNat_true] at value
      by_cases none_ : number r lane x k = 0
      · omega
      · rw [Nat.mod_eq_of_lt (by omega)]
        omega

/-! ### One bit of the quotient -/

/-- With `m + 1` bits of the dividend `a` left, one turn gives the state with `m` bits left. -/
theorem divide_bit (K m a b N R N' R' T N'' : Nat) (high over below last : Bool) (inside : m < K) (small : a < 2 ^ K)
    (positive : 0 < b)
    (value : N = a % 2 ^ (m + 1) * 2 ^ (K - (m + 1)) + a / 2 ^ (m + 1) / b) (rest : R = a / 2 ^ (m + 1) % b)
    (bounds : N' < 2 ^ K ∧ R' < 2 ^ K ∧ T < 2 ^ K ∧ N'' < 2 ^ K ∧ b < 2 ^ K)
    (shiftN : N' + 2 ^ K * high.toNat = N + N) (shiftR : R' + 2 ^ K * over.toNat = R + R + high.toNat)
    (difference : T + b = R' + 2 ^ K * below.toNat)
    (count : N'' + 2 ^ K * last.toNat = N' + (!(below && !over)).toNat) :
    N'' = a % 2 ^ m * 2 ^ (K - m) + a / 2 ^ m / b ∧ (if below && !over then R' else T) = a / 2 ^ m % b := by
  obtain ⟨j, rfl⟩ : ∃ j, K = m + 1 + j := ⟨K - (m + 1), by omega⟩
  rw [show m + 1 + j - (m + 1) = j by omega] at value
  rw [show m + 1 + j - m = j + 1 by omega]
  set P := 2 ^ m with hP
  set J := 2 ^ j with hJ
  have positiveP : 0 < P := by positivity
  have positiveJ : 0 < J := by positivity
  have whole : 2 ^ (m + 1 + j) = 2 * P * J := by rw [pow_add, pow_succ]; ring
  have twoP : 2 ^ (m + 1) = 2 * P := by rw [pow_succ]; ring
  have twoJ : 2 ^ (j + 1) = 2 * J := by rw [pow_succ]; ring
  rw [whole] at small bounds shiftN shiftR difference count
  rw [twoP] at value rest
  rw [twoJ]
  -- the bit that moves, and the bits above it
  set h := a / (2 * P) with hh
  set c := a / P % 2 with hc
  have split : a / P = 2 * h + c := by
    rw [hh, hc, Nat.mul_comm 2 P, ← Nat.div_div_eq_div_mul]
    omega
  have low : a % (2 * P) = P * c + a % P := by
    rw [hc, Nat.mul_comm 2 P, Nat.mod_mul]
    ring
  have lowSmall : a % P < P := Nat.mod_lt _ positiveP
  have bitSmall : c < 2 := Nat.mod_lt _ (by decide)
  have headSmall : h < J := by
    rw [hh, Nat.div_lt_iff_lt_mul (by omega)]
    calc a < 2 * P * J := small
      _ = J * (2 * P) := by ring
  have quotient : h / b ≤ h := Nat.div_le_self _ _
  have restSmall : h % b < b := Nat.mod_lt _ positive
  have parts : b * (h / b) + h % b = h := Nat.div_add_mod h b
  set q := h / b with hq
  set u := h % b with hu
  set l := a % P with hl
  -- the low part of twice the value fits
  have fits : l * (2 * J) + (2 * q + 1) < 2 * P * J := by nlinarith
  have twice : N + N = 2 * P * J * c + (l * (2 * J) + 2 * q) := by rw [value, low]; ring
  have moved : high.toNat = c ∧ N' = l * (2 * J) + 2 * q := by
    have one := Bool.toNat_le high
    have : high.toNat = 0 ∨ high.toNat = 1 := by omega
    have : c = 0 ∨ c = 1 := by omega
    rcases ‹high.toNat = 0 ∨ _› with e | e <;> rcases ‹c = 0 ∨ _› with e' | e' <;> rw [e] at shiftN ⊢ <;>
      rw [e'] at twice ⊢ <;> omega
  obtain ⟨moved, value'⟩ := moved
  rw [moved] at shiftR
  rw [split]
  have divide : ∀ d rest', 2 * h + c = b * d + rest' → rest' < b → (2 * h + c) / b = d ∧ (2 * h + c) % b = rest' := by
    intro d rest' same less
    rw [same]
    exact ⟨by rw [Nat.mul_add_div positive, Nat.div_eq_of_lt less, Nat.add_zero],
      by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt less]⟩
  have doubled : 2 * h + c = b * (2 * q) + (2 * u + c) := by rw [← parts]; ring
  by_cases fitsIn : b ≤ 2 * u + c
  · -- the divisor fits
    obtain ⟨d, r⟩ := divide (2 * q + 1) (2 * u + c - b) (by rw [doubled, Nat.mul_add]; omega) (by omega)
    have keep : (below && !over) = false := by
      cases below <;> cases over <;> first | rfl | (simp only [Bool.toNat_false, Bool.toNat_true] at shiftR difference; omega)
    rw [keep] at count ⊢
    simp only [Bool.not_false, Bool.toNat_true, Bool.false_eq_true, ite_false] at count ⊢
    have none_ : last.toNat = 0 := by
      cases last <;> simp only [Bool.toNat_false, Bool.toNat_true] at count ⊢
      omega
    rw [none_] at count
    rw [d, r]
    refine ⟨by omega, ?_⟩
    cases below <;> cases over <;> simp only [Bool.toNat_false, Bool.toNat_true] at shiftR difference <;> omega
  · obtain ⟨d, r⟩ := divide (2 * q) (2 * u + c) doubled (by omega)
    have keep : (below && !over) = true := by
      cases below <;> cases over <;> first | rfl | (simp only [Bool.toNat_false, Bool.toNat_true] at shiftR difference; omega)
    rw [keep] at count ⊢
    simp only [Bool.not_true, Bool.toNat_false, ite_true] at count ⊢
    have none_ : last.toNat = 0 := by
      cases last <;> simp only [Bool.toNat_false, Bool.toNat_true] at count ⊢
      omega
    rw [none_] at count
    rw [d, r]
    refine ⟨by omega, ?_⟩
    cases below <;> cases over <;> simp only [Bool.toNat_false, Bool.toNat_true] at shiftR difference <;> omega

/-! ### The loop -/

section Loop

variable (t : DivideRegs) (r₀ : Regs) (a b : Fin 64 → Nat) (signA signB : Fin 64 → Bool)

/-- The magnitudes `a` and `b` with `m` turns left. -/
structure Dividing (m : Nat) (r : Regs) : Prop where
  turns : r.sgpr t.turns = BitVec.ofNat 32 m
  small : ∀ lane, a lane < 2 ^ (32 * t.k)
  divisor : ∀ lane : Fin 64, r₀.exec[lane] = true → number r lane t.divisor t.k = b lane
  value : ∀ lane : Fin 64, r₀.exec[lane] = true → 0 < b lane →
    number r lane t.value t.k = a lane % 2 ^ m * 2 ^ (32 * t.k - m) + a lane / 2 ^ m / b lane
  rest : ∀ lane : Fin 64, r₀.exec[lane] = true → 0 < b lane → number r lane t.rest t.k = a lane / 2 ^ m % b lane
  negativeA : ∀ lane : Fin 64, r₀.exec[lane] = true → r.mask t.signA lane = signA lane
  negativeB : ∀ lane : Fin 64, r₀.exec[lane] = true → r.mask t.signB lane = signB lane
  keeps : Keeps r₀ r t.vregs t.sregs

/-- One 64-bit scalar operation on lane masks. -/
theorem mask_step (op : SOp64) (r : Regs) (dst x y : Nat) :
    ∃ r', Run [.sop64 op dst (.reg x) (.reg y)] r r' ∧
      (∀ lane : Fin 64, r'.mask dst lane = maskOp op (r.mask x lane) (r.mask y lane)) ∧
      Keeps r r' [] [dst, dst + 1] := by
  refine ⟨_, run_single fun _ => rfl, fun lane => ?_, fun _ _ => rfl, fun index outside => ?_⟩
  · rw [setAll_append]
    change Regs.mask (r.setAll (writeS64 dst (op.eval (r.pair x) (r.pair y)))) dst lane = _
    rw [mask_writeS64]
    cases op <;> simp [SOp64.eval, maskOp, Regs.mask, Ops.sXorB64]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at outside
    rw [setAll_append]
    exact sgpr_writeS64 _ _ _ _ outside.1 outside.2

/-- Count a turn. `SCC` is set while turns are left. -/
theorem count_turn (r : Regs) (s m : Nat) (small : m + 1 < 2 ^ 32) (turns : r.sgpr s = BitVec.ofNat 32 (m + 1)) :
    ∃ r', Run [.sop2 .subI32 s (.reg s) (.lit 1), .scmp .lgU32 (.reg s) (.lit 0)] r r' ∧
      r'.sgpr s = BitVec.ofNat 32 m ∧ (r'.scc = true ↔ m ≠ 0) ∧ Keeps r r' [] [s] := by
  have less : BitVec.ofNat 32 (m + 1) - 1 = BitVec.ofNat 32 m := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, show (1 : Word).toNat = 1 from rfl]
    omega
  refine ⟨_, .cons (fun _ => rfl) (.cons (fun _ => rfl) (.nil _)), ?_, ?_, fun _ _ => rfl, fun index outside => ?_⟩
  · simpa [Regs.ssrc, SOp2.eval, turns] using less
  · simp only [setAll_cons, setAll_nil, scc_set_scc, SCmp.eval, Regs.ssrc, SOp2.eval, turns, less, sgpr_set_scc,
      sgpr_set_s, ite_true, bne_iff_ne, ne_eq]
    rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rfl
  · have away : index ≠ s := by simpa using outside
    simp [away]

variable {t r₀ a b signA signB}

/-- Membership of the named registers, as inequalities. -/
local macro "registers" : tactic => `(tactic|
  (simp only [List.nil_append, List.append_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or,
    mem_block, DivideRegs.vregs, DivideRegs.sregs, DivideRegs.value, DivideRegs.rest, DivideRegs.divisor,
    DivideRegs.difference, DivideRegs.carry, DivideRegs.borrow, DivideRegs.signA, DivideRegs.signB,
    DivideRegs.turns]; omega))

theorem divide_turn (free : t.s + 10 ≤ execReg) (few : t.k ≤ 4) {m : Nat} (inside : m < 32 * t.k) {r : Regs}
    (dividing : Dividing t r₀ a b signA signB (m + 1) r) :
    ∃ r', Run t.turn r r' ∧ Dividing t r₀ a b signA signB m r' ∧ (r'.scc = true ↔ m ≠ 0) := by
  have room : execReg = 126 := rfl
  obtain ⟨r₁, run₁, zero₁, keeps₁⟩ := clear_mask r t.carry
  obtain ⟨r₂, run₂, twice, keeps₂⟩ := carry_chain false t.carry (by simp only [DivideRegs.carry]; omega) t.k t.value
    (some t.value) (some t.value) r₁ (by intro _ h; cases h; exact .inl rfl) (by intro _ h; cases h; exact .inl rfl)
  obtain ⟨r₃, run₃, shifted, keeps₃⟩ := carry_chain false t.carry (by simp only [DivideRegs.carry]; omega) t.k t.rest
    (some t.rest) (some t.rest) r₂ (by intro _ h; cases h; exact .inl rfl) (by intro _ h; cases h; exact .inl rfl)
  obtain ⟨r₄, run₄, zero₄, keeps₄⟩ := clear_mask r₃ t.borrow
  obtain ⟨r₅, run₅, differ, keeps₅⟩ := carry_chain true t.borrow (by simp only [DivideRegs.borrow]; omega) t.k
    t.difference (some t.rest) (some t.divisor) r₄
    (by intro _ h; cases h; simp only [DivideRegs.rest, DivideRegs.difference]; omega)
    (by intro _ h; cases h; simp only [DivideRegs.divisor, DivideRegs.difference]; omega)
  obtain ⟨r₆, run₆, keep, keeps₆⟩ := mask_step .andn2 r₅ t.borrow t.borrow t.carry
  obtain ⟨r₇, run₇, take, keeps₇⟩ := mask_step .andn2 r₆ t.carry execReg t.borrow
  obtain ⟨r₈, run₈, chosen, keeps₈⟩ := choose_words t.borrow t.k t.rest t.difference t.rest r₇
    (by intro _ h; cases h; simp only [DivideRegs.rest, DivideRegs.difference]; omega)
    (by intro _ h; cases h; exact .inl rfl)
  obtain ⟨r₉, run₉, counted, keeps₉⟩ := carry_chain false t.carry (by simp only [DivideRegs.carry]; omega) t.k t.value
    (some t.value) none r₈ (by intro _ h; cases h; exact .inl rfl) (by intro _ h; cases h)
  have turns : r₉.sgpr t.turns = BitVec.ofNat 32 (m + 1) := by
    rw [← dividing.turns]
    refine ((((((((keeps₁.append keeps₂).append keeps₃).append keeps₄).append keeps₅).append keeps₆).append
      keeps₇).append keeps₈).append keeps₉).2 _ ?_
    simp only [List.append_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      DivideRegs.turns, DivideRegs.carry, DivideRegs.borrow]
    omega
  obtain ⟨r', run', turns', scc, keeps'⟩ := count_turn r₉ t.turns m (by omega) turns
  have e₁ : r₁.exec = r.exec := keeps₁.sameExec (by registers)
  have e₂ : r₂.exec = r.exec := (keeps₂.sameExec (by registers)).trans e₁
  have e₃ : r₃.exec = r.exec := (keeps₃.sameExec (by registers)).trans e₂
  have e₄ : r₄.exec = r.exec := (keeps₄.sameExec (by registers)).trans e₃
  have e₅ : r₅.exec = r.exec := (keeps₅.sameExec (by registers)).trans e₄
  have e₆ : r₆.exec = r.exec := (keeps₆.sameExec (by registers)).trans e₅
  have e₇ : r₇.exec = r.exec := (keeps₇.sameExec (by registers)).trans e₆
  have e₈ : r₈.exec = r.exec := (keeps₈.sameExec (by simp)).trans e₇
  have e₀ : r.exec = r₀.exec := dividing.keeps.sameExec (by simp only [DivideRegs.sregs, mem_block]; omega)
  -- what each step leaves alone
  have away : ∀ {q q' : Regs} {first : Nat} {sregs : List Nat}, Keeps q q' ((List.range t.k).map (first + ·)) sregs →
      ∀ (lane : Fin 64) (x : Nat), first + t.k ≤ x ∨ x + t.k ≤ first → number q' lane x t.k = number q lane x t.k :=
    fun keeps lane x apart => keeps.number lane x t.k fun index member => by
      have := (mem_block _ _ _).mp member
      omega
  have same : ∀ {q q' : Regs} {sregs : List Nat}, Keeps q q' [] sregs →
      ∀ (lane : Fin 64) (x : Nat), number q' lane x t.k = number q lane x t.k :=
    fun keeps lane x => keeps.number lane x t.k (by simp)
  have all : Keeps r r' t.vregs [t.carry, t.carry + 1, t.borrow, t.borrow + 1, t.turns] := by
    refine ((((((((((keeps₁.append keeps₂).append keeps₃).append keeps₄).append keeps₅).append keeps₆).append
      keeps₇).append keeps₈).append keeps₉).append keeps')).mono ?_ ?_ <;> intro index member <;>
      simp only [List.nil_append, List.append_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_block,
        DivideRegs.vregs, DivideRegs.value, DivideRegs.rest, DivideRegs.difference] at member ⊢ <;> omega
  have divisor : ∀ lane, number r' lane t.divisor t.k = number r lane t.divisor t.k := fun lane => by
    rw [same keeps', away keeps₉ _ _ (by simp only [DivideRegs.value, DivideRegs.divisor]; omega),
      away keeps₈ _ _ (by simp only [DivideRegs.rest, DivideRegs.divisor]; omega), same keeps₇, same keeps₆,
      away keeps₅ _ _ (by simp only [DivideRegs.difference, DivideRegs.divisor]; omega), same keeps₄,
      away keeps₃ _ _ (by simp only [DivideRegs.rest, DivideRegs.divisor]; omega),
      away keeps₂ _ _ (by simp only [DivideRegs.value, DivideRegs.divisor]; omega), same keeps₁]
  have results : ∀ lane : Fin 64, r₀.exec[lane] = true → 0 < b lane →
      number r' lane t.value t.k = a lane % 2 ^ m * 2 ^ (32 * t.k - m) + a lane / 2 ^ m / b lane ∧
        number r' lane t.rest t.k = a lane / 2 ^ m % b lane := by
    intro lane on₀ positive
    have on : r.exec[lane] = true := by rw [e₀]; exact on₀
    have h₂ := twice lane (by rw [e₁]; exact on)
    have h₃ := shifted lane (by rw [e₂]; exact on)
    have h₅ := differ lane (by rw [e₄]; exact on)
    have h₈ := chosen lane (by rw [e₇]; exact on)
    have h₉ := counted lane (by rw [e₈]; exact on)
    simp only [Bool.false_eq_true, ite_false, ite_true, operand, zero₁, zero₄, Bool.toNat_false, Nat.add_zero] at h₂ h₃ h₅ h₉
    rw [same keeps₁] at h₂
    rw [away keeps₂ _ _ (by simp only [DivideRegs.value, DivideRegs.rest]; omega), same keeps₁] at h₃
    rw [same keeps₄, same keeps₄, away keeps₃ _ t.divisor (by simp only [DivideRegs.rest, DivideRegs.divisor]; omega),
      away keeps₂ _ t.divisor (by simp only [DivideRegs.value, DivideRegs.divisor]; omega), same keeps₁,
      dividing.divisor lane on₀] at h₅
    have flag : r₅.mask t.carry lane = r₃.mask t.carry lane := by
      rw [keeps₅.sameMask _ (by simp only [DivideRegs.carry, DivideRegs.borrow, List.mem_cons, List.not_mem_nil, or_false]; omega) (by simp only [DivideRegs.carry, DivideRegs.borrow, List.mem_cons, List.not_mem_nil, or_false]; omega),
        keeps₄.sameMask _ (by simp only [DivideRegs.carry, DivideRegs.borrow, List.mem_cons, List.not_mem_nil, or_false]; omega) (by simp only [DivideRegs.carry, DivideRegs.borrow, List.mem_cons, List.not_mem_nil, or_false]; omega)]
    have kept₆ : r₆.mask t.borrow lane = (r₅.mask t.borrow lane && !r₃.mask t.carry lane) := by
      rw [keep, flag]; rfl
    have kept₇ : r₇.mask t.borrow lane = r₆.mask t.borrow lane :=
      keeps₇.sameMask _ (by simp only [DivideRegs.carry, DivideRegs.borrow, List.mem_cons, List.not_mem_nil, or_false]; omega) (by simp only [DivideRegs.carry, DivideRegs.borrow, List.mem_cons, List.not_mem_nil, or_false]; omega) lane
    have taken : r₈.mask t.carry lane = !r₆.mask t.borrow lane := by
      rw [keeps₈.sameMask _ (by simp) (by simp), take, ← exec_mask, e₆, on]
      simp [maskOp]
    rw [same keeps₇, same keeps₇, same keeps₆, same keeps₆, away keeps₅ _ t.rest (by
      simp only [DivideRegs.rest, DivideRegs.difference]; omega), same keeps₄, kept₇, kept₆] at h₈
    rw [away keeps₈ _ _ (by simp only [DivideRegs.value, DivideRegs.rest]; omega), same keeps₇, same keeps₆,
      away keeps₅ _ _ (by simp only [DivideRegs.value, DivideRegs.difference]; omega), same keeps₄,
      away keeps₃ _ _ (by simp only [DivideRegs.value, DivideRegs.rest]; omega), taken, kept₆] at h₉
    have bitN := divide_bit (32 * t.k) m (a lane) (b lane) _ _ _ _ _ _ _ _ _ _ inside (dividing.small lane) positive
      (dividing.value lane on₀ positive) (dividing.rest lane on₀ positive)
      ⟨number_lt .., number_lt .., number_lt .., number_lt .., by
        rw [← dividing.divisor lane on₀]; exact number_lt ..⟩ h₂ h₃ h₅ h₉
    rw [same keeps', same keeps', away keeps₉ _ t.rest (by simp only [DivideRegs.value, DivideRegs.rest]; omega), h₈]
    exact bitN
  refine ⟨r', by simpa [DivideRegs.turn] using ((((((((run₁.append run₂).append run₃).append run₄).append run₅).append
    run₆).append run₇).append run₈).append run₉).append run', ⟨turns', dividing.small, fun lane on => ?_,
    fun lane on positive => (results lane on positive).1, fun lane on positive => (results lane on positive).2,
    fun lane on => ?_, fun lane on => ?_, ?_⟩, scc⟩
  · rw [divisor]
    exact dividing.divisor lane on
  · rw [← dividing.negativeA lane on]
    refine all.sameMask _ ?_ ?_ lane <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false, DivideRegs.signA, DivideRegs.carry, DivideRegs.borrow,
        DivideRegs.turns] <;> omega
  · rw [← dividing.negativeB lane on]
    refine all.sameMask _ ?_ ?_ lane <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false, DivideRegs.signB, DivideRegs.carry, DivideRegs.borrow,
        DivideRegs.turns] <;> omega
  · refine (dividing.keeps.append all).mono (by simp) fun index member => ?_
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, DivideRegs.sregs, mem_block, DivideRegs.carry,
      DivideRegs.borrow, DivideRegs.turns] at member ⊢
    omega

/-! ### Before and after the loop -/

/-- A narrow value extended to a word. -/
theorem narrow_reading (signed : Bool) (bits : Nat) (small : bits = 8 ∨ bits = 16) (word : Word) :
    readBits signed 32 ((if signed then VOp3.bfeI32 else .bfeU32).eval word 0 (BitVec.ofNat 32 bits)).toNat =
      readBits signed bits word.toNat := by
  have bound := word.isLt
  cases signed
  · have value : (Ops.bfeU32 word 0 (BitVec.ofNat 32 bits)).toNat = word.toNat % 2 ^ bits := by
      have mask : ((1 : Word) <<< ((BitVec.ofNat 32 bits).toNat % 32)) - 1 = BitVec.ofNat 32 (2 ^ bits - 1) := by
        rcases small with rfl | rfl <;> rfl
      rw [Ops.bfeU32, mask, BitVec.toNat_and, show (0 : Word).toNat % 32 = 0 from rfl, BitVec.ushiftRight_zero,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rcases small with rfl | rfl <;> decide)]
      exact Nat.and_two_pow_sub_one_eq_mod _ _
    simp only [readBits, Bool.false_eq_true, ite_false, false_and]
    change (((Ops.bfeU32 word 0 (BitVec.ofNat 32 bits)).toNat % 2 ^ 32 : Nat) : Int) = _
    rw [value, Nat.mod_eq_of_lt (by omega)]
  · set shift := 32 - bits with hs
    have amount : (BitVec.ofNat 32 bits).toNat % 32 = bits := by rcases small with rfl | rfl <;> rfl
    have eval : (VOp3.bfeI32.eval word 0 (BitVec.ofNat 32 bits)) = (word <<< shift).sshiftRight shift := by
      change bfeI32 word 0 _ = _
      simp only [bfeI32, amount, show (0 : Word).toNat % 32 = 0 from rfl, BitVec.sshiftRight_zero]
      rw [ite_eq_right (by omega)]
    have shifted : (word <<< shift).toNat = word.toNat % 2 ^ bits * 2 ^ shift := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      rcases small with rfl | rfl <;> simp only [hs] <;> omega
    have whole : ∀ x : Word, readBits true 32 x.toNat = x.toInt := fun x => by
      have := x.isLt
      simp only [readBits, true_and, toInt_cases]
      split_ifs <;> omega
    simp only [ite_true]
    rw [whole, eval, BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow, toInt_cases, shifted]
    simp only [readBits, true_and]
    rcases small with rfl | rfl <;> simp only [hs] <;> split_ifs <;> omega

/-- A value of type `bits` as a whole number of words. -/
theorem extend_words (t : DivideRegs) (signed : Bool) (bits x : Nat)
    (width : (bits, t.k) ∈ [(8, 1), (16, 1), (32, 1), (64, 2), (128, 4)]) (r : Regs) :
    ∃ r', Run (DivideRegs.extend signed bits x) r r' ∧
      (∀ lane : Fin 64, r.exec[lane] = true →
        readBits signed (32 * t.k) (number r' lane x t.k) = readBits signed bits (number r lane x t.k)) ∧
      Keeps r r' ((List.range t.k).map (x + ·)) [] := by
  by_cases narrow : bits < 32
  · obtain ⟨one, small⟩ : t.k = 1 ∧ (bits = 8 ∨ bits = 16) := by
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at width
      omega
    obtain ⟨r', run, value, keeps⟩ := vector_step (r := r)
      (instr := .vop3 (if signed then .bfeI32 else .bfeU32) x (.vgpr x) (.scalar (.lit 0))
        (.scalar (.lit (BitVec.ofNat 32 bits))))
      (value := fun lane => (if signed then VOp3.bfeI32 else .bfeU32).eval (r.vgpr x)[lane] 0 (BitVec.ofNat 32 bits))
      fun _ => rfl
    refine ⟨r', by simpa only [DivideRegs.extend, narrow, ite_true] using run, fun lane on => ?_, by simpa [one] using keeps⟩
    rw [one, number, number, number, number, value.active lane on]
    exact narrow_reading signed bits small (r.vgpr x)[lane]
  · refine ⟨r, by simpa only [DivideRegs.extend, narrow, ite_false] using Run.nil r, fun lane _ => ?_, fun _ _ => rfl,
      fun _ _ => rfl⟩
    have : bits = 32 * t.k := by
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at width
      omega
    rw [this]

/-- The sign bit of the top word. -/
theorem sign_of_top (r : Regs) (lane : Fin 64) (signed : Bool) (x k : Nat) (some_ : 0 < k) :
    (if signed then VCmp.i32 .lt else .u32 .lt).eval (r.vgpr (x + (k - 1)))[lane] 0 =
      decide (readBits signed (32 * k) (number r lane x k) < 0) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have small := number_lt r lane (j + 1) x
  have low := number_lt r lane j x
  have compared := compare_reading signed .lt (r.vgpr (x + j))[lane] 0
  rw [compareFor] at compared
  rw [readBits, Nat.mod_eq_of_lt small, Nat.add_sub_cancel, compared]
  rw [number_top] at small ⊢
  have word := (r.vgpr (x + j))[lane].isLt
  generalize (r.vgpr (x + j))[lane] = top at *
  generalize number r lane x j = rest at *
  have half : 2 ^ (32 * (j + 1) - 1) = 2 ^ (32 * j) * 2 ^ 31 := by rw [← pow_add]; congr 1
  have whole : 2 ^ (32 * (j + 1)) = 2 ^ (32 * j) * 2 ^ 32 := by rw [← pow_add]; congr 1
  have zero : reading signed 0 = 0 := by cases signed <;> rfl
  have cast : ((2 ^ (32 * (j + 1)) : Nat) : Int) = 2 ^ (32 * (j + 1)) := by push_cast; rfl
  rw [compareValue, zero]
  refine decide_eq_decide.mpr ?_
  cases signed
  · simp only [reading, Bool.false_eq_true, ite_false, false_and]
    omega
  · simp only [reading, ite_true, true_and, toInt_cases]
    rw [half]
    rw [← cast]
    constructor
    · intro negative
      have large : 2 ^ 31 ≤ top.toNat := by split_ifs at negative <;> omega
      rw [ite_eq_left (by nlinarith)]
      omega
    · intro negative
      have large : 2 ^ 31 ≤ top.toNat := by
        by_contra less
        rw [ite_eq_right (by nlinarith)] at negative
        omega
      split_ifs
      omega

/-- The magnitude of a value, from its sign. -/
theorem magnitude (signed : Bool) (K value : Nat) (some_ : 0 < K) (small : value < 2 ^ K) :
    (if decide (readBits signed K value < 0) = true then (2 ^ K - value) % 2 ^ K else value) =
      (readBits signed K value).natAbs := by
  have double : 2 ^ K = 2 * 2 ^ (K - 1) := by rw [← pow_succ']; congr 1; omega
  have positive : 0 < 2 ^ (K - 1) := by positivity
  simp only [readBits, Nat.mod_eq_of_lt small]
  by_cases negative : signed = true ∧ 2 ^ (K - 1) ≤ value
  · have cast : ((2 ^ K : Nat) : Int) = 2 ^ K := by push_cast; rfl
    simp only [ite_eq_left negative, decide_eq_true_eq]
    have below : (value : Int) - 2 ^ K < 0 := by omega
    rw [ite_eq_left below, Nat.mod_eq_of_lt (by omega)]
    omega
  · simp only [ite_eq_right negative, decide_eq_true_eq]
    rw [ite_eq_right (by omega)]
    omega

theorem sourceNumber_zeros (r : Regs) (lane : Fin 64) (k : Nat) :
    sourceNumber r lane (List.replicate k (.scalar (.lit 0))) = 0 := by
  induction k with
  | zero => rfl
  | succ k step => rw [List.replicate_succ, sourceNumber, step]; rfl

theorem sourceNumber_registers (r : Regs) (lane : Fin 64) (k : Nat) : ∀ first : Nat,
    sourceNumber r lane ((List.range k).map fun j => .vgpr (first + j)) = number r lane first k := by
  induction k with
  | zero => exact fun _ => rfl
  | succ k step =>
    intro first
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, sourceNumber, number, ← step (first + 1)]
    congr 3
    refine List.map_congr_left fun j _ => ?_
    simp only [Function.comp, Nat.succ_eq_add_one, show first + (j + 1) = first + 1 + j by omega]

theorem Keeps.sourceNumber {r r' : Regs} {vregs sregs : List Nat} (keeps : Keeps r r' vregs sregs) (lane : Fin 64)
    (list : List VSrc) (vector : ∀ index : Nat, VSrc.vgpr index ∈ list → index ∉ vregs)
    (scalar : ∀ index : Nat, VSrc.scalar (.reg index) ∈ list → index ∉ sregs) :
    sourceNumber r' lane list = AMDGPU.Lowering.Rows.sourceNumber r lane list := by
  induction list with
  | nil => rfl
  | cons first list step =>
    rw [AMDGPU.Lowering.Rows.sourceNumber, AMDGPU.Lowering.Rows.sourceNumber,
      step (fun index member => vector index (List.mem_cons_of_mem _ member))
        (fun index member => scalar index (List.mem_cons_of_mem _ member)),
      keeps.sameSource first (fun index same => vector index (same ▸ List.mem_cons_self))
        (fun index same => scalar index (same ▸ List.mem_cons_self)) lane]

/-- The code before the loop leaves the magnitudes and the signs of the operands. -/
theorem divide_start (t : DivideRegs) (free : t.s + 10 ≤ execReg) (signed : Bool) (bits : Nat) (a b : List VSrc)
    (width : (bits, t.k) ∈ [(8, 1), (16, 1), (32, 1), (64, 2), (128, 4)]) (lengthA : a.length = t.k)
    (lengthB : b.length = t.k) (vector : ∀ index : Nat, VSrc.vgpr index ∈ a ++ b → index ∉ t.vregs) (r₀ : Regs) :
    let x (lane : Fin 64) := readBits signed bits (sourceNumber r₀ lane a)
    let y (lane : Fin 64) := readBits signed bits (sourceNumber r₀ lane b)
    ∃ r, Run (t.start signed bits a b) r₀ r ∧
      Dividing t r₀ (fun lane => if r₀.exec[lane] then (x lane).natAbs else 0) (fun lane => (y lane).natAbs)
        (fun lane => decide (x lane < 0)) (fun lane => decide (y lane < 0)) (32 * t.k) r := by
  intro x y
  have room : execReg = 126 := rfl
  have positive : 0 < t.k := by
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at width
    omega
  have few : t.k ≤ 4 := by
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at width
    omega
  have outside : ∀ index : Nat, VSrc.vgpr index ∈ a ++ b → index < t.v ∨ t.v + 4 * t.k ≤ index := fun index member => by
    have := vector index member
    rw [DivideRegs.vregs, mem_block] at this
    omega
  obtain ⟨r₁, run₁, copiedA, -, keeps₁⟩ := copy_words a t.value r₀ fun index member => by
    have := outside index (List.mem_append_left _ member)
    simp only [DivideRegs.value]; omega
  obtain ⟨r₂, run₂, copiedB, -, keeps₂⟩ := copy_words b t.divisor r₁ fun index member => by
    have := outside index (List.mem_append_right _ member)
    simp only [DivideRegs.divisor]; omega
  obtain ⟨r₃, run₃, zeros, -, keeps₃⟩ := copy_words (List.replicate t.k (.scalar (.lit 0))) t.rest r₂ fun index member => by
    simp at member
  obtain ⟨r₄, run₄, extendedA, keeps₄⟩ := extend_words t signed bits t.value width r₃
  obtain ⟨r₅, run₅, extendedB, keeps₅⟩ := extend_words t signed bits t.divisor width r₄
  obtain ⟨r₆, run₆, signA, keeps₆⟩ := compare_lanes (if signed then .i32 .lt else .u32 .lt) r₅ t.signA
    (.vgpr (t.value + (t.k - 1))) (.scalar (.lit 0))
  obtain ⟨r₇, run₇, signB, keeps₇⟩ := compare_lanes (if signed then .i32 .lt else .u32 .lt) r₆ t.signB
    (.vgpr (t.divisor + (t.k - 1))) (.scalar (.lit 0))
  obtain ⟨r₈, run₈, valueA, keeps₈⟩ := negate_where t.signA t.value t.difference t.carry t.k (by registers) (by registers)
    (by registers) r₇
  obtain ⟨r₉, run₉, valueB, keeps₉⟩ := negate_where t.signB t.divisor t.difference t.carry t.k (by registers) (by registers)
    (by registers) r₈
  rw [lengthA] at copiedA keeps₁
  rw [lengthB] at copiedB keeps₂
  rw [List.length_replicate] at zeros keeps₃
  obtain ⟨r, run, turns, keeps⟩ : ∃ r, Run [.smov t.turns (.lit (BitVec.ofNat 32 (32 * t.k)))] r₉ r ∧
      r.sgpr t.turns = BitVec.ofNat 32 (32 * t.k) ∧ Keeps r₉ r [] [t.turns] :=
    ⟨_, run_single fun _ => rfl, by simp [Regs.ssrc], fun _ _ => rfl, fun index away => by
      have : index ≠ t.turns := by simpa using away
      simp [this]⟩
  have e₁ : r₁.exec = r₀.exec := keeps₁.sameExec (by simp)
  have e₂ : r₂.exec = r₀.exec := (keeps₂.sameExec (by simp)).trans e₁
  have e₃ : r₃.exec = r₀.exec := (keeps₃.sameExec (by simp)).trans e₂
  have e₄ : r₄.exec = r₀.exec := (keeps₄.sameExec (by simp)).trans e₃
  have e₅ : r₅.exec = r₀.exec := (keeps₅.sameExec (by simp)).trans e₄
  have e₆ : r₆.exec = r₀.exec := (keeps₆.sameExec (by registers)).trans e₅
  have e₇ : r₇.exec = r₀.exec := (keeps₇.sameExec (by registers)).trans e₆
  have e₈ : r₈.exec = r₀.exec := (keeps₈.sameExec (by registers)).trans e₇
  have small := fun (q : Regs) (lane : Fin 64) (first : Nat) => number_lt q lane t.k first
  have wide : 0 < 32 * t.k := by omega
  -- the operands as whole words
  have readA : ∀ lane : Fin 64, r₀.exec[lane] = true →
      readBits signed (32 * t.k) (number r₅ lane t.value t.k) = x lane := fun lane on => by
    rw [keeps₅.number lane _ _ (by registers), extendedA lane (by rw [e₃]; exact on), keeps₃.number lane _ _ (by registers),
      keeps₂.number lane _ _ (by registers), copiedA lane on]
  have readB : ∀ lane : Fin 64, r₀.exec[lane] = true →
      readBits signed (32 * t.k) (number r₅ lane t.divisor t.k) = y lane := fun lane on => by
    rw [extendedB lane (by rw [e₄]; exact on), keeps₄.number lane _ _ (by registers), keeps₃.number lane _ _ (by registers),
      copiedB lane (by rw [e₁]; exact on), keeps₁.sourceNumber lane b (fun index member => by
        have := outside index (List.mem_append_right _ member)
        registers) (fun _ _ => List.not_mem_nil)]
  have negativeA : ∀ lane : Fin 64, r₀.exec[lane] = true → r₆.mask t.signA lane = decide (x lane < 0) := fun lane on => by
    have top := sign_of_top r₅ lane signed t.value t.k positive
    rw [readA lane on] at top
    rw [signA lane, e₅, on, Bool.true_and]
    exact top
  have negativeB : ∀ lane : Fin 64, r₀.exec[lane] = true → r₇.mask t.signB lane = decide (y lane < 0) := fun lane on => by
    have top := sign_of_top r₆ lane signed t.divisor t.k positive
    rw [keeps₆.number lane _ _ (by simp), readB lane on] at top
    rw [signB lane, e₆, on, Bool.true_and]
    exact top
  have magnitudeA : ∀ lane : Fin 64, r₀.exec[lane] = true → number r lane t.value t.k = (x lane).natAbs := fun lane on => by
    rw [keeps.number lane _ _ (by simp), keeps₉.number lane _ _ (by registers), valueA lane (by rw [e₇]; exact on),
      keeps₇.sameMask _ (by registers) (by registers), negativeA lane on, keeps₇.number lane _ _ (by simp),
      keeps₆.number lane _ _ (by simp), ← readA lane on]
    exact magnitude signed _ _ wide (small _ _ _)
  have magnitudeB : ∀ lane : Fin 64, r₀.exec[lane] = true → number r lane t.divisor t.k = (y lane).natAbs := fun lane on => by
    rw [keeps.number lane _ _ (by simp), valueB lane (by rw [e₈]; exact on),
      keeps₈.sameMask _ (by registers) (by registers), negativeB lane on, keeps₈.number lane _ _ (by registers),
      keeps₇.number lane _ _ (by simp), keeps₆.number lane _ _ (by simp), ← readB lane on]
    exact magnitude signed _ _ wide (small _ _ _)
  have restZero : ∀ lane : Fin 64, r₀.exec[lane] = true → number r lane t.rest t.k = 0 := fun lane on => by
    rw [keeps.number lane _ _ (by simp), keeps₉.number lane _ _ (by registers), keeps₈.number lane _ _ (by registers),
      keeps₇.number lane _ _ (by simp), keeps₆.number lane _ _ (by simp), keeps₅.number lane _ _ (by registers),
      keeps₄.number lane _ _ (by registers), zeros lane (by rw [e₂]; exact on), sourceNumber_zeros]
  have bounded : ∀ lane : Fin 64, (if r₀.exec[lane] then (x lane).natAbs else 0) < 2 ^ (32 * t.k) := fun lane => by
    cases on : r₀.exec[lane] with
    | false => exact Nat.two_pow_pos _
    | true =>
      rw [ite_eq_left rfl, ← magnitudeA lane on]
      exact small _ _ _
  refine ⟨r, by simpa [DivideRegs.start] using (((((((((run₁.append run₂).append run₃).append run₄).append run₅).append
    run₆).append run₇).append run₈).append run₉).append run), ⟨turns, bounded, magnitudeB, fun lane on _ => ?_,
    fun lane on _ => ?_, fun lane on => ?_, fun lane on => ?_, ?_⟩⟩
  · rw [Nat.mod_eq_of_lt (bounded lane), Nat.div_eq_of_lt (bounded lane), Nat.sub_self, Nat.zero_div, magnitudeA lane on, on]
    simp
  · rw [Nat.div_eq_of_lt (bounded lane), Nat.zero_mod, restZero lane on]
  · rw [keeps.sameMask _ (by registers) (by registers), keeps₉.sameMask _ (by registers) (by registers),
      keeps₈.sameMask _ (by registers) (by registers), keeps₇.sameMask _ (by registers) (by registers), negativeA lane on]
  · rw [keeps.sameMask _ (by registers) (by registers), keeps₉.sameMask _ (by registers) (by registers),
      keeps₈.sameMask _ (by registers) (by registers), negativeB lane on]
  · refine (((((((((keeps₁.append keeps₂).append keeps₃).append keeps₄).append keeps₅).append keeps₆).append
      keeps₇).append keeps₈).append keeps₉).append keeps).mono ?_ ?_ <;> intro index member <;>
      simp only [List.nil_append, List.append_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_block,
        DivideRegs.vregs, DivideRegs.sregs, DivideRegs.value, DivideRegs.rest, DivideRegs.divisor, DivideRegs.difference,
        DivideRegs.carry, DivideRegs.signA, DivideRegs.signB, DivideRegs.turns] at member ⊢ <;> omega

/-- The signs of a quotient and of a remainder. -/
theorem signed_result (remainder : Bool) (K bits : Nat) (inside : bits ≤ K) (x y : Int)
    (small : x.natAbs < 2 ^ K) (value : Nat) :
    let magnitude := if remainder then x.natAbs % y.natAbs else x.natAbs / y.natAbs
    let negative := if remainder then decide (x < 0) else decide (x < 0) != decide (y < 0)
    (value = if negative then (2 ^ K - magnitude) % 2 ^ K else magnitude) →
      ((value % 2 ^ bits : Nat) : Int) = (if remainder then x.tmod y else x.tdiv y) % 2 ^ bits := by
  intro magnitude negative same
  have bound : magnitude < 2 ^ K := by
    cases remainder
    · exact lt_of_le_of_lt (Nat.div_le_self _ _) small
    · exact lt_of_le_of_lt (Nat.mod_le _ _) small
  have exact_ : (if remainder then x.tmod y else x.tdiv y) = if negative then -(magnitude : Int) else magnitude := by
    have sign : ∀ p : Nat, 0 < p → decide ((p : Int) < 0) = false ∧ decide (-(p : Int) < 0) = true := fun p some_ =>
      ⟨decide_eq_false (by omega), decide_eq_true (by omega)⟩
    obtain ⟨p, hx⟩ := x.eq_nat_or_neg
    obtain ⟨q, hy⟩ := y.eq_nat_or_neg
    simp only [magnitude, negative]
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · have : x = 0 := by rcases hx with hx | hx <;> simpa using hx
      subst this
      cases remainder <;> simp
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · have : y = 0 := by rcases hy with hy | hy <;> simpa using hy
      subst this
      cases remainder <;> rcases hx with rfl | rfl <;> simp [sign p hp]
    obtain ⟨plusP, minusP⟩ := sign p hp
    obtain ⟨plusQ, minusQ⟩ := sign q hq
    have quotient : (p : Int).tdiv q = ((p / q : Nat) : Int) := rfl
    have rest : (p : Int).tmod q = ((p % q : Nat) : Int) := rfl
    cases remainder <;> rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      simp only [plusP, minusP, plusQ, minusQ, Int.natAbs_neg, Int.natAbs_natCast, Int.neg_tdiv, Int.tdiv_neg,
        Int.neg_tmod, Int.tmod_neg, quotient, rest, neg_neg, Bool.false_eq_true, ite_true, ite_false, bne_self_eq_false,
        Bool.false_bne, Bool.bne_false]
  have divides : (2 ^ bits : Int) ∣ 2 ^ K := pow_dvd_pow 2 inside
  rw [exact_, same]
  cases negative
  · exact Int.natCast_mod _ _ |>.trans (by push_cast; rfl)
  · simp only [ite_true]
    have : ((2 ^ K - magnitude : Nat) : Int) = 2 ^ K - magnitude := by push_cast [bound.le]; rfl
    push_cast
    rw [Int.emod_emod_of_dvd _ divides, this]
    refine Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr ?_
    rw [show (2 ^ K - magnitude : Int) - -magnitude = 2 ^ K by ring]
    exact Int.emod_eq_zero_of_dvd divides

theorem divide_finish (t : DivideRegs) (free : t.s + 10 ≤ execReg) (remainder : Bool) (dst : Nat)
    (apart : dst + t.k ≤ t.v ∨ t.v + 4 * t.k ≤ dst) {a b : Fin 64 → Nat} {signA signB : Fin 64 → Bool} {r₀ r : Regs}
    (dividing : Dividing t r₀ a b signA signB 0 r) :
    ∃ r', Run (t.finish remainder dst) r r' ∧
      (∀ lane : Fin 64, r₀.exec[lane] = true → 0 < b lane →
        let magnitude := if remainder then a lane % b lane else a lane / b lane
        let negative := if remainder then signA lane else signA lane != signB lane
        number r' lane dst t.k = if negative then (2 ^ (32 * t.k) - magnitude) % 2 ^ (32 * t.k) else magnitude) ∧
      (∀ lane : Fin 64, r₀.exec[lane] = false → ∀ j < t.k, (r'.vgpr (dst + j))[lane] = (r₀.vgpr (dst + j))[lane]) ∧
      Keeps r₀ r' ((List.range t.k).map (dst + ·) ++ t.vregs) t.sregs := by
  have room : execReg = 126 := rfl
  set result := if remainder then t.rest else t.value with hr
  set sign := if remainder then t.signA else t.signB with hs
  have place : result = t.v ∨ result = t.v + t.k := by cases remainder; exact .inl rfl; exact .inr rfl
  have where_ : sign = t.s + 4 ∨ sign = t.s + 6 := by cases remainder; exact .inr rfl; exact .inl rfl
  obtain ⟨r₁, run₁, signs, keeps₁⟩ := mask_step .xor r t.signB t.signA t.signB
  obtain ⟨r₂, run₂, value, keeps₂⟩ := negate_where sign result t.difference t.carry t.k (by registers) (by registers)
    (by registers) r₁
  obtain ⟨r₃, run₃, copied, off, keeps₃⟩ := copy_words ((List.range t.k).map fun j => .vgpr (result + j)) dst r₂ (by
    intro index member
    obtain ⟨j, inside, same⟩ := List.mem_map.mp member
    have below := List.mem_range.mp inside
    have : result + j = index := VSrc.vgpr.inj same
    rw [List.length_map, List.length_range]
    omega)
  simp only [List.length_map, List.length_range] at copied keeps₃
  have e₀ : r.exec = r₀.exec := dividing.keeps.sameExec (by registers)
  have e₁ : r₁.exec = r₀.exec := (keeps₁.sameExec (by registers)).trans e₀
  have e₂ : r₂.exec = r₀.exec := (keeps₂.sameExec (by registers)).trans e₁
  have before := (dividing.keeps.append keeps₁).append keeps₂
  refine ⟨r₃, by simpa [DivideRegs.finish] using (run₁.append run₂).append run₃, fun lane on positive => ?_,
    fun lane inactive j inside => ?_, (before.append keeps₃).mono ?_ ?_⟩
  · intro magnitude negative
    rw [copied lane (by rw [e₂]; exact on), sourceNumber_registers, value lane (by rw [e₁]; exact on),
      keeps₁.number lane _ _ (by simp)]
    have number_ : number r lane result t.k = magnitude := by
      have quotient := dividing.value lane on positive
      have rest := dividing.rest lane on positive
      rw [pow_zero, Nat.mod_one, Nat.zero_mul, Nat.zero_add, Nat.div_one] at quotient
      rw [pow_zero, Nat.div_one] at rest
      cases remainder
      · exact quotient
      · exact rest
    have sign_ : r₁.mask sign lane = negative := by
      cases remainder
      · change r₁.mask t.signB lane = _
        rw [signs lane, dividing.negativeA lane on, dividing.negativeB lane on]
        rfl
      · change r₁.mask t.signA lane = _
        rw [keeps₁.sameMask _ (by registers) (by registers), dividing.negativeA lane on]
        rfl
    rw [number_, sign_]
  · rw [off lane (by rw [e₂]; exact inactive), before.1 (dst + j) (by registers)]
  · intro index member
    simp only [List.append_nil, List.mem_append, mem_block, DivideRegs.vregs, DivideRegs.difference] at member ⊢
    omega
  · intro index member
    simp only [List.append_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_block, DivideRegs.sregs,
      DivideRegs.signB, DivideRegs.carry] at member ⊢
    omega

end Loop

theorem divide_expected : DivideExpected := by
  intro program target signed remainder bits t begin_ top bottom stop dst a b width lengthA lengthB free apart vector
    _scalar first loop last w running here
  obtain ⟨positive, few, inside⟩ : 0 < t.k ∧ t.k ≤ 4 ∧ bits ≤ 32 * t.k := by
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at width
    omega
  obtain ⟨r₁, run₁, started⟩ := divide_start t free signed bits a b width lengthA lengthB vector w.regs
  let x (lane : Fin 64) := readBits signed bits (sourceNumber w.regs lane a)
  let y (lane : Fin 64) := readBits signed bits (sourceNumber w.regs lane b)
  let state := Dividing t w.regs (fun lane => if w.regs.exec[lane] then (x lane).natAbs else 0) (fun lane => (y lane).natAbs)
    (fun lane => decide (x lane < 0)) (fun lane => decide (y lane < 0))
  have walk₁ := (((padded_expected target _ _ _ run₁).1).append (run_idle maxStates r₁)).walk first w running here rfl
  obtain ⟨list, r₂, walk₂, ⟨finished, -⟩, spaced₂⟩ := loop_expected program target top bottom t.turn loop
    (fun m r => state m r ∧ m ≤ 32 * t.k)
    (fun m r holds => by
      obtain ⟨r', run, next, scc⟩ := divide_turn free few (Nat.lt_of_succ_le holds.2) holds.1
      exact ⟨r', run, ⟨next, by have := holds.2; omega⟩, scc⟩)
    (32 * t.k - 1) { w with regs := r₁, pc := top } running rfl
    (by rw [Nat.sub_add_cancel (by omega)]; exact ⟨started, le_rfl⟩)
  obtain ⟨r₃, run₃, values, off, keeps⟩ := divide_finish t free remainder dst apart finished
  have walk₃ := ((run_idle maxStates r₂).append (padded_expected target _ _ _ run₃).1).walk last
    { w with regs := r₂, pc := bottom } running rfl rfl
  refine ⟨_, r₃, (walk₁.append walk₂).append walk₃, ?_, fun lane on => ?_, off, keeps⟩
  · have joined := joined_expected target _ _
      (joined_expected target _ _ (padded_spaced target (t.start signed bits a b)) spaced₂)
      (padded_spaced target (t.finish remainder dst))
    simpa only [List.append_assoc] using joined
  · intro x y defined
    have divisor : y ≠ 0 := fun zero => defined (.inl zero)
    have value := values lane on (Int.natAbs_pos.mpr divisor)
    have bound := started.small lane
    simp only [on, ite_true] at value bound
    exact signed_result remainder (32 * t.k) bits inside x y bound _ value

end AMDGPU.Lowering.Rows
