import AMDGPU.AITER.BwdPreprocessLayout
import AMDGPU.Lowering.Contract.Launch
import AMDGPU.Lowering.Contract.LoweredSimp
import AMDGPU.Reconstruct.Numerics.BwdPreprocessDot
import AMDGPU.Reconstruct.Outcome

/-! `Correct`, the statement about the machine code, implies the specification of the source. -/

namespace AMDGPU.AITER.BwdPreprocess.Source

open Spec Spec.Numerics AMDGPU.Lowering AMDGPU.Lowering.Contract
open AMDGPU.Reconstruct.Numerics (unit32 eta32 numberOf product)

/-! ### Stored numbers -/

theorem floatValue_number {word : Word} {x : ℚ} :
    floatValue .fp32 word.toNat = some (.ofReal x) ↔ F32.number? word = some x := by
  rw [binary32_expected word]
  unfold registerValue F32.number?
  cases F32.decode word with
  | nan => simp
  | inf negative => cases negative <;> simp [ExtReal.ofReal] <;> exact fun h => nomatch h
  | finite negative magnitude =>
    simp only [Option.some.injEq, F32.signed]
    exact ⟨fun h => ExtReal.ofReal_injective h, fun h => h ▸ rfl⟩

/-- A bf16 code is the high half of the binary32 code of its value. -/
theorem floatValue_widen (half : BitVec 16) :
    floatValue .bf16 half.toNat = floatValue .fp32 (half ++ 0#16).toNat := by
  have small := half.isLt
  have wide : (half ++ 0#16).toNat = half.toNat * 2 ^ 16 := by
    rw [BitVec.toNat_append, Nat.shiftLeft_eq]; simp
  rw [wide]
  generalize half.toNat = n at small
  have exponent : n * 2 ^ 16 / 2 ^ 23 % 2 ^ 8 = n / 2 ^ 7 % 2 ^ 8 := by omega
  have mantissa : n * 2 ^ 16 % 2 ^ 23 = n % 2 ^ 7 * 2 ^ 16 := by omega
  have sign : n * 2 ^ 16 / 2 ^ 31 % 2 = n / 2 ^ 15 % 2 := by omega
  have subnormal : ((n % 2 ^ 7 * 2 ^ 16 : ℕ) : ℚ) * 2 ^ (1 - (127 : ℤ) - 23) =
      (n % 2 ^ 7 : ℕ) * 2 ^ (1 - (127 : ℤ) - 7) := by
    norm_num
    ring
  have normal (e : ℤ) : ((2 : ℚ) ^ 23 + (n % 2 ^ 7 * 2 ^ 16 : ℕ)) * 2 ^ (e - 127 - 23) =
      (2 ^ 7 + (n % 2 ^ 7 : ℕ)) * 2 ^ (e - 127 - 7) := by
    rw [show e - 127 - 7 = (e - 127 - 23) + 16 by ring, zpow_add₀ (by norm_num)]
    push_cast
    norm_num
    ring
  have zero : n % 2 ^ 7 * 2 ^ 16 = 0 ↔ n % 2 ^ 7 = 0 := by omega
  have bias16 : (FloatFormat.bf16.bias : ℤ) = 127 := by decide
  have bias32 : (FloatFormat.fp32.bias : ℤ) = 127 := by decide
  simp only [floatValue_fields, bias16, bias32]
  simp only [FloatFormat.bf16, FloatFormat.fp32]
  simp only [Nat.reduceAdd, Nat.cast_ofNat, exponent, mantissa, sign, zero, subnormal, normal]
  congr

/-! ### The computed sum -/

/-- The computation with its operands in place of their indices. -/
def operandsOf (x y : ℕ → Word) : DotTree → Reconstruct.Numerics.DotTree
  | .product d => .mul (x d) (y d)
  | .fused d rest => .fma (x d) (y d) (operandsOf x y rest)
  | .sum left right => .add (operandsOf x y left) (operandsOf x y right)

theorem operandsOf_value (target : Target) (x y : ℕ → Word) (tree : DotTree) :
    (operandsOf x y tree).value target = tree.eval target x y := by
  induction tree <;> simp only [operandsOf, Reconstruct.Numerics.DotTree.value, DotTree.eval, *]

theorem operandsOf_pairs (x y : ℕ → Word) (tree : DotTree) :
    (operandsOf x y tree).pairs = tree.indices.map fun d => (x d, y d) := by
  induction tree <;> simp only [operandsOf, Reconstruct.Numerics.DotTree.pairs, DotTree.indices,
    List.map_cons, List.map_nil, List.map_append, *]

theorem deltaTree_indices : deltaTree.indices.Perm (List.range 128) := by decide

theorem sum_range (f : ℕ → ℚ) : ((List.range 128).map f).sum = ∑ d : Fin 128, f d := by
  rw [← Finset.sum_range]
  rfl

/-- The error of the kernel's sum for inputs in the specification's range. -/
theorem delta_error (target : Target) {x y : ℕ → Word} {p q : Fin 128 → ℚ}
    (left : ∀ d : Fin 128, F32.number? (x d) = some (p d))
    (right : ∀ d : Fin 128, F32.number? (y d) = some (q d))
    (small : ∀ d, |p d| ≤ 6 ∧ |q d| ≤ 6) :
    ∃ result, F32.number? (deltaTree.eval target x y) = some result ∧
      |result - ∑ d, p d * q d| ≤ 9 / 2 ^ 24 * ∑ d, |p d * q d| + 1 / 2 ^ 142 := by
  set tree := operandsOf x y deltaTree with given
  have sums (f : Word × Word → ℚ) : (tree.pairs.map f).sum = ∑ d : Fin 128, f (x d, y d) := by
    rw [given, operandsOf_pairs, List.map_map, (deltaTree_indices.map _).sum_eq, sum_range]
    rfl
  have products (d : Fin 128) : product (x d, y d) = p d * q d := by
    simp only [product, numberOf, left, right, Option.getD_some]
  have exact : tree.exact = ∑ d, p d * q d := by
    simp only [Reconstruct.Numerics.DotTree.exact, sums, products]
  have magnitude : tree.magnitude = ∑ d, |p d * q d| := by
    simp only [Reconstruct.Numerics.DotTree.magnitude, sums, products]
  have growth : tree.growth = (1 + unit32) ^ 8 := rfl
  have length : tree.pairs.length = 128 := by
    rw [given, operandsOf_pairs, List.length_map, deltaTree_indices.length_eq, List.length_range]
  have underflow : tree.underflow = (1 + unit32) ^ 8 * 128 * eta32 := by
    rw [Reconstruct.Numerics.DotTree.underflow, growth, length]
    norm_num
  have nonneg : 0 ≤ ∑ d, |p d * q d| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have bounded : ∑ d, |p d * q d| ≤ 4608 := by
    calc ∑ d, |p d * q d| ≤ ∑ _ : Fin 128, (36 : ℚ) := Finset.sum_le_sum fun d _ => by
          rw [abs_mul]
          calc |p d| * |q d| ≤ 6 * 6 := mul_le_mul (small d).1 (small d).2 (abs_nonneg _) (by norm_num)
            _ = 36 := by norm_num
      _ = 4608 := by simp; norm_num
  have finite : tree.FiniteOperands := by
    intro pair member
    rw [given, operandsOf_pairs, List.mem_map] at member
    obtain ⟨d, inside, rfl⟩ := member
    have bound : d < 128 := List.mem_range.mp (deltaTree_indices.mem_iff.mp inside)
    exact ⟨Option.isSome_of_eq_some (left ⟨d, bound⟩), Option.isSome_of_eq_some (right ⟨d, bound⟩)⟩
  have range : tree.InRange := by
    have scaled : (1 + unit32) ^ 8 * ∑ d, |p d * q d| ≤ (1 + unit32) ^ 8 * 4608 := by
      gcongr
    have top : (1 + unit32) ^ 8 * 4608 + (1 + unit32) ^ 8 * 128 * eta32 < 4609 := by
      norm_num [unit32, eta32]
    have low : 0 ≤ (1 + unit32) ^ 8 * ∑ d, |p d * q d| + (1 + unit32) ^ 8 * 128 * eta32 := by
      have : (0 : ℚ) < unit32 := Reconstruct.Numerics.unit32_pos
      have : (0 : ℚ) < eta32 := Reconstruct.Numerics.eta32_pos
      positivity
    rw [Reconstruct.Numerics.DotTree.InRange, growth, magnitude, underflow, F32.NoOverflow,
      F32.maxFinite_eq, abs_of_nonneg low]
    refine lt_of_le_of_lt (by linarith) (lt_trans top ?_)
    norm_num
  obtain ⟨result, value, close⟩ := Reconstruct.Numerics.forward_error_expected target tree finite range
  rw [operandsOf_value] at value
  rw [exact, magnitude, growth, underflow] at close
  refine ⟨result, value, close.trans (add_le_add ?_ ?_)⟩
  · exact mul_le_mul_of_nonneg_right (by norm_num [unit32]) nonneg
  · norm_num [unit32, eta32]

/-! ### The machine -/

/-- A launch that allows more has no more faults. -/
theorem correct_mono {Group : Type} [DecidableEq Group] {waves : ℕ} {program : Program}
    {small large : Access} {start : Machine Group waves} {outcome larger : Memory → Prop}
    {bound : ℕ} (implied : ∀ final, outcome final → larger final)
    (readable : ∀ byte, small.readable byte → large.readable byte)
    (writable : ∀ byte, small.writable byte → large.writable byte)
    (lds : small.ldsBytes ≤ large.ldsBytes)
    (correct : start.CorrectWith program small (fun _ => False) outcome bound) :
    start.CorrectWith program large (fun _ => False) larger bound := by
  have allowed (op : Pending) (within : op.Allowed small) : op.Allowed large := by
    refine ⟨fun entry member => ⟨(within.1 entry member).1, ?_⟩, fun entry member =>
      ⟨(within.2.1 entry member).1, fun k small => writable _ ((within.2.1 entry member).2 k small)⟩,
      fun entry member => ⟨(within.2.2 entry member).1, (within.2.2 entry member).2.trans lds⟩⟩
    have inside := (within.1 entry member).2
    rcases entry with ⟨_ | _, address⟩
    · exact fun k small => readable _ (inside k small)
    · exact le_trans inside lds
  refine ⟨fun m reachable g i faulty => correct.no_fault m reachable g i ?_, correct.races,
    correct.progress, correct.terminates, fun m reachable done => implied _ (correct.result m reachable done),
    fun m reachable done memory left => implied _ (correct.leaves m reachable done memory left)⟩
  obtain ⟨running, fault⟩ := faulty
  refine ⟨running, ?_⟩
  cases next : program (m.wave g i).pc with
  | none => trivial
  | some entry =>
    rw [next] at fault
    refine fault.imp_right fun wrong => ?_
    revert wrong
    cases entry.1.effect (m.wave g i).regs ((m.wave g i).pc + entry.2) <;>
      first | exact id | exact fun wrong within => wrong (allowed _ within)

/-- The arguments a launch passes, as `BwdPreprocess` names them. -/
def argsOf (L : Lowering.Dispatch) : Args where
  out := L.kernarg.read (0 + 4) ++ L.kernarg.read 0
  dOut := L.kernarg.read (8 + 4) ++ L.kernarg.read 8
  delta := L.kernarg.read (16 + 4) ++ L.kernarg.read 16
  strideOutB := L.kernarg.read 24
  strideOutH := L.kernarg.read (24 + 4)
  strideOutM := L.kernarg.read (24 + 8)
  strideDOutB := L.kernarg.read 36
  strideDOutH := L.kernarg.read (36 + 4)
  strideDOutM := L.kernarg.read (36 + 8)
  strideDeltaB := L.kernarg.read 48
  strideDeltaH := L.kernarg.read 52
  maxSeqlen := L.kernarg.read 56

theorem extract_low (high low : Word) : (high ++ low).extractLsb' 0 32 = low := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit bound
  rw [BitVec.getLsbD_extractLsb', Nat.zero_add]
  erw [BitVec.getLsbD_append]
  simp [bound]

theorem extract_high (high low : Word) : (high ++ low).extractLsb' 32 32 = high := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit bound
  rw [BitVec.getLsbD_extractLsb']
  erw [BitVec.getLsbD_append]
  simp [bound]

section

variable {L : Lowering.Dispatch} {before : Memory}

theorem kernarg_read (held : L.KernargIn capturedAbi before) {offset : ℕ} (inside : offset + 4 ≤ 80) :
    before.read (L.kernargBase + offset) = L.kernarg.read offset := by
  have byte (k : ℕ) (small : k < 4) := held (offset + k) (by simp only [capturedAbi]; omega)
  simp only [Memory.read, Nat.add_assoc, byte 3 (by omega), byte 2 (by omega), byte 1 (by omega)]
  rw [show before (L.kernargBase + offset) = L.kernarg offset from byte 0 (by omega)]

theorem kernarg_byte (held : L.KernargIn capturedAbi before) {offset : ℕ} (inside : offset + 4 ≤ 80)
    {k : ℕ} (small : k < 4) : (before (L.kernargBase + offset + k)).toNat =
      (L.kernarg.read offset).toNat / 2 ^ (8 * k) % 2 ^ 8 := by
  have byte := held (offset + k) (by simp only [capturedAbi]; omega)
  rw [Nat.add_assoc, byte, read_toNat]
  have := (L.kernarg offset).isLt
  have := (L.kernarg (offset + 1)).isLt
  have := (L.kernarg (offset + 2)).isLt
  have := (L.kernarg (offset + 3)).isLt
  interval_cases k <;> try simp only [Nat.add_zero]
  all_goals omega

theorem arguments_held (held : L.KernargIn capturedAbi before) (exact : (BitVec.ofNat 64 L.kernargBase).toNat =
    L.kernargBase) : (argsOf L).Passed capturedKernargs (BitVec.ofNat 64 L.kernargBase) before := by
  have pointer (offset : ℕ) (inside : offset + 8 ≤ 80) (k : ℕ) (small : k < 8) :
      (before (L.kernargBase + offset + k)).toNat =
        (L.kernarg.read (offset + 4) ++ L.kernarg.read offset).toNat / 2 ^ (8 * k) % 2 ^ 8 := by
    rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt (L.kernarg.read offset).isLt,
      Nat.shiftLeft_eq]
    have := (L.kernarg.read offset).isLt
    by_cases low : k < 4
    · rw [kernarg_byte held (by omega) low]
      interval_cases k <;> omega
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt low)
      rw [show L.kernargBase + offset + (4 + j) = L.kernargBase + (offset + 4) + j by omega,
        kernarg_byte held (by omega) (by omega)]
      have : j < 4 := by omega
      interval_cases j <;> omega
  simp only [Args.Passed, Args.fields, argsOf, capturedKernargs, List.zip_cons_cons, List.zip_nil_left,
    List.forall_mem_cons, exact]
  refine ⟨pointer 0 (by omega), pointer 8 (by omega), pointer 16 (by omega), ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, fun _ member => nomatch member⟩ <;>
    exact fun k small => kernarg_byte held (by omega) small

/-- The dispatch of the source's launch is the one the statement about the code uses, up to
registers and bytes the kernel's ABI does not give. -/
theorem starts_of (legal : L.Legal capturedAbi) (group : L.groupSize = ⟨512, 1, 1⟩)
    (held : L.KernargIn capturedAbi before) {firmware : Firmware} {waves : ℕ}
    {start : Machine L.Group waves} (starts : L.Starts capturedAbi firmware 0 before start) :
    ∃ same : waves = 8, Starts capturedAbi firmware (BitVec.ofNat 64 L.kernargBase)
      (grid := L.groups) (same ▸ start) := by
  obtain ⟨groups, groupSize, base, kernarg, dispatchPtr, queuePtr, dispatchId, scratchBase⟩ := L
  obtain rfl : groupSize = ⟨512, 1, 1⟩ := group
  obtain rfl : waves = 8 := starts.count.trans (by simp [Dispatch.waves, Extent.size])
  have space := legal.addressable
  have exact : (BitVec.ofNat 64 base).toNat = base := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by simp only [capturedAbi] at space; omega)
  refine ⟨rfl, ?_⟩
  obtain rfl := starts.global
  have words (firmware : Firmware) : capturedAbi.userWords (dispatch 8 groups (BitVec.ofNat 64 base)
      start.global) firmware = capturedAbi.userWords ⟨groups, ⟨512, 1, 1⟩, base, kernarg, dispatchPtr,
        queuePtr, dispatchId, scratchBase⟩ firmware := by
    have pointers : capturedAbi.pointerWords (dispatch 8 groups (BitVec.ofNat 64 base) start.global) =
        capturedAbi.pointerWords ⟨groups, ⟨512, 1, 1⟩, base, kernarg, dispatchPtr, queuePtr,
          dispatchId, scratchBase⟩ := by
      simp only [Abi.pointerWords, dispatch, exact, capturedAbi, Bool.false_eq_true, ite_false]
    have preloaded : capturedAbi.preloadWords (dispatch 8 groups (BitVec.ofNat 64 base) start.global) =
        capturedAbi.preloadWords ⟨groups, ⟨512, 1, 1⟩, base, kernarg, dispatchPtr, queuePtr,
          dispatchId, scratchBase⟩ := by
      refine List.map_congr_left fun k member => ?_
      have small : k < 14 := List.mem_range.mp member
      have := kernarg_read held (offset := 4 * (0 + k)) (by omega)
      refine Eq.trans ?_ this
      simp only [dispatch, exact, Memory.read, capturedAbi, Nat.add_assoc]
    cases firmware <;> simp only [Abi.userWords, pointers, preloaded]
  refine ⟨by simp [Dispatch.waves, Extent.size, dispatch], rfl, starts.coherent, fun g i => ?_⟩
  have wave := starts.wave g i
  exact ⟨wave.fresh, by rw [words]; exact wave.user, fun none => absurd none (by decide),
    wave.group, wave.exec, wave.item⟩

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜]

theorem divisible_integer {name : String} {offset : ℕ}
    (bound : Binding.ofVars vars name = some (.kernarg offset (.int .w32 true)))
    (divisible : DivisibleAt 𝕜 (.ofVars vars) L name 16) : 16 ∣ signedArgument L offset := by
  obtain ⟨found, z, held, same, divides⟩ := divisible
  have := integer_value (𝕜 := 𝕜) (L := L) (memory := fun _ => 0) bound
  obtain rfl := Option.some.inj (held.symm.trans this)
  obtain rfl := Option.some.inj same
  exact divides

theorem divisible_pointer {name : String} {offset : ℕ} {type : SrcType}
    (bound : Binding.ofVars vars name = some (.kernarg offset (.pointer type)))
    (divisible : DivisibleAt 𝕜 (.ofVars vars) L name 16) : 16 ∣ (address L offset : ℤ) := by
  obtain ⟨found, z, held, same, divides⟩ := divisible
  have := pointer_value (𝕜 := 𝕜) (L := L) (memory := fun _ => 0) bound
  obtain rfl := Option.some.inj (held.symm.trans this)
  obtain rfl := Option.some.inj same
  exact divides

theorem index_bounds {b h m B H M x y z : ℤ} (b0 : 0 ≤ b) (h0 : 0 ≤ h) (m0 : 0 ≤ m) (bB : b < B)
    (hH : h < H) (mM : m < M) (x0 : 0 ≤ x) (y0 : 0 ≤ y) (z0 : 0 ≤ z) :
    0 ≤ b * x + h * y + m * z ∧ b * x + h * y + m * z ≤ (B - 1) * x + (H - 1) * y + (M - 1) * z := by
  have one := mul_le_mul_of_nonneg_right (show b ≤ B - 1 by omega) x0
  have two := mul_le_mul_of_nonneg_right (show h ≤ H - 1 by omega) y0
  have three := mul_le_mul_of_nonneg_right (show m ≤ M - 1 by omega) z0
  have := mul_nonneg b0 x0
  have := mul_nonneg h0 y0
  have := mul_nonneg m0 z0
  constructor <;> linarith

theorem even_index {b h m x y z : ℤ} (one : 16 ∣ x) (two : 16 ∣ y) (three : 16 ∣ z) :
    (b * x + h * y + m * z) % 2 = 0 := by
  have : (16 : ℤ) ∣ b * x + h * y + m * z :=
    dvd_add (dvd_add (one.mul_left b) (two.mul_left h)) (three.mul_left m)
  omega

/-- An active row of the code's statement is a row of the source's tensors. -/
theorem active_row {sizes : Sizes} (host : Host L sizes) (t : Row L.groups)
    (active : (argsOf L).Active t) : (t.batch : ℕ) < sizes.batch ∧ (t.head : ℕ) < sizes.heads ∧
      (t.query : ℕ) < sizes.queries := by
  have : (t.query : ℤ) < signedArgument L 56 := active
  rw [host.queries] at this
  exact ⟨host.batch ▸ t.batch.isLt, host.heads ▸ t.head.isLt, by omega⟩

/-- A row of the source's tensors is an active row, as the grid covers all queries. -/
theorem row_active {sizes : Sizes} (host : Host L sizes) (b : Fin sizes.batch) (h : Fin sizes.heads)
    (m : Fin sizes.queries) : ∃ t : Row L.groups, (argsOf L).Active t ∧ (t.batch : ℕ) = b ∧
      (t.head : ℕ) = h ∧ (t.query : ℕ) = m := by
  have inside : (m : ℕ) < 64 * L.groups.x := by have := host.rows; have := m.isLt; omega
  refine ⟨⟨⟨b, by rw [host.batch]; exact b.isLt⟩, ⟨h, by rw [host.heads]; exact h.isLt⟩, ⟨m, inside⟩⟩,
    ?_, rfl, rfl, rfl⟩
  change ((m : ℕ) : ℤ) < signedArgument L 56
  rw [host.queries]
  have := m.isLt
  omega

theorem row_bounds {sizes : Sizes} (host : Host L sizes) (t : Row L.groups)
    (active : (argsOf L).Active t) :
    (0 ≤ (argsOf L).outIndex t ∧ 2 * ((argsOf L).outIndex t + 128) ≤ 2 ^ 31) ∧
    (0 ≤ (argsOf L).dOutIndex t ∧ 2 * ((argsOf L).dOutIndex t + 128) ≤ 2 ^ 31) ∧
    (0 ≤ (argsOf L).deltaIndex t ∧ 4 * ((argsOf L).deltaIndex t + 1) ≤ 2 ^ 31) := by
  obtain ⟨b, h, m⟩ := active_row host t active
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7⟩ := host.strides
  obtain ⟨outEnd, dOutEnd, deltaEnd⟩ := host.storage
  have bounds {x y z : ℤ} := index_bounds (b := (t.batch : ℕ)) (h := (t.head : ℕ))
    (m := (t.query : ℕ)) (B := sizes.batch) (H := sizes.heads) (M := sizes.queries) (x := x) (y := y)
    (z := z) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have out := bounds s0 s1 s2
  have dOut := bounds s3 s4 s5
  have delta := bounds s6 s7 (z := 1) (by omega)
  simp only [rowIndex, deltaIndexOf] at outEnd dOutEnd deltaEnd
  refine ⟨⟨out.1, ?_⟩, ⟨dOut.1, ?_⟩, ?_, ?_⟩
  · have := out.2
    change 2 * ((t.batch : ℕ) * signedArgument L 24 + (t.head : ℕ) * signedArgument L (24 + 4) +
      (t.query : ℕ) * signedArgument L (24 + 8) + 128) ≤ (2 ^ 31 : ℤ)
    linarith
  · have := dOut.2
    change 2 * ((t.batch : ℕ) * signedArgument L 36 + (t.head : ℕ) * signedArgument L (36 + 4) +
      (t.query : ℕ) * signedArgument L (36 + 8) + 128) ≤ (2 ^ 31 : ℤ)
    linarith
  · have := delta.1
    rwa [mul_one] at this
  · have := delta.2
    change 4 * ((t.batch : ℕ) * signedArgument L 48 + (t.head : ℕ) * signedArgument L 52 +
      (t.query : ℕ) + 1) ≤ (2 ^ 31 : ℤ)
    linarith

/-- Byte addresses of the code's statement and places of the layout are the same. -/
theorem places_eq {sizes : Sizes} (host : Host L sizes) (t : Row L.groups)
    (active : (argsOf L).Active t) :
    ((argsOf L).outAddress t : ℤ) = rowPlace L 0 24 (t.batch : ℕ) (t.head : ℕ) (t.query : ℕ) 0 ∧
    ((argsOf L).dOutAddress t : ℤ) = rowPlace L 8 36 (t.batch : ℕ) (t.head : ℕ) (t.query : ℕ) 0 ∧
    ((argsOf L).deltaAddress t : ℤ) = deltaPlace L (t.batch : ℕ) (t.head : ℕ) (t.query : ℕ) := by
  obtain ⟨⟨out, -⟩, ⟨dOut, -⟩, ⟨delta, -⟩⟩ := row_bounds host t active
  refine ⟨?_, ?_, ?_⟩
  · simp only [Args.outAddress, Nat.cast_add, Nat.cast_mul, Int.toNat_of_nonneg out, rowPlace, add_zero]
    rfl
  · simp only [Args.dOutAddress, Nat.cast_add, Nat.cast_mul, Int.toNat_of_nonneg dOut, rowPlace,
      add_zero]
    rfl
  · simp only [Args.deltaAddress, Nat.cast_add, Nat.cast_mul, Int.toNat_of_nonneg delta, deltaPlace]
    rfl

theorem code_pre {sizes : Sizes} (pre : (memSpec 𝕜).pre 𝕜 L before) (host : Host L sizes)
    (places : Places L sizes capturedAbi) :
    Pre capturedKernargs (argsOf L) L.groups (BitVec.ofNat 64 L.kernargBase) before := by
  have space : L.kernargBase + 80 ≤ 2 ^ 64 := pre.legal.addressable
  have exact : (BitVec.ofNat 64 L.kernargBase).toNat = L.kernargBase := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have aligned : L.kernargBase % 8 = 0 := pre.legal.aligned
  have integer (name : String) (offset : ℕ) (member : (name, 16) ∈ divisibleBy)
      (bound : Binding.ofVars vars name = some (.kernarg offset (.int .w32 true))) :
      16 ∣ signedArgument L offset :=
    divisible_integer bound (pre.divisible _ member)
  have pointer (name : String) (offset : ℕ) (type : SrcType) (member : (name, 16) ∈ divisibleBy)
      (bound : Binding.ofVars vars name = some (.kernarg offset (.pointer type))) :
      16 ∣ (address L offset : ℤ) :=
    divisible_pointer bound (pre.divisible _ member)
  have apart (t : Row L.groups) (active : (argsOf L).Active t) :
      ∃ (b : Fin sizes.batch) (h : Fin sizes.heads) (m : Fin sizes.queries),
        (b : ℕ) = t.batch ∧ (h : ℕ) = t.head ∧ (m : ℕ) = t.query :=
    have ⟨b, h, m⟩ := active_row host t active
    ⟨⟨_, b⟩, ⟨_, h⟩, ⟨_, m⟩, rfl, rfl, rfl⟩
  refine ⟨arguments_held pre.kernarg exact, by omega, ?_,
    host.pointers, ⟨?_, ?_, ?_⟩, fun t active => ?_, fun t active => ?_,
    fun t active => (row_bounds host t active).2.2, fun t u activeT activeU same => ?_, ?_⟩
  · have rows := host.rows
    have queries := host.queries
    have : signedArgument L 56 < 2 ^ 31 := by
      have := (L.kernarg.read 56).toInt_lt
      simpa [signedArgument] using this
    omega
  · have := pointer "Out" 0 (.float .bf16) (by decide) (by decide)
    change address L 0 % 4 = 0
    omega
  · have := pointer "DO" 8 (.float .bf16) (by decide) (by decide)
    change address L 8 % 4 = 0
    omega
  · have := pointer "Delta" 16 (.float .fp32) (by decide) (by decide)
    change address L 16 % 4 = 0
    omega
  · have bounds := (row_bounds host t active).1
    exact ⟨bounds.1, even_index (integer "stride_ob" 24 (by decide) (by decide))
      (integer "stride_oh" 28 (by decide) (by decide)) (integer "stride_om" 32 (by decide) (by decide)),
      bounds.2⟩
  · have bounds := (row_bounds host t active).2.1
    exact ⟨bounds.1, even_index (integer "stride_dob" 36 (by decide) (by decide))
      (integer "stride_doh" 40 (by decide) (by decide)) (integer "stride_dom" 44 (by decide) (by decide)),
      bounds.2⟩
  · obtain ⟨b, h, m, eb, eh, em⟩ := apart t activeT
    obtain ⟨b', h', m', eb', eh', em'⟩ := apart u activeU
    by_contra different
    have := places.apartDelta b h m b' h' m' fun ⟨x, y, z⟩ => different (by
      subst x y z
      exact Row.ext (Fin.ext (eb ▸ eb')) (Fin.ext (eh ▸ eh')) (Fin.ext (em ▸ em')))
    rw [eb, eh, em, eb', eh', em'] at this
    have one := (places_eq host t activeT).2.2
    have two := (places_eq host u activeU).2.2
    simp only [Apart, Width.bytes, ← one, ← two, Args.deltaAddress, same] at this
    omega
  · rintro byte ⟨t, active, low, high⟩ readable
    obtain ⟨b, h, m, eb, eh, em⟩ := apart t active
    have place := (places_eq host t active).2.2
    rcases readable with ⟨start, stop⟩ | ⟨u, activeU, inside⟩
    · rw [exact] at start stop
      have := places.apartKernarg b h m (byte - L.kernargBase) (by simp only [capturedAbi]; omega)
      rw [eb, eh, em, ← place] at this
      simp only [Apart, Width.bytes] at this
      omega
    · obtain ⟨b', h', m', eb', eh', em'⟩ := apart u activeU
      obtain ⟨outPlace, dOutPlace, -⟩ := places_eq host u activeU
      have size := host.headDim
      rcases inside with ⟨start, stop⟩ | ⟨start, stop⟩
      · have := (places.apartRows b h m b' h' m'
          ⟨(byte - (argsOf L).outAddress u) / 2, by omega⟩).1
        rw [eb, eh, em, eb', eh', em', ← place] at this
        simp only [rowPlace, add_zero] at outPlace
        simp only [Apart, Width.bytes, rowPlace] at this
        omega
      · have := (places.apartRows b h m b' h' m'
          ⟨(byte - (argsOf L).dOutAddress u) / 2, by omega⟩).2
        rw [eb, eh, em, eb', eh', em', ← place] at this
        simp only [rowPlace, add_zero] at dOutPlace
        simp only [Apart, Width.bytes, rowPlace] at this
        omega

/-! ### Results -/

section

variable [IsStrictOrderedRing 𝕜]

theorem read_binary32 {memory : Memory} {address : ℕ} {x : ℚ}
    (number : F32.number? (memory.read address) = some x) :
    Lowering.read memory (address : ℤ) (.float .fp32) = some (.real (.ofReal (x : 𝕜))) := by
  rw [read_float_eq floatWidth_fp32]
  refine ⟨by omega, .ofReal x, ?_, rfl⟩
  rw [Int.toNat_natCast, bytes_w32, loadNat_word, floatValue_number]
  exact number

theorem read_bf16 {memory : Memory} {address : ℕ} {y : 𝕜}
    (held : Lowering.read memory (address : ℤ) (.float .bf16) = some (.real (.ofReal y))) :
    ∃ x : ℚ, F32.number? (bf16 memory address) = some x ∧ (x : 𝕜) = y := by
  obtain ⟨-, stored, code, same⟩ := (read_float_eq floatWidth_bf16 _ _ _).mp held
  rw [Int.toNat_natCast, bytes_w16, loadNat_half, floatValue_widen] at code
  rcases stored with _ | _ | x
  · exact nomatch same
  · exact nomatch Option.some.inj same
  · exact ⟨x, floatValue_number.mp code, ExtReal.ofReal_injective same⟩

/-- A rational bound holds in the specification's field. -/
theorem cast_close {n : ℕ} {p q : Fin n → ℚ} {result tol floor : ℚ}
    (close : |result - ∑ d, p d * q d| ≤ tol * ∑ d, |p d * q d| + floor) :
    |(result : 𝕜) - ∑ d, (p d : 𝕜) * (q d : 𝕜)| ≤
      (tol : 𝕜) * |(∑ d, |(p d : 𝕜) * (q d : 𝕜)|)| + (floor : 𝕜) := by
  rw [abs_of_nonneg (a := ∑ d, |(p d : 𝕜) * (q d : 𝕜)|)
    (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
  have cast : ((|result - ∑ d, p d * q d| : ℚ) : 𝕜) ≤
      ((tol * ∑ d, |p d * q d| + floor : ℚ) : 𝕜) := by exact_mod_cast close
  have sum (f : Fin n → ℚ) : ((∑ d, f d : ℚ) : 𝕜) = ∑ d, (f d : 𝕜) := map_sum (Rat.castHom 𝕜) _ _
  simpa only [Rat.cast_add, Rat.cast_abs, Rat.cast_sub, sum, Rat.cast_mul] using cast

/-- The value the code computes for a row is the specified one, to the tolerance. -/
theorem delta_close (target : Target) {sizes : Sizes} {state : Unit}
    {input : Inputs 𝕜 sizes.batch sizes.heads sizes.queries sizes.headDim}
    (held : (memSpec 𝕜).Holds 𝕜 L before sizes state input) (t : Row L.groups)
    (active : (argsOf L).Active t) (b : Fin sizes.batch) (h : Fin sizes.heads) (m : Fin sizes.queries)
    (sameB : (t.batch : ℕ) = b) (sameH : (t.head : ℕ) = h) (sameM : (t.query : ℕ) = m) :
    ∃ result : ℚ, F32.number? (deltaValue target (argsOf L) before t) = some result ∧
      |(result : 𝕜) - ∑ d, input.Out b h m d * input.DO b h m d| ≤
        ((9 / 2 ^ 24 : ℚ) : 𝕜) * |(∑ d, |input.Out b h m d * input.DO b h m d| : 𝕜)| +
          ((1 / 2 ^ 142 : ℚ) : 𝕜) := by
  obtain ⟨⟨outSmall, dOutSmall⟩, outHeld, dOutHeld, host⟩ := holds_iff.mp held
  obtain ⟨outPlace, dOutPlace, -⟩ := places_eq host t active
  obtain ⟨B, H, M, D⟩ := sizes
  obtain rfl : D = 128 := host.headDim
  simp only [rowPlace, add_zero, sameB, sameH, sameM] at outPlace dOutPlace
  have outAt (d : Fin 128) : rowPlace L 0 24 (b : ℕ) (h : ℕ) (m : ℕ) (d : ℕ) =
      (((argsOf L).outAddress t + 2 * d : ℕ) : ℤ) := by
    simp only [rowPlace]
    push_cast
    linarith
  have out (d : Fin 128) := read_bf16 (𝕜 := 𝕜) (memory := before)
    (address := (argsOf L).outAddress t + 2 * d) (y := input.Out b h m d) (outAt d ▸ outHeld b h m d)
  have dOutAt (d : Fin 128) : rowPlace L 8 36 (b : ℕ) (h : ℕ) (m : ℕ) (d : ℕ) =
      (((argsOf L).dOutAddress t + 2 * d : ℕ) : ℤ) := by
    simp only [rowPlace]
    push_cast
    linarith
  have dOut (d : Fin 128) := read_bf16 (𝕜 := 𝕜) (memory := before)
    (address := (argsOf L).dOutAddress t + 2 * d) (y := input.DO b h m d) (dOutAt d ▸ dOutHeld b h m d)
  choose p left sameP using out
  choose q right sameQ using dOut
  have small (d : Fin 128) : |p d| ≤ 6 ∧ |q d| ≤ 6 := by
    have one := outSmall b h m d
    have two := dOutSmall b h m d
    rw [← sameP d] at one
    rw [← sameQ d] at two
    simp only [sigmaRange] at one two
    exact ⟨by exact_mod_cast one, by exact_mod_cast two⟩
  unfold deltaValue
  obtain ⟨result, value, close⟩ := delta_error target
    (x := fun d => bf16 before ((argsOf L).outAddress t + 2 * d))
    (y := fun d => bf16 before ((argsOf L).dOutAddress t + 2 * d)) left right small
  refine ⟨result, value, ?_⟩
  have sums := cast_close (𝕜 := 𝕜) close
  simp only [sameP, sameQ] at sums
  exact sums

theorem anyEntry_false {α : Type} {test : α → Bool} {shape : Shape} {x : shape.Tensor α}
    (none : ∀ i, test (entry shape x i) = false) : anyEntry test shape x = false := by
  by_contra found
  obtain ⟨i, wrong⟩ := (anyEntry_iff test shape x).mp (Bool.not_eq_false _ ▸ found)
  rw [none i] at wrong
  exact nomatch wrong

/-- No entry of the layout lacks an AMDGPU counterpart. -/
theorem supported (sizes : Sizes) : (memSpec 𝕜).check sizes = .ok () := by
  obtain ⟨B, H, M, D⟩ := sizes
  refine ((check_expected _ _ _ (plain (𝕜 := 𝕜) B H M D)).1).mpr ?_
  have scalar {T : Type} (e : Layout.Expr) (none : readsCluster e = false) :
      unsupported (holdView (T := T) e) = [] := by
    simp [unsupported, holdView, anyEntry, none]
  have size {T : Type} (n : ℕ) (name : String) (none : readsCluster (.var name) = false) :
      unsupported (sizeView (T := T) n name) = [] := by
    simp [unsupported, sizeView, anyEntry, none]
  have row {T : Type} (name sb sh sm sd : String) (tensor : T → Tensor 𝕜 [B, H, M, D])
      (none : ∀ s ∈ [name, sb, sh, sm, sd], readsCluster (.var s) = false) :
      unsupported (rowView B H M D name sb sh sm sd tensor) = [] := by
    simp only [List.forall_mem_cons] at none
    have var : anyEntry readsCluster _ (rowView B H M D name sb sh sm sd tensor).var = false :=
      anyEntry_false (by rintro ⟨_, _, _, _, _⟩; exact none.1)
    have place : (rowView B H M D name sb sh sm sd tensor).f_layout.any
        (anyEntry readsCluster _) = false := by
      refine anyEntry_false ?_
      rintro ⟨_, _, _, _, _⟩
      change ((((false || readsCluster (.var sb)) || (false || readsCluster (.var sh))) ||
        (false || readsCluster (.var sm))) || (false || readsCluster (.var sd))) = false
      rw [none.2.1, none.2.2.1, none.2.2.2.1, none.2.2.2.2.1]
      rfl
    simp only [unsupported, var, place]
    rfl
  have delta : unsupported (deltaView (𝕜 := 𝕜) B H M D) = [] := by
    have var : anyEntry readsCluster _ (deltaView (𝕜 := 𝕜) B H M D).var = false :=
      anyEntry_false (by rintro ⟨_, _, _, _⟩; rfl)
    have place : (deltaView (𝕜 := 𝕜) B H M D).f_layout.any (anyEntry readsCluster _) = false :=
      anyEntry_false (by rintro ⟨_, _, _, _⟩; rfl)
    simp only [unsupported, var, place]
    rfl
  have grid {T : Type} : unsupported (gridView (T := T) B H) = [] := by
    have var : anyEntry readsCluster _ (gridView (T := T) B H).var = false :=
      anyEntry_false (by rintro ⟨axis, _⟩; fin_cases axis <;> rfl)
    simp only [unsupported, var]
    rfl
  simp only [Layout.rejections, rejectionsIn, plain, List.zipIdx_cons, List.zipIdx_nil,
    List.flatMap_cons, List.flatMap_nil, delta, grid, List.map_nil, List.nil_append]
  rw [row _ _ _ _ _ _ (by decide), row _ _ _ _ _ _ (by decide), size _ _ (by decide),
    size _ _ (by decide), scalar _ (by rfl), scalar _ (by rfl), scalar _ (by rfl)]
  rfl

theorem writable_of {sizes : Sizes} {state : Unit}
    {input : Inputs 𝕜 sizes.batch sizes.heads sizes.queries sizes.headDim}
    (held : (memSpec 𝕜).Holds 𝕜 L before sizes state input) (byte : ℕ)
    (written : Written (argsOf L) L.groups byte) : (memSpec 𝕜).Writable 𝕜 L before byte := by
  obtain ⟨-, -, -, host⟩ := holds_iff.mp held
  obtain ⟨t, active, low, high⟩ := written
  obtain ⟨b, h, m⟩ := active_row host t active
  have place := (places_eq host t active).2.2
  refine ⟨sizes, state, input, _, deltaPlace L (t.batch : ℕ) (t.head : ℕ) (t.query : ℕ), .w32, held, rfl,
    ⟨_, .head _, (delta_occupies _ _).mpr ⟨⟨_, b⟩, ⟨_, h⟩, ⟨_, m⟩, rfl, rfl⟩⟩, ?_, ?_⟩ <;>
    rw [← place] <;> push_cast [Width.bytes] <;> omega

theorem readable_of {sizes : Sizes} {state : Unit}
    {input : Inputs 𝕜 sizes.batch sizes.heads sizes.queries sizes.headDim}
    (held : (memSpec 𝕜).Holds 𝕜 L before sizes state input) (space : L.kernargBase < 2 ^ 64) (byte : ℕ)
    (allowed : BwdPreprocess.Readable (argsOf L) L.groups (BitVec.ofNat 64 L.kernargBase) byte) :
    (memSpec 𝕜).Readable 𝕜 L before byte := by
  obtain ⟨-, -, -, host⟩ := holds_iff.mp held
  rcases allowed with ⟨low, high⟩ | ⟨t, active, inside⟩
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt space] at low high
    exact .inl ⟨byte - L.kernargBase, by simp only [memSpec, capturedAbi]; omega, by omega⟩
  · obtain ⟨b, h, m⟩ := active_row host t active
    obtain ⟨outPlace, dOutPlace, -⟩ := places_eq host t active
    have size := host.headDim
    simp only [rowPlace, add_zero] at outPlace dOutPlace
    refine .inr (.inr ?_)
    rcases inside with ⟨low, high⟩ | ⟨low, high⟩
    · let d : Fin sizes.headDim := ⟨(byte - (argsOf L).outAddress t) / 2, by omega⟩
      refine ⟨sizes, state, input, _, rowPlace L 0 24 (t.batch : ℕ) (t.head : ℕ) (t.query : ℕ) (d : ℕ),
        .w16, held, rfl, .inl ⟨_, .head _, .inl ((row_occupies (pointer := 0) (offset := 24)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _ _).mpr
            ⟨⟨_, b⟩, ⟨_, h⟩, ⟨_, m⟩, d, rfl, rfl⟩)⟩, ?_, ?_⟩ <;>
        simp only [rowPlace, d, Width.bytes] <;> omega
    · let d : Fin sizes.headDim := ⟨(byte - (argsOf L).dOutAddress t) / 2, by omega⟩
      refine ⟨sizes, state, input, _, rowPlace L 8 36 (t.batch : ℕ) (t.head : ℕ) (t.query : ℕ) (d : ℕ),
        .w16, held, rfl, .inl ⟨_, .tail _ (.head _), .inl ((row_occupies (pointer := 8) (offset := 36)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _ _).mpr
            ⟨⟨_, b⟩, ⟨_, h⟩, ⟨_, m⟩, d, rfl, rfl⟩)⟩, ?_, ?_⟩ <;>
        simp only [rowPlace, d, Width.bytes] <;> omega

/-! ### A launch -/

/-- One head of one batch with 16 queries. `Out` is at 0x10000, `DO` at 0x20000, `Delta` at 0x30000
and the kernarg segment at 0x1000. -/
def sample : Lowering.Dispatch where
  groups := ⟨1, 1, 1⟩
  groupSize := ⟨512, 1, 1⟩
  kernargBase := 0x1000
  kernarg offset :=
    if offset = 2 then 1 else if offset = 10 then 2 else if offset = 18 then 3 else
    if offset ∈ [25, 29, 37, 41] then 8 else if offset ∈ [32, 44] then 128 else
    if offset ∈ [48, 52, 56] then 16 else 0

/-- Both inputs are zero. -/
def sampleMemory : Memory := fun byte =>
  if 0x1000 ≤ byte ∧ byte < 0x1050 then sample.kernarg (byte - 0x1000) else 0

theorem sample_arguments : address sample 0 = 0x10000 ∧ address sample 8 = 0x20000 ∧
    address sample 16 = 0x30000 ∧ signedArgument sample 24 = 2048 ∧ signedArgument sample 28 = 2048 ∧
    signedArgument sample 32 = 128 ∧ signedArgument sample 36 = 2048 ∧ signedArgument sample 40 = 2048 ∧
    signedArgument sample 44 = 128 ∧ signedArgument sample 48 = 16 ∧ signedArgument sample 52 = 16 ∧
    signedArgument sample 56 = 16 := by decide

theorem sample_zero {place : ℤ} (outside : 0x1050 ≤ place) :
    Lowering.read sampleMemory place (.float .bf16) = some (.real (.ofReal (0 : 𝕜))) := by
  rw [read_float_eq floatWidth_bf16]
  refine ⟨by omega, .ofReal 0, ?_, by simp [ExtReal.cast, ExtReal.ofReal]⟩
  have zero (byte : ℕ) (far : 0x1050 ≤ byte) : sampleMemory byte = 0 := by
    simp only [sampleMemory]
    exact ite_eq_right (by omega)
  rw [bytes_w16, loadNat_half, zero _ (by omega), zero _ (by omega)]
  rw [show ((0 : BitVec 8) ++ (0 : BitVec 8)).toNat = (0 : Word).toNat from rfl]
  exact (floatValue_widen 0).trans (floatValue_number.mpr (by
    simp [F32.number?, F32.decode, F32.signed]))

theorem launch_exists : LaunchExists := by
  intro 𝕜 _ _ _
  obtain ⟨out, dOut, delta, s0, s1, s2, s3, s4, s5, s6, s7, queries⟩ := sample_arguments
  have host : Host sample ⟨1, 1, 16, 128⟩ := by
    refine ⟨queries, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
    · simp only [s0, s1, s2, s3, s4, s5, s6, s7]; norm_num
    · simp only [rowIndex, deltaIndexOf, Nat.reduceAdd, s0, s1, s2, s3, s4, s5, s6, s7]; norm_num
    · simp only [out, dOut, delta]; norm_num
  have held : (memSpec 𝕜).Holds 𝕜 sample sampleMemory ⟨1, 1, 16, 128⟩ ()
      { Out := fun _ _ _ _ => 0, DO := fun _ _ _ _ => 0 } := by
    refine holds_iff.mpr ⟨⟨fun _ _ _ _ => ?_, fun _ _ _ _ => ?_⟩, fun b h m d => sample_zero ?_,
      fun b h m d => sample_zero ?_, host⟩
    · simp [sigmaRange]
    · simp [sigmaRange]
    · simp only [rowPlace, rowIndex, Nat.reduceAdd, out, s0, s1, s2]; omega
    · simp only [rowPlace, rowIndex, Nat.reduceAdd, dOut, s3, s4, s5]; omega
  refine ⟨sample, sampleMemory, ⟨rfl, ?_, ?_, ?_, ⟨_, _, _, held⟩, ?_⟩, _, _, _, held, by decide,
    by decide, by decide⟩
  · change sample.Legal capturedAbi
    refine ⟨?_, ?_, ⟨rfl, by decide⟩, by decide, by decide, by decide, fun _ member => nomatch member⟩ <;>
      intro axis <;> cases axis <;> decide
  · have integer (name : String) (offset : ℕ) (k : ℤ)
        (bound : Binding.ofVars vars name = some (.kernarg offset (.int .w32 true)))
        (known : signedArgument sample offset = k) (divides : (16 : ℤ) ∣ k) :
        DivisibleAt 𝕜 (.ofVars vars) sample name 16 :=
      ⟨_, _, integer_value (memory := sampleMemory) bound, rfl, known ▸ divides⟩
    have pointer (name : String) (offset : ℕ) (type : SrcType) (k : ℕ)
        (bound : Binding.ofVars vars name = some (.kernarg offset (.pointer type)))
        (known : address sample offset = k) (divides : (16 : ℤ) ∣ k) :
        DivisibleAt 𝕜 (.ofVars vars) sample name 16 :=
      ⟨_, _, pointer_value (memory := sampleMemory) bound, rfl, known ▸ divides⟩
    simp only [memSpec, divisibleBy, List.map_cons, List.map_nil, List.forall_mem_cons]
    exact ⟨pointer _ 0 (.float .bf16) _ (by decide) out (by decide),
      pointer _ 8 (.float .bf16) _ (by decide) dOut (by decide),
      pointer _ 16 (.float .fp32) _ (by decide) delta (by decide),
      integer _ 24 _ (by decide) s0 (by decide), integer _ 28 _ (by decide) s1 (by decide),
      integer _ 32 _ (by decide) s2 (by decide), integer _ 36 _ (by decide) s3 (by decide),
      integer _ 40 _ (by decide) s4 (by decide), integer _ 44 _ (by decide) s5 (by decide),
      integer _ 48 _ (by decide) s6 (by decide), integer _ 52 _ (by decide) s7 (by decide),
      integer _ 56 _ (by decide) queries (by decide), fun _ member => nomatch member⟩
  · intro k small
    have small : k < 80 := small
    simp only [sampleMemory, show sample.kernargBase = 0x1000 from rfl]
    rw [ite_eq_left (by omega), Nat.add_sub_cancel_left]
  · intro sizes state input held layout given
    obtain rfl := Option.some.inj given
    obtain ⟨-, -, -, host⟩ := holds_iff.mp held
    refine placed_iff.mpr ?_
    obtain ⟨B, H, M, D⟩ := sizes
    obtain rfl : 1 = B := host.batch
    obtain rfl : 1 = H := host.heads
    obtain rfl : M = 16 := by have := host.queries; rw [queries] at this; simp only at this; omega
    obtain rfl : D = 128 := host.headDim
    refine ⟨fun b h m d => ?_, fun b h m => ?_, fun b h m b' h' m' d => ?_,
      fun b h m b' h' m' different => ?_, fun b h m k small => ?_⟩
    · simp only [rowPlace, rowIndex, Nat.reduceAdd, out, dOut, s0, s1, s2, s3, s4, s5, Addressable,
        Width.bytes]
      omega
    · simp only [deltaPlace, deltaIndexOf, delta, s6, s7, Addressable, Width.bytes]
      omega
    · simp only [deltaPlace, deltaIndexOf, delta, s6, s7, rowPlace, rowIndex, Nat.reduceAdd, out,
        dOut, s0, s1, s2, s3, s4, s5, Apart, Width.bytes]
      omega
    · simp only [deltaPlace, deltaIndexOf, delta, s6, s7, Apart, Width.bytes]
      omega
    · have small : k < 80 := small
      simp only [deltaPlace, deltaIndexOf, delta, s6, s7, Apart, Width.bytes,
        show sample.kernargBase = 0x1000 from rfl]
      omega

theorem vars_fit : VarsFit := by
  intro target
  cases target <;> decide

/-- The offsets of the captured arguments give the bound names of `vars`. -/
theorem memSpecAt_captured (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] :
    memSpecAt 𝕜 capturedKernargs capturedAbi 8 = memSpec 𝕜 := rfl

theorem correct_suffices : CorrectSuffices := by
  intro target words descriptor abi ⟨entries, abi', decoded, launch, _, runs⟩ 𝕜 _ _ _
  obtain rfl : abi' = capturedAbi := Except.ok.inj (launch.symm.trans abi)
  refine ⟨entries, capturedAbi, decoded, launch, ?_⟩
  rw [memSpecAt_captured]
  refine ⟨supported, ?_, ?_⟩
  · obtain ⟨L, before, pre, -⟩ := launch_exists 𝕜
    exact ⟨L, before, pre⟩
  intro firmware L before pre waves start starts
  obtain ⟨sizes, state, input, held⟩ := pre.holds
  obtain ⟨-, -, -, host⟩ := holds_iff.mp held
  have places := placed_iff.mp (pre.placed sizes state input held _ rfl)
  obtain ⟨rfl, launched⟩ := starts_of pre.legal pre.groupSize pre.kernarg starts
  have global : start.global = before := starts.global
  have space : L.kernargBase + 80 ≤ 2 ^ 64 := pre.legal.addressable
  obtain ⟨bound, correct⟩ := (runs firmware).2.2 L.groups (argsOf L) _ start
    launched (global ▸ code_pre pre host places)
  refine Machine.meets_mono_expected _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => id) (fun _ _ _ => False.elim) (fun _ => id)
    ⟨bound, correct.spaced, correct_mono (small := access 256 (argsOf L) L.groups (BitVec.ofNat 64 L.kernargBase))
    (large := (memSpec 𝕜).access 𝕜 L before) (fun final result => ?_) (readable_of held (by omega))
    (writable_of held) le_rfl correct.correct⟩
  obtain ⟨values, unchanged⟩ := result
  rw [global] at values unchanged
  refine ⟨?_, fun byte outside => unchanged byte fun written => outside (writable_of held byte written)⟩
  intro sizes' state' input' held'
  refine exit_of fun b h m => ?_
  obtain ⟨-, -, -, host'⟩ := holds_iff.mp held'
  obtain ⟨t, active, sameB, sameH, sameM⟩ := row_active host' b h m
  obtain ⟨result, value, close⟩ := delta_close target held' t active b h m sameB sameH sameM
  refine ⟨result, ?_, close⟩
  rw [← sameB, ← sameH, ← sameM, ← (places_eq host' t active).2.2]
  exact read_binary32 (by
    simpa only [F32.number?, (values t active).1] using value)

end

end

end AMDGPU.AITER.BwdPreprocess.Source
