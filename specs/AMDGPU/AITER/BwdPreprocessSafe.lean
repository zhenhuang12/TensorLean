import AMDGPU.AITER.BwdPreprocessShape

/-!
The global operations of one wave: what an accepted load reads lies in an active row, an accepted store
writes the entry of an active row, and two active rows never share an entry.
-/

namespace AMDGPU.AITER.BwdPreprocess.Addresses

open Symbolic Symbolic.Checked
open _root_.AMDGPU.AITER.BwdPreprocess.Shared (Launch)

namespace Shape

variable {s : Shape} {l : Launch} {g : Ids} {kernargs : List (Nat × Nat)} {kernargBytes : Nat}

/-! ### Entries of `Delta` -/

/-- Two numbers with a digit below `L` are the same only if their digits are. -/
theorem digits_same {L a a' q q' : Int} (q_small : 0 ≤ q ∧ q < L) (q'_small : 0 ≤ q' ∧ q' < L)
    (same : a * L + q = a' * L + q') : a = a' ∧ q = q' := by
  have positive : 0 ≤ L := by omega
  rcases lt_trichotomy a a' with less | rfl | less
  · have := Int.mul_le_mul_of_nonneg_right (show a + 1 ≤ a' by omega) positive
    rw [Int.add_mul, Int.one_mul] at this
    omega
  · exact ⟨rfl, by omega⟩
  · have := Int.mul_le_mul_of_nonneg_right (show a' + 1 ≤ a by omega) positive
    rw [Int.add_mul, Int.one_mul] at this
    omega

theorem offset_mono (pre : l.Pre kernargs kernargBytes) {packed : Nat × Select.Pointer}
    (isPacked : packed ∈ l.call.packed) {b : Nat} : ∀ {b' : Nat}, b ≤ b' → b' ≤ l.call.batch →
      l.offset b ≤ l.offset b'
  | 0, le, _ => by cases Nat.le_zero.mp le; exact le_rfl
  | b' + 1, le, small => by
    rcases Nat.lt_or_eq_of_le le with less | rfl
    · have := offset_mono pre isPacked (Nat.le_of_lt_succ less) (by omega)
      have := ((pre.offsets packed isPacked).2 b' (by omega)).2.1
      omega
    · exact le_rfl

/-- **Active rows have different entries.** -/
theorem delta_injective (pre : l.Pre kernargs kernargBytes) {t u : Launch.Row} (active : l.Active t)
    (active' : l.Active u) (same : l.deltaIndex t = l.deltaIndex u) : t = u := by
  obtain ⟨batch, head, query⟩ := active
  obtain ⟨batch', head', query'⟩ := active'
  obtain ⟨-, long, start, inside⟩ := length_fits pre batch
  obtain ⟨-, long', start', inside'⟩ := length_fits pre batch'
  unfold Launch.deltaIndex Select.Call.arguments at same
  obtain ⟨b, h, q⟩ := t
  obtain ⟨b', h', q'⟩ := u
  dsimp only at *
  cases packed : l.call.packed with
  | none =>
    have zero : ∀ b, l.offset b = 0 := fun b => by unfold Launch.offset; rw [packed]
    rw [packed] at same
    dsimp only at same
    rw [zero, zero] at same
    push_cast at same
    have first := digits_same (L := l.call.longest) (a := b * l.call.heads + h) (a' := b' * l.call.heads + h')
      (q := q) (q' := q') (by omega) (by omega) (by linear_combination same)
    have second := digits_same (L := l.call.heads) (a := b) (a' := b') (q := h) (q' := h') (by omega) (by omega)
      first.1
    have : b = b' := by omega
    have : h = h' := by omega
    have : q = q' := by omega
    simp [*]
  | some value =>
    obtain ⟨rows, offsets⟩ := value
    have isPacked : (rows, offsets) ∈ l.call.packed := by rw [packed]; rfl
    have inside := inside _ isPacked
    have inside' := inside' _ isPacked
    rw [packed] at same
    dsimp only at same inside inside'
    have first := digits_same (L := rows) (a := h) (a' := h') (q := l.offset b + q) (q' := l.offset b' + q')
      (by omega) (by omega) (by linear_combination same)
    have lengths : ∀ b, l.length b = l.offset (b + 1) - l.offset b := fun b => by
      unfold Launch.length; rw [packed]
    rw [lengths] at query query'
    have : b = b' := by
      rcases Nat.lt_trichotomy b b' with less | same | less
      · have := offset_mono pre isPacked (show b + 1 ≤ b' by omega) (by omega); omega
      · exact same
      · have := offset_mono pre isPacked (show b' + 1 ≤ b by omega) (by omega); omega
    subst this
    have : h = h' := by omega
    have : q = q' := by omega
    simp [*]

theorem delta_apart (pre : l.Pre kernargs kernargBytes) {t u : Launch.Row} (active : l.Active t)
    (active' : l.Active u) {byte : Nat} (first : l.deltaAddress t ≤ byte ∧ byte < l.deltaAddress t + 4)
    (second : l.deltaAddress u ≤ byte ∧ byte < l.deltaAddress u + 4) : t = u := by
  have one := (delta_inside pre active).1
  have two := (delta_inside pre active').1
  unfold Launch.deltaAddress at first second
  exact delta_injective pre active active' (by omega)

theorem written_inside (pre : l.Pre kernargs kernargBytes) {byte : Nat} (written : l.Written byte) :
    Launch.inside l.call.delta byte := by
  obtain ⟨t, active, low, high⟩ := written
  obtain ⟨positive, inside⟩ := delta_inside pre active
  unfold Launch.deltaAddress at low high
  unfold Launch.inside
  omega

/-! ### Rows of the inputs -/

theorem row_inside (pre : l.Pre kernargs kernargBytes) {t : Launch.Row} (active : l.Active t) {byte : Nat} :
    (l.outAddress t ≤ byte ∧ byte < l.outAddress t + 2 * l.call.headDim → Launch.inside l.call.out byte) ∧
    (l.dOutAddress t ≤ byte ∧ byte < l.dOutAddress t + 2 * l.call.headDim → Launch.inside l.call.dOut byte) := by
  have outNonneg := pre.domain.outStrides
  have dOutNonneg := pre.domain.dOutStrides
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at outNonneg dOutNonneg
  have out := index_inside pre active (strides := l.call.arguments.outStrides) pre.domain.outHolds
    ⟨outNonneg.1.1, outNonneg.2.1.1, outNonneg.2.2.1⟩
    (by unfold Select.Call.arguments; cases l.call.packed <;> rfl)
  have dOut := index_inside pre active (strides := l.call.arguments.dOutStrides) pre.domain.dOutHolds
    ⟨dOutNonneg.1.1, dOutNonneg.2.1.1, dOutNonneg.2.2.1⟩
    (by unfold Select.Call.arguments; cases l.call.packed <;> rfl)
  unfold Launch.outAddress Launch.dOutAddress Launch.inside
  constructor <;> intro h <;> omega

/-- Nothing that the kernel may read is written. -/
theorem read_apart (pre : l.Pre kernargs kernargBytes) {byte : Nat} (readable : l.Readable kernargBytes byte) :
    ¬l.Written byte := by
  intro written
  obtain ⟨out, dOut, offsets, segment⟩ := pre.separate byte (written_inside pre written)
  rcases readable with inside | ⟨packed, isPacked, low, high⟩ | ⟨t, active, inside | inside⟩
  · exact segment inside
  · refine offsets packed isPacked ⟨low, ?_⟩
    have := pre.domain.offsetsHold packed isPacked
    omega
  · exact out ((row_inside pre active).1 inside)
  · exact dOut ((row_inside pre active).2 inside)

theorem divisible (a b c x y z : Int) (hx : x % 8 = 0) (hy : y % 8 = 0) (hz : z % 8 = 0) :
    (a * x + b * y + c * z) % 8 = 0 := by
  obtain ⟨x, rfl⟩ := Int.dvd_of_emod_eq_zero hx
  obtain ⟨y, rfl⟩ := Int.dvd_of_emod_eq_zero hy
  obtain ⟨z, rfl⟩ := Int.dvd_of_emod_eq_zero hz
  exact Int.emod_eq_zero_of_dvd ⟨a * x + b * y + c * z, by ring⟩

/-- Rows of the inputs start at multiples of 16 bytes. -/
theorem row_aligned (pre : l.Pre kernargs kernargBytes) (t : Launch.Row) :
    l.outAddress t % 16 = 0 ∧ l.dOutAddress t % 16 = 0 := by
  have outNonneg := pre.domain.outStrides
  have dOutNonneg := pre.domain.dOutStrides
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at outNonneg dOutNonneg
  have aligned := pre.domain.aligned
  have zero : (0 : Int) % 8 = 0 := rfl
  have out : l.index l.call.arguments.outStrides t % 8 = 0 := by
    unfold Launch.index Select.Call.arguments
    cases l.call.packed <;> exact divisible _ _ _ _ _ _ (by first | exact outNonneg.1.2 | exact zero)
      outNonneg.2.1.2 outNonneg.2.2.2
  have dOut : l.index l.call.arguments.dOutStrides t % 8 = 0 := by
    unfold Launch.index Select.Call.arguments
    cases l.call.packed <;> exact divisible _ _ _ _ _ _ (by first | exact dOutNonneg.1.2 | exact zero)
      dOutNonneg.2.1.2 dOutNonneg.2.2.2
  unfold Launch.outAddress Launch.dOutAddress
  omega

end Shape

end AMDGPU.AITER.BwdPreprocess.Addresses
