import AMDGPU.AITER.BwdPreprocessSelectProof
import AMDGPU.AITER.BwdPreprocessSplit

/-!
The two statements registered for a declaration of the four PTX Goals, and the part of the domain each
one is about. `Served` launches have storages of at most `2^31 - 1` bytes, and `Oversized` ones have a
larger one. `domain_split` proves that the parts are disjoint and together the whole domain, and which
code objects they select.

The refutation says that some oversized launch fails. An oversized launch whose element indices stay
below `2^31` does not wrap, so the refutation cannot hold of each one.

Launches with an argument beyond 32 bits select code objects that take 64-bit arguments, which are not
captured. `domain_split` lists them: they are oversized, or the argument is the stride of a dimension
of size 1, or the `max_seqlen_q` of a varlen batch, or the batch has no row.
-/

namespace AMDGPU.AITER.BwdPreprocess.Shared

open _root_.AMDGPU.AITER.BwdPreprocess.Select

/-- Some storage has more than `2^31 - 1` bytes. -/
def Launch.Oversized (l : Launch) : Prop :=
  2 ^ 31 - 1 < l.call.out.storageBytes ∨ 2 ^ 31 - 1 < l.call.dOut.storageBytes ∨
    2 ^ 31 - 1 < l.call.delta.storageBytes

/-- Sizes and strides of the dimensions of an input, as the call has them. -/
def dimensions (call : Call) (strides : Strides) : List (Nat × Int) :=
  match call.packed with
  | none => [(call.batch, strides.batch), (call.heads, strides.head), (call.longest, strides.query)]
  | some (rows, _) => [(call.heads, strides.head), (rows, strides.query)]

/-- An argument beyond 32 bits that no element of a tensor depends on. -/
def WideUnused (call : Call) : Prop :=
  (∃ dimension ∈ dimensions call call.outStrides ++ dimensions call call.dOutStrides,
    dimension.1 ≤ 1 ∧ 2 ^ 31 ≤ dimension.2) ∨
  ∃ packed ∈ call.packed, packed.1 = 0 ∨ 2 ^ 31 ≤ call.longest

/-- The parts of the domain of the four PTX Goals. -/
structure Split (l : Launch) : Prop where
  covers : l.Within2GB ∨ l.Oversized
  disjoint : ¬(l.Within2GB ∧ l.Oversized)
  /-- The first statement is about the code objects of `served`. -/
  within : l.call.arguments.Fit → l.Within2GB → ∃ variant ∈ served, select l.call = some variant
  /-- The second one is about the other code objects of `reachable`. -/
  oversized : l.call.arguments.Fit → l.Oversized →
    ∃ variant ∈ reachable, variant ∉ served ∧ select l.call = some variant
  wide : ¬l.call.arguments.Fit → l.Oversized ∨ WideUnused l.call

/-- Whatever property a declaration states, its domain is the union of the two parts. -/
def DomainSplit : Prop :=
  (∀ l : Launch, InPtxDomain l.call → Split l) ∧
  ∀ (limit : Launch → Prop) (variant : Variant) (abi : Lowering.Abi) (firmware : Lowering.Firmware)
    (kernargs : List (Nat × Nat)) (num_warps preBlock : Nat) (l : Launch)
    (start : Machine (l.grid preBlock).Group num_warps),
    Applies limit variant abi firmware kernargs l start ↔
      Applies (fun l => limit l ∧ l.Within2GB) variant abi firmware kernargs l start ∨
      Applies (fun l => limit l ∧ l.Oversized) variant abi firmware kernargs l start

theorem oversized_iff (l : Launch) : l.Oversized ↔ ¬l.Within2GB := by
  unfold Launch.Oversized Launch.Within2GB; omega

/-- A stride beyond 32 bits needs a large storage or a dimension without a second element. -/
theorem wide_input {call : Call} {pointer : Pointer} {strides : Strides} (grid : 0 < call.batch ∧
    0 < call.heads ∧ 0 < call.longest) (nonneg : 0 ≤ strides.batch ∧ 0 ≤ strides.head ∧ 0 ≤ strides.query)
    (some : ∀ packed ∈ call.packed, 0 < packed.1) (holds : call.Holds pointer strides) (small : pointer.storageBytes ≤ 2 ^ 31 - 1) :
    ∀ dimension ∈ dimensions call strides, 2 ^ 31 ≤ dimension.2 → dimension.1 ≤ 1 := by
  obtain ⟨b, h, q⟩ := nonneg
  have term {size : Nat} {stride : Int} (one : 0 < size) (positive : 0 ≤ stride) :
      0 ≤ ((size : Int) - 1) * stride := mul_nonneg (by omega) positive
  have large {size : Nat} {stride : Int} (two : 1 < size) (wide : 2 ^ 31 ≤ stride) :
      2 ^ 31 ≤ ((size : Int) - 1) * stride := by
    have : (1 : Int) ≤ (size : Int) - 1 := by omega
    nlinarith
  unfold Call.Holds at holds
  unfold dimensions
  cases packing : call.packed with
  | none =>
    simp only [packing] at holds ⊢
    have := term grid.1 b; have := term grid.2.1 h; have := term grid.2.2 q
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨fun wide => ?_, fun wide => ?_, fun wide => ?_⟩ <;> by_contra many
    · have := large (Nat.lt_of_not_le many) wide; omega
    · have := large (Nat.lt_of_not_le many) wide; omega
    · have := large (Nat.lt_of_not_le many) wide; omega
  | some packed =>
    obtain ⟨rows, _⟩ := packed
    simp only [packing] at holds ⊢
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    have some : 0 < rows := some _ packing
    have holds := holds some
    have := term grid.2.1 h; have := term some q
    refine ⟨fun wide => ?_, fun wide => ?_⟩ <;> by_contra many
    · have := large (Nat.lt_of_not_le many) wide; omega
    · have := large (Nat.lt_of_not_le many) wide; omega

theorem fit_of_within {l : Launch} (domain : InPtxDomain l.call) (within : l.Within2GB)
    (used : ¬WideUnused l.call) : l.call.arguments.Fit := by
  obtain ⟨outSmall, dOutSmall, deltaSmall⟩ := within
  have grid := domain.grid
  have some : ∀ packed ∈ l.call.packed, 0 < packed.1 := fun packed member =>
    Nat.pos_of_ne_zero fun zero => used (.inr ⟨packed, member, .inl zero⟩)
  have nonneg {strides : Strides} (each : ∀ s ∈ [strides.batch, strides.head, strides.query],
      0 ≤ s ∧ s % 8 = 0) : 0 ≤ strides.batch ∧ 0 ≤ strides.head ∧ 0 ≤ strides.query := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at each
    exact ⟨each.1.1, each.2.1.1, each.2.2.1⟩
  have out := nonneg domain.outStrides
  have dOut := nonneg domain.dOutStrides
  have outWide := wide_input grid out some domain.outHolds outSmall
  have dOutWide := wide_input grid dOut some domain.dOutHolds dOutSmall
  have outFits : ∀ dimension ∈ dimensions l.call l.call.outStrides, dimension.2 < 2 ^ 31 :=
    fun dimension member => Int.lt_of_not_ge fun wide =>
      used (.inl ⟨dimension, List.mem_append_left _ member, outWide _ member wide, wide⟩)
  have dOutFits : ∀ dimension ∈ dimensions l.call l.call.dOutStrides, dimension.2 < 2 ^ 31 :=
    fun dimension member => Int.lt_of_not_ge fun wide =>
      used (.inl ⟨dimension, List.mem_append_right _ member, dOutWide _ member wide, wide⟩)
  rw [domain.allocated] at deltaSmall
  unfold Call.deltaElements at deltaSmall
  unfold Arguments.Fit Call.arguments
  unfold dimensions at outFits dOutFits
  cases packing : l.call.packed with
  | none =>
    simp only [packing, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      at outFits dOutFits deltaSmall ⊢
    have rows : l.call.heads * l.call.longest ≤ l.call.batch * l.call.heads * l.call.longest := by
      rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ grid.1
    have length : l.call.longest ≤ l.call.heads * l.call.longest := Nat.le_mul_of_pos_left _ grid.2.1
    have cast : ((l.call.heads * l.call.longest : Nat) : Int) = l.call.heads * l.call.longest := by
      push_cast; rfl
    omega
  | some packed =>
    obtain ⟨rows, offsets⟩ := packed
    simp only [packing, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      at outFits dOutFits deltaSmall ⊢
    have length : rows ≤ l.call.heads * rows := Nat.le_mul_of_pos_left _ grid.2.1
    have longest : l.call.longest < 2 ^ 31 := Nat.lt_of_not_le fun wide =>
      used (.inr ⟨_, packing, .inr wide⟩)
    omega

theorem domain_split : DomainSplit := by
  refine ⟨fun l domain => ⟨?_, ?_, fun fits within => ?_, fun fits large => ?_, fun wide => ?_⟩, ?_⟩
  · rw [oversized_iff]; exact em _
  · rw [oversized_iff]; exact fun both => both.2 both.1
  · obtain ⟨variant, -, selected⟩ := covers.1 _ domain.toInDomain fits
    exact ⟨variant, (served_exact _ domain fits _ selected).mpr within, selected⟩
  · obtain ⟨variant, -, selected⟩ := covers.1 _ domain.toInDomain fits
    exact ⟨variant, select_reachable domain fits selected, fun small =>
      (oversized_iff l).mp large ((served_exact _ domain fits _ selected).mp small), selected⟩
  · by_contra neither
    rw [not_or, oversized_iff, not_not] at neither
    exact wide (fit_of_within domain neither.1 neither.2)
  · intro limit variant abi firmware kernargs num_warps preBlock l start
    constructor
    · intro applies
      by_cases within : l.Within2GB
      · exact .inl { applies with limit := ⟨applies.limit, within⟩ }
      · exact .inr { applies with limit := ⟨applies.limit, (oversized_iff l).mpr within⟩ }
    · rintro (applies | applies) <;> exact { applies with limit := applies.limit.1 }

end AMDGPU.AITER.BwdPreprocess.Shared
