import AMDGPU.AITER.BwdPreprocessSelectProof
import AMDGPU.AITER.BwdPreprocessSplit
import AMDGPU.AITER.BwdPreprocessShape

/-!
The two statements registered for a declaration of the four PTX Goals, and the part of the domain each
one is about. `Served` launches have storages of at most `2^31 - 1` bytes, and `Oversized` ones have a
larger one. `domain_split` proves that the parts are disjoint and together the whole domain, and which
code objects they select.

The refutation says that some oversized launch fails. An oversized launch whose element indices stay
below `2^31` does not wrap, so the refutation cannot hold of each one.

A stride beyond 32 bits is passed in 64 bits, and the launch has a code object of its own for each set of such
strides. In the first part such a stride belongs to a dimension with one element, or the batch has no row.
`wideFor` lists the sets that occur, and `Split.within` says that no launch has another one.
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

/-- The strides that may take 64 bits in the first part, as a set of bits: of batches, heads and queries of
both inputs. -/
def freeBits : Lengths → Nat
  | .single => 0b111111
  | .oneQuery => 0b101101
  | .general | .multiple => 0b011011
  | .packed .. => 0b110110

def wideFor (lengths : Lengths) : List Nat :=
  (List.range 64).filter fun wide => (wide &&& freeBits lengths).beq wide

/-- The parts of the domain of the four PTX Goals. -/
structure Split (l : Launch) : Prop where
  covers : l.Within2GB ∨ l.Oversized
  disjoint : ¬(l.Within2GB ∧ l.Oversized)
  /-- The first statement is about the code objects of `served`, one for each set of wide strides. -/
  within : l.Within2GB → ∃ variant ∈ served, select l.call = some variant ∧ l.call.wide ∈ wideFor variant.lengths
  /-- The second one is about the other code objects of `reachable`. -/
  oversized : l.Oversized → ∃ variant ∈ reachable, variant ∉ served ∧ select l.call = some variant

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

/-- Lengths and the strides of `Delta` fit 32 bits in the first part. -/
theorem lengths_fit {l : Launch} (domain : InPtxDomain l.call) (small : l.call.delta.storageBytes ≤ 2 ^ 31 - 1) :
    l.call.arguments.LengthsFit := by
  have grid := domain.grid
  have lengths := domain.lengths
  rw [domain.allocated] at small
  unfold Call.deltaElements at small
  unfold Arguments.LengthsFit Call.arguments
  cases packing : l.call.packed with
  | none =>
    simp only [packing, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at small ⊢
    have rows : l.call.heads * l.call.longest ≤ l.call.batch * l.call.heads * l.call.longest := by
      rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ grid.1
    have cast : ((l.call.heads * l.call.longest : Nat) : Int) = l.call.heads * l.call.longest := by
      push_cast; rfl
    omega
  | some packed =>
    have rows := lengths.2 packed (by rw [packing]; rfl)
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    omega

/-- Strides outside `free` are below `2^31`. -/
theorem wideBits_free {a b c d e f : Int} {free : Nat}
    (bounds : ∀ entry ∈ [a, b, c, d, e, f].zipIdx, free.testBit entry.2 = false → entry.1 < 2 ^ 31) :
    wideBits [a, b, c, d, e, f] < 64 ∧ wideBits [a, b, c, d, e, f] &&& free = wideBits [a, b, c, d, e, f] := by
  have bit := Addresses.Shape.testBit_wideBits [a, b, c, d, e, f]
  have small : wideBits [a, b, c, d, e, f] < 64 := by
    unfold wideBits wideBits wideBits wideBits wideBits wideBits wideBits; split_ifs <;> omega
  refine ⟨small, Nat.eq_of_testBit_eq fun k => ?_⟩
  rw [Nat.testBit_and]
  cases isFree : free.testBit k
  · rw [Bool.and_false, bit]
    cases found : [a, b, c, d, e, f][k]? with
    | none => rfl
    | some value =>
      have := bounds (value, k) (List.mk_mem_zipIdx_iff_getElem?.mpr found) isFree
      rw [Option.any_some]
      exact (decide_eq_false (by omega)).symm
  · rw [Bool.and_true]

/-- A stride beyond 32 bits is one that `wideFor` lists. -/
theorem wide_listed {l : Launch} (domain : InPtxDomain l.call) (within : l.Within2GB) :
    l.call.wide ∈ wideFor l.call.lengths := by
  obtain ⟨outSmall, dOutSmall, -⟩ := within
  have grid := domain.grid
  have nonneg {strides : Strides} (each : ∀ s ∈ [strides.batch, strides.head, strides.query],
      0 ≤ s ∧ s % 8 = 0) : 0 ≤ strides.batch ∧ 0 ≤ strides.head ∧ 0 ≤ strides.query := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at each
    exact ⟨each.1.1, each.2.1.1, each.2.2.1⟩
  have out := nonneg domain.outStrides
  have dOut := nonneg domain.dOutStrides
  suffices bounds : ∀ entry ∈ l.call.arguments.strides.zipIdx,
      (freeBits l.call.lengths).testBit entry.2 = false → entry.1 < 2 ^ 31 by
    obtain ⟨small, same⟩ := wideBits_free bounds
    exact List.mem_filter.mpr ⟨List.mem_range.mpr small, Nat.beq_eq.mpr same⟩
  cases packing : l.call.packed with
  | some packed =>
    have lengths : freeBits l.call.lengths = 0b110110 := by
      unfold Call.lengths; rw [packing]; rfl
    rw [lengths]
    unfold Arguments.strides Call.arguments
    rw [packing]
    simp only [List.zipIdx_cons, List.zipIdx_nil, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq]
    exact ⟨fun _ => by norm_num, nofun, nofun, fun _ => by norm_num, nofun, nofun⟩
  | none =>
    have none : ∀ packed ∈ l.call.packed, 0 < packed.1 := by rw [packing]; exact nofun
    have outWide := wide_input grid out none domain.outHolds outSmall
    have dOutWide := wide_input grid dOut none domain.dOutHolds dOutSmall
    simp only [dimensions, packing, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      at outWide dOutWide
    have args : l.call.arguments = ⟨l.call.outStrides, l.call.dOutStrides, l.call.heads * l.call.longest,
        l.call.longest, l.call.longest⟩ := by unfold Call.arguments; rw [packing]
    have lengths : l.call.lengths = if (l.call.heads * l.call.longest : Int) = 1 then .single
        else if (l.call.longest : Int) = 1 then .oneQuery
        else if l.call.outStrides.divisible = false ∧ l.call.dOutStrides.divisible = false ∧
          IntKind.of l.call.longest = .int32 true then .multiple else .general := by
      unfold Call.lengths
      rw [packing, args]
      simp only [of_eq_one]
    rw [lengths, args]
    unfold Arguments.strides
    simp only [List.zipIdx_cons, List.zipIdx_nil, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq]
    split
    · exact ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩
    · rename_i several
      split
      · rename_i one
        have heads : 1 < l.call.heads := by
          rw [one, mul_one] at several; have := grid.2.1; omega
        exact ⟨nofun, fun _ => by omega, nofun, nofun, fun _ => by omega, nofun⟩
      · rename_i more
        have long : 1 < l.call.longest := by have := grid.2.2; omega
        split <;> exact ⟨nofun, nofun, fun _ => by omega, nofun, nofun, fun _ => by omega⟩

theorem domain_split : DomainSplit := by
  refine ⟨fun l domain => ⟨?_, ?_, fun within => ?_, fun large => ?_⟩, ?_⟩
  · rw [oversized_iff]; exact em _
  · rw [oversized_iff]; exact fun both => both.2 both.1
  · obtain ⟨variant, -, selected⟩ := covers.1 _ domain.toInDomain
    refine ⟨variant, (served_exact _ domain _ selected).mpr within, selected, ?_⟩
    have lengths : variant.lengths = l.call.lengths := by
      unfold select at selected
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp selected
      rfl
    rw [lengths]
    exact wide_listed domain within
  · obtain ⟨variant, -, selected⟩ := covers.1 _ domain.toInDomain
    exact ⟨variant, select_reachable domain selected, fun small =>
      (oversized_iff l).mp large ((served_exact _ domain _ selected).mp small), selected⟩
  · intro limit variant abi firmware kernargs num_warps preBlock l start
    constructor
    · intro applies
      by_cases within : l.Within2GB
      · exact .inl { applies with limit := ⟨applies.limit, within⟩ }
      · exact .inr { applies with limit := ⟨applies.limit, (oversized_iff l).mpr within⟩ }
    · rintro (applies | applies) <;> exact { applies with limit := applies.limit.1 }

end AMDGPU.AITER.BwdPreprocess.Shared
