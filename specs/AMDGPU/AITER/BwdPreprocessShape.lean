import AMDGPU.AITER.BwdPreprocessTreeSound
import Mathlib.Tactic.Positivity

/-!
A launch in the served part of the domain, seen from one workgroup of a code object. `Shape.of` gives the
shape that belongs to a variant and a config, and `seen_of_pre` derives from the preconditions of the
specification what the checks of a code object assume: the arguments in the kernarg segment, the mask, and
the places of the rows in memory.
-/

namespace AMDGPU.AITER.BwdPreprocess.Addresses

open Symbolic Symbolic.Checked
open _root_.AMDGPU.AITER.BwdPreprocess.Shared (Launch)
open _root_.AMDGPU.AITER.BwdPreprocess.Common (read_of_bytes)
open _root_.AMDGPU.AITER.BwdPreprocess.Select

namespace Shape

/-- The shape of a code object for a variant and a config. -/
def of (variant : Variant) (config : Config) (preloaded : Nat) (wide : Nat := 0) : Shape :=
  let flags : Bool × Bool × Bool × Bool × Bool := match variant.lengths with
    | .single => (false, true, true, true, false)
    | .oneQuery => (false, false, true, true, false)
    | .general => (false, false, false, false, false)
    | .multiple => (false, false, false, false, true)
    | .packed oneRow oneLongest _ => (true, false, oneRow, oneLongest, false)
  ⟨config.numWarps, config.preBlock, variant.headDim.value, flags.1, flags.2.1, flags.2.2.1, flags.2.2.2.1,
    flags.2.2.2.2, preloaded, wide⟩

/-- Offset and size of stride `k` of the inputs. -/
def stride (s : Shape) (k : Nat) : Nat × Nat := (4 * s.position (6 + k), if s.wide.testBit k then 8 else 4)

/-- Offset and size of the arguments that the code uses. -/
def kernargs (s : Shape) : List (Nat × Nat) :=
  [(0, 8), (8, 8), (16, 8), s.stride 0, s.stride 1, s.stride 2, s.stride 3, s.stride 4, s.stride 5] ++
    (if s.oneB then [] else [(4 * s.position 12, 4)]) ++ (if s.oneH then [] else [(4 * s.position s.afterB, 4)]) ++
    (if s.varlen then [(4 * s.position s.offsets, 8)] else []) ++
    (if s.oneLongest then [] else [(4 * s.position s.longest, 4)])

variable {s : Shape} {l : Launch} {g : Ids}

/-- Size and value of an argument that may take 64 bits. -/
def sized (wide : Bool) (value : Int) : Nat × Nat :=
  if wide then (8, (BitVec.ofInt 64 value).toNat) else (4, (BitVec.ofInt 32 value).toNat)

/-- The fields of the call in the order of `kernargs`, with 64 bits for the strides that `wide` names. -/
def fieldsWith (s : Shape) (l : Launch) (wide : Nat) : List (Nat × Nat) :=
  let a := l.call.arguments
  [(8, l.call.out.address), (8, l.call.dOut.address), (8, l.call.delta.address),
      sized (wide.testBit 0) a.outStrides.batch, sized (wide.testBit 1) a.outStrides.head,
      sized (wide.testBit 2) a.outStrides.query, sized (wide.testBit 3) a.dOutStrides.batch,
      sized (wide.testBit 4) a.dOutStrides.head, sized (wide.testBit 5) a.dOutStrides.query] ++
    (if s.oneB then [] else [sized false a.deltaBatch]) ++ (if s.oneH then [] else [sized false a.deltaHead]) ++
    (l.call.packed.map fun packed => (8, packed.2.address)).toList ++
    (if s.oneLongest then [] else [sized false a.longest])

def fields (s : Shape) (l : Launch) : List (Nat × Nat) := s.fieldsWith l s.wide

/-- The call agrees with the flags of the shape. -/
structure Flags (s : Shape) (call : Call) : Prop where
  varlen : s.varlen = call.packed.isSome
  oneB : s.oneB = true ↔ call.arguments.deltaBatch = 1
  oneH : s.oneH = true ↔ call.arguments.deltaHead = 1
  oneLongest : s.oneLongest = true ↔ call.arguments.longest = 1
  blocks : s.blocks = true → s.varlen = false ∧ call.arguments.longest % 16 = 0
  headDim : s.headDim = call.headDim

theorem one_iff (value : Int) : IntKind.of value = .one ↔ value = 1 := by
  unfold IntKind.of
  split
  · simp_all
  · split <;> simp_all

theorem divisible_of {value : Int} (h : IntKind.of value = .int32 true) : value % 16 = 0 := by
  unfold IntKind.of at h
  split at h
  · cases h
  · split at h
    · simpa using h
    · cases h

theorem headDim_of {value : Nat} {headDim : HeadDim} (h : headDim? value = some headDim) :
    headDim.value = value := by
  unfold headDim? at h
  split at h
  · rename_i same; cases h; exact same.symm
  split at h
  · rename_i same; cases h; exact same.symm
  split at h
  · rename_i same; cases h; exact same.symm
  split at h
  · rename_i same; cases h; exact same.symm
  · cases h

theorem flags_of {call : Call} {variant : Variant} {config : Config} {preloaded wide : Nat}
    (selects : select call = some variant) (positive : 0 < call.heads ∧ 0 < call.longest) :
    (of variant config preloaded wide).Flags call := by
  unfold select at selects
  obtain ⟨headDim, head, rfl⟩ := Option.map_eq_some_iff.mp selects
  have head := headDim_of head
  unfold Call.lengths
  cases packed : call.packed with
  | some value =>
    obtain ⟨rows, offsets⟩ := value
    have zero : call.arguments.deltaBatch = 0 := by unfold Call.arguments; rw [packed]
    refine ⟨rfl.trans (by rw [packed]; rfl), ?_, ?_, ?_, ?_, head⟩
    · rw [zero]; simp [of]
    · rw [← one_iff]; simp [of]
    · rw [← one_iff]; simp [of]
    · simp [of]
  | none =>
    have args : call.arguments.deltaBatch = call.heads * call.longest ∧
        call.arguments.deltaHead = call.longest ∧ call.arguments.longest = call.longest := by
      unfold Call.arguments; rw [packed]; exact ⟨rfl, rfl, rfl⟩
    have both : call.arguments.deltaBatch = 1 → call.arguments.longest = 1 := by
      intro h
      rw [args.1] at h
      rw [args.2.2]
      have : call.heads * call.longest = 1 := by exact_mod_cast h
      exact_mod_cast Nat.eq_one_of_mul_eq_one_left this
    have same : call.arguments.deltaHead = call.arguments.longest := by rw [args.2.1, args.2.2]
    dsimp only
    split
    · rename_i one
      have one := (one_iff _).mp one
      exact ⟨by rw [packed]; rfl, by simp [of, one], by simp [of, same, both one], by simp [of, both one],
        by simp [of], head⟩
    · rename_i more
      have more : ¬call.arguments.deltaBatch = 1 := fun h => more ((one_iff _).mpr h)
      split
      · rename_i one
        have one := (one_iff _).mp one
        exact ⟨by rw [packed]; rfl, by simp [of, more], by simp [of, same, one], by simp [of, one],
          by simp [of], head⟩
      · rename_i more'
        have more' : ¬call.arguments.longest = 1 := fun h => more' ((one_iff _).mpr h)
        split
        · rename_i even
          exact ⟨by rw [packed]; rfl, by simp [of, more], by simp [of, same, more'], by simp [of, more'],
            fun _ => ⟨rfl, divisible_of even.2.2⟩, head⟩
        · exact ⟨by rw [packed]; rfl, by simp [of, more], by simp [of, same, more'], by simp [of, more'],
            by simp [of], head⟩

/-- The strides of the inputs are no constants of the code. -/
theorem strides_kept {call : Call} (domain : InDomain call) :
    ∀ value ∈ [call.arguments.outStrides.batch, call.arguments.outStrides.head, call.arguments.outStrides.query,
      call.arguments.dOutStrides.batch, call.arguments.dOutStrides.head, call.arguments.dOutStrides.query],
      0 ≤ value ∧ value ≠ 1 := by
  have out := domain.outStrides
  have dOut := domain.dOutStrides
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at out dOut
  unfold Call.arguments
  cases call.packed <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] <;> omega

theorem testBit_wideBits : ∀ (values : List Int) (k : Nat),
    (wideBits values).testBit k = (values[k]?.any fun value => decide (2 ^ 31 ≤ value))
  | [], _ => by simp [wideBits]
  | value :: rest, 0 => by
    rw [wideBits, Nat.testBit_zero, List.getElem?_cons_zero, Option.any_some]
    congr 1
    by_cases wide : 2 ^ 31 ≤ value
    · rw [if_pos wide]; simp only [wide, eq_iff_iff, iff_true]; omega
    · rw [if_neg wide]; simp only [wide, eq_iff_iff, iff_false]; omega
  | value :: rest, k + 1 => by
    rw [List.getElem?_cons_succ, ← testBit_wideBits rest k, Nat.testBit_succ]
    congr 1
    rw [show wideBits (value :: rest) = (if 2 ^ 31 ≤ value then 1 else 0) + 2 * wideBits rest from rfl]
    split <;> omega

/-- A stride that is not compiled in takes 64 bits from `2^31` on. -/
theorem integer_stride {value : Int} (kept : 0 ≤ value ∧ value ≠ 1) :
    Launch.integer value = some (sized (decide (2 ^ 31 ≤ value)) value) := by
  unfold Launch.integer IntKind.of
  rw [if_neg kept.2]
  by_cases wide : 2 ^ 31 ≤ value
  · rw [if_neg (by omega), decide_eq_true wide]; rfl
  · rw [if_pos (by omega), decide_eq_false wide]; rfl

theorem integer_length {value : Int} (fits : -2 ^ 31 ≤ value ∧ value < 2 ^ 31) :
    Launch.integer value = if value = 1 then none else some (sized false value) := by
  unfold Launch.integer IntKind.of
  by_cases one : value = 1
  · rw [if_pos one, if_pos one]
  · rw [if_neg one, if_neg one, if_pos fits]; rfl

theorem fields_eq (flags : s.Flags l.call) (domain : InDomain l.call) (fit : l.call.arguments.LengthsFit) :
    l.fields = s.fieldsWith l l.call.wide := by
  have kept := strides_kept domain
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at kept
  obtain ⟨a, b, c, d, e, f⟩ := kept
  have bit (k : Nat) := testBit_wideBits l.call.arguments.strides k
  unfold Arguments.LengthsFit at fit
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at fit
  obtain ⟨fitB, fitH, fitL⟩ := fit
  have oneB := flags.oneB
  have oneH := flags.oneH
  have oneLongest := flags.oneLongest
  unfold Launch.fields Shape.fieldsWith
  dsimp only
  have bits : l.call.wide.testBit 0 = decide (2 ^ 31 ≤ l.call.arguments.outStrides.batch) ∧
      l.call.wide.testBit 1 = decide (2 ^ 31 ≤ l.call.arguments.outStrides.head) ∧
      l.call.wide.testBit 2 = decide (2 ^ 31 ≤ l.call.arguments.outStrides.query) ∧
      l.call.wide.testBit 3 = decide (2 ^ 31 ≤ l.call.arguments.dOutStrides.batch) ∧
      l.call.wide.testBit 4 = decide (2 ^ 31 ≤ l.call.arguments.dOutStrides.head) ∧
      l.call.wide.testBit 5 = decide (2 ^ 31 ≤ l.call.arguments.dOutStrides.query) :=
    ⟨bit 0, bit 1, bit 2, bit 3, bit 4, bit 5⟩
  rw [bits.1, bits.2.1, bits.2.2.1, bits.2.2.2.1, bits.2.2.2.2.1, bits.2.2.2.2.2]
  simp only [List.filterMap_cons, List.filterMap_nil, integer_stride a, integer_stride b, integer_stride c,
    integer_stride d, integer_stride e, integer_stride f, integer_length fitB, integer_length fitH,
    integer_length fitL, List.cons_append, List.nil_append]
  by_cases hB : l.call.arguments.deltaBatch = 1 <;> by_cases hH : l.call.arguments.deltaHead = 1 <;>
    by_cases hL : l.call.arguments.longest = 1 <;>
    simp [hB, hH, hL, oneB.mpr, oneH.mpr, oneLongest.mpr, Bool.eq_false_iff.mpr (mt oneB.mp _),
      Bool.eq_false_iff.mpr (mt oneH.mp _), Bool.eq_false_iff.mpr (mt oneLongest.mp _)]

/-! ### Arguments -/

/-- The kernarg segment holds the fields at the offsets of `kernargs`. -/
def Holds (s : Shape) (l : Launch) : Prop :=
  ∀ (j size value offset : Nat), (s.fields l)[j]? = some (size, value) → s.kernargs[j]? = some (offset, size) →
    ∀ k < size, (l.memory (l.kernarg.toNat + offset + k)).toNat = value / 2 ^ (8 * k) % 2 ^ 8

/-- The sizes of the arguments of the code object are those that the call passes. -/
theorem wide_of_passed {kernargs hidden : List (Nat × Nat)} (passed : l.Passed kernargs)
    (same : kernargs = s.kernargs ++ hidden) (fields : l.fields = s.fieldsWith l l.call.wide) :
    s.fieldsWith l l.call.wide = s.fields l := by
  have sizes := passed.1
  rw [fields, same] at sizes
  have size (wide : Bool) (value : Int) : (sized wide value).1 = if wide then 8 else 4 := by cases wide <;> rfl
  simp only [Shape.kernargs, Shape.fieldsWith, stride, List.map_append, List.map_cons, List.map_nil, size,
    List.cons_append, List.nil_append, List.cons.injEq, true_and] at sizes
  obtain ⟨a, b, c, d, e, f, -⟩ := sizes
  have bit {x y : Bool} (h : (if x then 8 else 4) = if y then 8 else 4) : y = x := by
    cases x <;> cases y <;> simp_all
  unfold Shape.fields Shape.fieldsWith
  rw [bit a, bit b, bit c, bit d, bit e, bit f]

theorem holds_of {kernargs hidden : List (Nat × Nat)} (passed : l.Passed kernargs)
    (same : kernargs = s.kernargs ++ hidden) (flags : s.Flags l.call) (domain : InDomain l.call)
    (fit : l.call.arguments.LengthsFit) : s.Holds l := by
  intro j size value offset field arg k small
  have fields := fields_eq flags domain fit
  have := passed.2 ((size, value), (offset, size)) (List.mem_iff_getElem?.mpr ⟨j, by
    rw [List.getElem?_zip_eq_some, fields, wide_of_passed passed same fields, same]
    exact ⟨field, (List.getElem?_append_left (List.getElem?_eq_some_iff.mp arg).1).trans arg⟩⟩) k small
  exact this

theorem Holds.integer (holds : s.Holds l) {j index : Nat} {value : Word}
    (field : (s.fields l)[j]? = some (4, value.toNat)) (arg : s.kernargs[j]? = some (4 * index, 4)) :
    dword l index = value := by
  refine read_of_bytes fun k small => ?_
  apply BitVec.eq_of_toNat_eq
  rw [holds j 4 value.toNat _ field arg k small, wordByte, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

theorem Holds.halves (holds : s.Holds l) {j index value : Nat}
    (field : (s.fields l)[j]? = some (8, value)) (arg : s.kernargs[j]? = some (4 * index, 8)) :
    (dword l index).toNat = value % 2 ^ 32 ∧ (dword l (index + 1)).toNat = value / 2 ^ 32 % 2 ^ 32 := by
  have byte := holds j 8 value _ field arg
  constructor
  · unfold dword
    rw [Common.toNat_read, byte 3 (by omega), byte 2 (by omega), byte 1 (by omega),
      show l.kernarg.toNat + 4 * index = l.kernarg.toNat + 4 * index + 0 from rfl, byte 0 (by omega)]
    omega
  · unfold dword
    rw [Common.toNat_read, show l.kernarg.toNat + 4 * (index + 1) + 3 = l.kernarg.toNat + 4 * index + 7 by omega,
      show l.kernarg.toNat + 4 * (index + 1) + 2 = l.kernarg.toNat + 4 * index + 6 by omega,
      show l.kernarg.toNat + 4 * (index + 1) + 1 = l.kernarg.toNat + 4 * index + 5 by omega,
      show l.kernarg.toNat + 4 * (index + 1) = l.kernarg.toNat + 4 * index + 4 by omega,
      byte 7 (by omega), byte 6 (by omega), byte 5 (by omega), byte 4 (by omega)]
    omega

theorem Holds.address (holds : s.Holds l) {j index value : Nat} (below : value < 2 ^ 64)
    (field : (s.fields l)[j]? = some (8, value)) (arg : s.kernargs[j]? = some (4 * index, 8)) :
    (pair (dword l index) (dword l (index + 1))).toNat = value := by
  obtain ⟨low, high⟩ := holds.halves field arg
  rw [pair_toNat, low, high]
  omega

/-- The low dword of a stride is the stride in 32 bits, whatever its size. -/
theorem Holds.stride (holds : s.Holds l) {k : Nat} {value : Int}
    (field : (s.fields l)[3 + k]? = some (sized (s.wide.testBit k) value))
    (arg : s.kernargs[3 + k]? = some (s.stride k)) : s.word l (6 + k) = BitVec.ofInt 32 value := by
  unfold Shape.stride at arg
  unfold sized at field
  unfold word
  cases wide : s.wide.testBit k with
  | false => rw [wide] at field arg; exact holds.integer field arg
  | true =>
    rw [wide] at field arg
    apply BitVec.eq_of_toNat_eq
    rw [(holds.halves field arg).1, BitVec.toNat_ofInt, BitVec.toNat_ofInt]
    push_cast
    omega

theorem position_pointer {index : Nat} (small : index < 6) : s.position index = index := by
  unfold position; exact if_pos (.inr small)

theorem word_pointer {index : Nat} (small : index < 6) : s.word l index = dword l index := by
  unfold word; rw [position_pointer small]

theorem position_offsets (varlen : s.varlen = true) :
    s.position (s.offsets + 1) = s.position s.offsets + 1 := by
  have late : 12 ≤ s.offsets := by unfold offsets afterH afterB; split <;> split <;> omega
  unfold position
  by_cases narrow : s.wide = 0
  · rw [if_pos (.inl narrow), if_pos (.inl narrow)]
  · have far {index : Nat} (high : 12 ≤ index) : ¬(s.wide = 0 ∨ index < 6) := fun h =>
      h.elim narrow fun low => by omega
    rw [if_neg (far (by omega)), if_neg (far late), if_neg (Nat.not_lt.mpr (Nat.le_succ_of_le late)),
      if_neg (Nat.not_lt.mpr late)]
    dsimp only
    rw [if_pos ⟨varlen, by omega⟩, if_pos ⟨varlen, le_refl _⟩]
    omega

/-- The arguments of the call are where the shape says. -/
theorem describes_of (holds : s.Holds l) (flags : s.Flags l.call) (batch : g.batch < l.call.batch)
    (head : g.head < l.call.heads) (below : ∀ packed ∈ l.call.packed, packed.2.address < 2 ^ 64) :
    Describes s l g := by
  have oneB := flags.oneB
  have oneH := flags.oneH
  have oneLongest := flags.oneLongest
  have varlen := flags.varlen
  have longest : l.call.arguments.longest = l.call.longest := by unfold Call.arguments; split <;> rfl
  refine ⟨batch, head, varlen, ⟨holds.stride (k := 0) rfl rfl, holds.stride (k := 1) rfl rfl,
    holds.stride (k := 2) rfl rfl⟩, ⟨holds.stride (k := 3) rfl rfl, holds.stride (k := 4) rfl rfl,
    holds.stride (k := 5) rfl rfl⟩, ⟨?_, ?_⟩, fun dense => ?_, fun packed isPacked => ?_⟩
  · unfold given
    cases one : s.oneB with
    | true => rw [oneB.mp one]; rfl
    | false => exact holds.integer (j := 9) (by simp [fields, fieldsWith, sized, one]) (by simp [kernargs, one])
  · unfold given
    cases one : s.oneH with
    | true => rw [oneH.mp one]; rfl
    | false =>
      cases first : s.oneB with
      | true => exact holds.integer (j := 9) (by simp [fields, fieldsWith, sized, one, first]) (by simp [kernargs, one, first])
      | false => exact holds.integer (j := 10) (by simp [fields, fieldsWith, sized, one, first]) (by simp [kernargs, one, first])
  · unfold given
    have none : l.call.packed = none := by
      rw [dense] at varlen; simpa using varlen.symm
    have single : (l.call.arguments.deltaBatch = 1 → l.call.arguments.longest = 1) ∧
        (l.call.arguments.deltaHead = 1 → l.call.arguments.longest = 1) := by
      unfold Call.arguments
      rw [none]
      dsimp only
      refine ⟨fun h => ?_, fun h => h⟩
      have : l.call.heads * l.call.longest = 1 := by exact_mod_cast h
      exact_mod_cast Nat.eq_one_of_mul_eq_one_left this
    rw [← longest]
    cases one : s.oneLongest with
    | true => rw [oneLongest.mp one]; rfl
    | false =>
      have two : s.oneB = false ∧ s.oneH = false := ⟨Bool.eq_false_iff.mpr fun h => by
          have := oneB.mp h; exact Bool.eq_false_iff.mp one (oneLongest.mpr (single.1 this)),
        Bool.eq_false_iff.mpr fun h => by
          have := oneH.mp h; exact Bool.eq_false_iff.mp one (oneLongest.mpr (single.2 this))⟩
      exact holds.integer (j := 11) (by simp [fields, fieldsWith, sized, one, two, none]) (by simp [kernargs, one, two, dense])
  · have isTrue : s.varlen = true := by rw [varlen, isPacked]; rfl
    have less := below packed isPacked
    have isPacked := Option.mem_def.mp isPacked
    unfold word
    rw [position_offsets isTrue]
    cases first : s.oneB <;> cases second : s.oneH
    · exact holds.address (j := 11) less (by simp [fields, fieldsWith, first, second, isPacked])
        (by simp [kernargs, first, second, isTrue])
    · exact holds.address (j := 10) less (by simp [fields, fieldsWith, first, second, isPacked])
        (by simp [kernargs, first, second, isTrue])
    · exact holds.address (j := 10) less (by simp [fields, fieldsWith, first, second, isPacked])
        (by simp [kernargs, first, second, isTrue])
    · exact holds.address (j := 9) less (by simp [fields, fieldsWith, first, second, isPacked])
        (by simp [kernargs, first, second, isTrue])

/-! ### Rows in memory -/

/-- One workgroup of a launch as the checks of a code object see it. -/
structure Seen (s : Shape) (l : Launch) (g : Ids) : Prop where
  describes : Describes s l g
  rows : Rows s l g
  after : s.afterH < 100
  batch : g.batch < 2 ^ 16
  offsets : s.varlen = true → ∃ packed ∈ l.call.packed, s.rows l g = packed.2.address + 4 * g.batch ∧
    packed.2.address + packed.2.storageBytes ≤ 2 ^ 48 ∧ 4 * (l.call.batch + 1) ≤ packed.2.storageBytes
  active : ∀ m < s.preBlock, Active s l g m ↔ l.Active (rowOf (s := s) (g := g) m)
  out : ∀ m < s.preBlock, Active s l g m → ∃ offset, InputRow s l g 0 m offset (l.outAddress (rowOf (s := s) (g := g) m))
  dOut : ∀ m < s.preBlock, Active s l g m → ∃ offset, InputRow s l g 2 m offset (l.dOutAddress (rowOf (s := s) (g := g) m))
  delta : ∀ m < s.preBlock, Active s l g m → (4 * s.deltaIndex l g m).toNat + 4 ≤ records ∧
    (pair (s.word l 4) (s.word l 5 &&& 0xffff)).toNat + (4 * s.deltaIndex l g m).toNat =
      l.deltaAddress (rowOf (s := s) (g := g) m)

variable {kernargs : List (Nat × Nat)} {kernargBytes : Nat}

/-- The lengths of the sequences fit 32 bits. -/
theorem length_fits (pre : l.Pre kernargs kernargBytes) {b : Nat} (batch : b < l.call.batch) :
    0 ≤ l.length b ∧ l.length b ≤ l.call.longest ∧ 0 ≤ l.offset b ∧
      ∀ packed ∈ l.call.packed, l.offset b + l.length b ≤ packed.1 := by
  unfold Launch.length
  cases packed : l.call.packed with
  | none => unfold Launch.offset; rw [packed]; simp
  | some value =>
    have here := (pre.offsets value (by rw [packed]; rfl)).2 b batch
    dsimp only
    refine ⟨by omega, by omega, by omega, fun other same => ?_⟩
    cases same
    omega

theorem longest_fits (pre : l.Pre kernargs kernargBytes) : l.call.longest < 2 ^ 31 := by
  have := pre.domain.lengths.1
  omega

/-- A sum of three strides stays below that of the last row. -/
theorem index_le {a b c a' b' c' x y z : Int} (nonneg : 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z) (low : 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c)
    (high : a ≤ a' ∧ b ≤ b' ∧ c ≤ c') : 0 ≤ a * x + b * y + c * z ∧
      a * x + b * y + c * z ≤ a' * x + b' * y + c' * z := by
  have := Int.mul_nonneg low.1 nonneg.1
  have := Int.mul_nonneg low.2.1 nonneg.2.1
  have := Int.mul_nonneg low.2.2 nonneg.2.2
  have := Int.mul_le_mul_of_nonneg_right high.1 nonneg.1
  have := Int.mul_le_mul_of_nonneg_right high.2.1 nonneg.2.1
  have := Int.mul_le_mul_of_nonneg_right high.2.2 nonneg.2.2
  omega

/-- An active row of an input lies in the storage. -/
theorem index_inside (pre : l.Pre kernargs kernargBytes) {t : Launch.Row} (active : l.Active t)
    {pointer : Pointer} {given strides : Strides} (holds : l.call.Holds pointer given)
    (nonneg : 0 ≤ given.batch ∧ 0 ≤ given.head ∧ 0 ≤ given.query)
    (same : strides = if l.call.packed.isSome then { given with batch := 0 } else given) :
    0 ≤ l.index strides t ∧ 2 * (l.index strides t + l.call.headDim) ≤ pointer.storageBytes := by
  obtain ⟨batch, head, query⟩ := active
  obtain ⟨-, long, start, inside⟩ := length_fits pre batch
  unfold Launch.index
  unfold Call.Holds at holds
  cases packed : l.call.packed with
  | none =>
    rw [packed] at holds same
    cases same
    have zero : l.offset t.batch = 0 := by unfold Launch.offset; rw [packed]
    have := index_le (a := t.batch) (b := t.head) (c := l.offset t.batch + t.query) (a' := l.call.batch - 1)
      (b' := l.call.heads - 1) (c' := l.call.longest - 1) nonneg (by omega) (by omega)
    dsimp only at holds
    simp only [Option.isSome_none, Bool.false_eq_true, if_false]
    omega
  | some value =>
    obtain ⟨rows, offsets⟩ := value
    rw [packed] at holds same
    cases same
    have inside := inside _ (by rw [packed]; rfl)
    dsimp only at inside holds
    have := index_le (x := 0) (a := t.batch) (b := t.head) (c := l.offset t.batch + t.query)
      (a' := t.batch) (b' := l.call.heads - 1) (c' := rows - 1) ⟨by omega, nonneg.2⟩ (by omega) (by omega)
    have := holds (by omega)
    simp only [Option.isSome_some, if_true]
    omega

/-- An active entry lies in `Delta`. -/
theorem delta_inside (pre : l.Pre kernargs kernargBytes) {t : Launch.Row} (active : l.Active t) :
    0 ≤ l.deltaIndex t ∧ 4 * (l.deltaIndex t + 1) ≤ l.call.delta.storageBytes := by
  obtain ⟨batch, head, query⟩ := active
  obtain ⟨-, long, start, inside⟩ := length_fits pre batch
  rw [pre.domain.allocated]
  unfold Launch.deltaIndex Call.deltaElements Call.arguments
  cases packed : l.call.packed with
  | none =>
    have zero : l.offset t.batch = 0 := by unfold Launch.offset; rw [packed]
    dsimp only
    have one := index_le (x := l.call.heads * l.call.longest) (y := l.call.longest) (z := 1) (a := t.batch)
      (b := t.head) (c := l.offset t.batch + t.query) (a' := l.call.batch - 1) (b' := l.call.heads - 1)
      (c' := l.call.longest - 1) ⟨by positivity, by positivity, by omega⟩ (by omega) (by omega)
    push_cast at one ⊢
    have total : ((l.call.batch : Int) - 1) * (l.call.heads * l.call.longest) +
        (l.call.heads - 1) * l.call.longest + (l.call.longest - 1) * 1 + 1 =
          l.call.batch * l.call.heads * l.call.longest := by ring
    omega
  | some value =>
    obtain ⟨rows, offsets⟩ := value
    have inside := inside _ (by rw [packed]; rfl)
    dsimp only at inside ⊢
    have one := index_le (x := 0) (y := rows) (z := 1) (a := t.batch) (b := t.head)
      (c := l.offset t.batch + t.query) (a' := t.batch) (b' := l.call.heads - 1) (c' := rows - 1)
      ⟨by omega, by omega, by omega⟩ (by omega) (by omega)
    push_cast
    have total : ((l.call.heads : Int) - 1) * rows + (rows - 1) * 1 + 1 = l.call.heads * rows := by ring
    omega

theorem afterH_small : s.afterH < 100 ∧ s.longest < 100 := by
  unfold longest offsets afterH afterB
  constructor <;> split <;> split <;> (try split) <;> omega

/-- The rows of an input for a workgroup. -/
theorem inputRow_of (pre : l.Pre kernargs kernargBytes) (d : Describes s l g) {pointer : Nat}
    {place : Pointer} {given strides : Strides} (first : pointer = 0 ∨ pointer = 2)
    (held : s.word l (Shape.strides pointer) = BitVec.ofInt 32 strides.batch ∧
      s.word l (Shape.strides pointer + 1) = BitVec.ofInt 32 strides.head ∧
      s.word l (Shape.strides pointer + 2) = BitVec.ofInt 32 strides.query)
    (stored : (pair (dword l pointer) (dword l (pointer + 1))).toNat = place.address)
    (small : place.address + place.storageBytes ≤ 2 ^ 48) (limit : place.storageBytes ≤ 2 ^ 31 - 1)
    (holds : l.call.Holds place given) (nonneg : 0 ≤ given.batch ∧ 0 ≤ given.head ∧ 0 ≤ given.query)
    (same : strides = if l.call.packed.isSome then { given with batch := 0 } else given)
    (headDim : s.headDim = l.call.headDim) (wide : 0 < s.headDim) {m : Nat}
    (active : l.Active (rowOf (s := s) (g := g) m)) :
    InputRow s l g pointer m (2 * (l.index strides (rowOf (s := s) (g := g) m)).toNat)
      (place.address + 2 * (l.index strides (rowOf (s := s) (g := g) m)).toNat) := by
  obtain ⟨positive, inside⟩ := index_inside pre active holds nonneg same
  rw [← headDim] at inside
  rw [← word_pointer (s := s) (by omega), ← word_pointer (s := s) (by omega)] at stored
  refine ⟨fun k less => input_address d strides held positive (storage := place.storageBytes) (by omega) limit,
    by omega, ?_⟩
  rw [base_value (pointer := BitVec.ofNat 64 place.address) (by rw [BitVec.toNat_ofNat]; omega)
    (BitVec.eq_of_toNat_eq (by rw [stored, BitVec.toNat_ofNat]; omega)), BitVec.toNat_ofNat]
  omega

/-- **Every workgroup of a served launch is as the checks assume.** -/
theorem seen_of_pre {variant : Variant} {config : Config} {target : Target} {preloaded wide : Nat}
    {hidden : List (Nat × Nat)} (pre : l.Pre kernargs kernargBytes) (limit : l.Within2GB)
    (selects : select l.call = some variant) (listed : config ∈ allConfigs target)
    (args : kernargs = (of variant config preloaded wide).kernargs ++ hidden)
    (x : g.x < (l.grid config.preBlock).x) (batch : g.batch < l.call.batch) (head : g.head < l.call.heads) :
    Seen (of variant config preloaded wide) l g := by
  have flags := flags_of (config := config) (preloaded := preloaded) (wide := wide) selects pre.domain.grid.2
  have block : (of variant config preloaded wide).preBlock = 64 ∨ (of variant config preloaded wide).preBlock = 128 := by
    change config.preBlock = 64 ∨ config.preBlock = 128
    cases target <;> simp only [allConfigs, List.mem_cons, List.not_mem_nil, or_false] at listed <;>
      rcases listed with rfl | rfl | rfl | rfl <;> decide
  change g.x < (l.call.longest + config.preBlock - 1) / config.preBlock at x
  generalize shape : of variant config preloaded wide = s at *
  have samePre : config.preBlock = s.preBlock := by rw [← shape]; rfl
  rw [samePre] at x
  have holds := holds_of pre.passed args flags pre.domain.toInDomain pre.fit
  have addresses := pre.addresses
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at addresses
  have atOut := addresses l.call.out (by simp)
  have atDOut := addresses l.call.dOut (by simp)
  have atDelta := addresses l.call.delta (by simp)
  have atOffsets : ∀ packed ∈ l.call.packed, packed.2.address + packed.2.storageBytes ≤ 2 ^ 48 :=
    fun packed isPacked => addresses packed.2 (.inr (by simp [Option.mem_def.mp isPacked]))
  have d : Describes s l g := describes_of holds flags batch head fun packed isPacked => by
    have := atOffsets packed isPacked; omega
  have longest := longest_fits pre
  have numbered : g.x * s.preBlock + s.preBlock ≤ 2 ^ 31 := by
    rcases block with same | same <;> rw [same] at x ⊢ <;> omega
  have fits := length_fits pre batch
  have active : ∀ m < s.preBlock, Active s l g m ↔ l.Active (rowOf (s := s) (g := g) m) := fun m row =>
    active_launch d (by omega) ⟨fits.1, by have := fits.2.1; omega⟩
  have outNonneg := pre.domain.outStrides
  have dOutNonneg := pre.domain.dOutStrides
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at outNonneg dOutNonneg
  have positive : 0 < s.headDim := by have := pre.domain.headDim; rw [flags.headDim]; omega
  have sameOut : l.call.arguments.outStrides =
      if l.call.packed.isSome then { l.call.outStrides with batch := 0 } else l.call.outStrides := by
    unfold Call.arguments; cases l.call.packed <;> rfl
  have sameDOut : l.call.arguments.dOutStrides =
      if l.call.packed.isSome then { l.call.dOutStrides with batch := 0 } else l.call.dOutStrides := by
    unfold Call.arguments; cases l.call.packed <;> rfl
  exact {
    describes := d
    rows := {
      longest := afterH_small.2
      numbered
      blocks := fun blocks => by
        obtain ⟨dense, even⟩ := flags.blocks blocks
        refine ⟨by omega, ?_⟩
        have none : l.call.packed = none := by
          have := flags.varlen; rw [dense] at this; simpa using this.symm
        have same : l.call.arguments.longest = l.call.longest := by unfold Call.arguments; rw [none]
        unfold rowCount
        rw [if_neg (by simp [dense]), d.longest dense, BitVec.toInt_ofInt]
        rw [same] at even
        have : ((l.call.longest : Int)).bmod (2 ^ 32) = l.call.longest :=
          Int.bmod_eq_of_le (by omega) (by omega)
        rw [this]
        exact even }
    after := afterH_small.1
    batch := batch.trans pre.domain.gridLimit.1
    offsets := fun packed => by
      rw [flags.varlen] at packed
      obtain ⟨value, isPacked⟩ := Option.isSome_iff_exists.mp packed
      have isPacked := Option.mem_def.mpr isPacked
      exact ⟨value, isPacked, by unfold Shape.rows; rw [d.offsets value isPacked], atOffsets value isPacked,
        pre.domain.offsetsHold value isPacked⟩
    active
    out := fun m row on => ⟨_, inputRow_of pre d (.inl rfl) d.out (holds.address (j := 0) (by omega) rfl rfl)
      atOut limit.1 pre.domain.outHolds ⟨outNonneg.1.1, outNonneg.2.1.1, outNonneg.2.2.1⟩ sameOut
      flags.headDim positive ((active m row).mp on)⟩
    dOut := fun m row on => ⟨_, inputRow_of pre d (.inr rfl) d.dOut (holds.address (j := 1) (by omega) rfl rfl)
      atDOut limit.2.1 pre.domain.dOutHolds ⟨dOutNonneg.1.1, dOutNonneg.2.1.1, dOutNonneg.2.2.1⟩ sameDOut
      flags.headDim positive ((active m row).mp on)⟩
    delta := fun m row on => by
      obtain ⟨positive, inside⟩ := delta_inside pre ((active m row).mp on)
      have below := limit.2.2
      have place := delta_address d (m := m) (storage := l.call.delta.storageBytes) positive (by omega) below
      have stored := holds.address (j := 2) (index := 4) (value := l.call.delta.address) (by omega) rfl rfl
      rw [← word_pointer (s := s) (by omega), ← word_pointer (s := s) (by omega)] at stored
      have base := base_value (pointer := BitVec.ofNat 64 l.call.delta.address) (by rw [BitVec.toNat_ofNat]; omega)
        (BitVec.eq_of_toNat_eq (by rw [stored, BitVec.toNat_ofNat]; omega))
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at base
      refine ⟨?_, by rw [base]; exact place⟩
      unfold Launch.deltaAddress at place
      unfold records
      omega }

end Shape

end AMDGPU.AITER.BwdPreprocess.Addresses
