import AMDGPU.Lowering.Contract.LoweredSpec
import AMDGPU.Lowering.Contract.PlacementSpec

namespace AMDGPU.Lowering.Contract

open Spec

/-! ### Cells and ranges of bytes -/

/-- The cells of `P` are words that fill `count` words from `base`. -/
def Words (P : ℤ → Width → Prop) (base : ℤ) (count : ℕ) : Prop :=
  ∀ a w, P a w ↔ ∃ k : ℤ, 0 ≤ k ∧ k < count ∧ a = base + 4 * k ∧ w = .w32

theorem disjoint_iff {a b : ℤ} {n m : ℕ} (some : 0 < n) (more : 0 < m) :
    Disjoint a n b m ↔ a + n ≤ b ∨ b + m ≤ a := by
  constructor
  · intro free
    have := free (max a b)
    omega
  · intro apart byte
    omega

theorem Words.apart {P Q : ℤ → Width → Prop} {a b : ℤ} {n m : ℕ} (first : Words P a n)
    (second : Words Q b m) (free : ∀ c w d v, P c w → Q d v → Apart c w d v) :
    Disjoint a (4 * n) b (4 * m) := by
  intro byte inside
  have := free _ _ _ _ ((first _ _).mpr ⟨(byte - a) / 4, by omega, by omega, rfl, rfl⟩)
    ((second _ _).mpr ⟨(byte - b) / 4, by omega, by omega, rfl, rfl⟩)
  simp only [Apart, Width.bytes] at this
  omega

theorem Words.kernarg {P : ℤ → Width → Prop} {a : ℤ} {n bytes : ℕ} {L : Dispatch} (cells : Words P a n)
    (free : ∀ c w d v, P c w → KernargCell L (placementAbi bytes) d v → Apart c w d v) :
    Disjoint a (4 * n) L.kernargBase bytes := by
  intro byte inside
  have := free _ _ _ _ ((cells _ _).mpr ⟨(byte - a) / 4, by omega, by omega, rfl, rfl⟩)
    ⟨rfl, (byte - L.kernargBase).toNat, by simp only [placementAbi]; omega, rfl⟩
  simp only [Apart, Width.bytes] at this
  omega

theorem Words.space {P : ℤ → Width → Prop} {a : ℤ} {n : ℕ} (cells : Words P a n) (some : 0 < n)
    (inside : ∀ c w, P c w → Addressable c w) : InSpace a (4 * n) := by
  have low := inside _ _ ((cells _ _).mpr ⟨0, le_rfl, by omega, rfl, rfl⟩)
  have high := inside _ _ ((cells _ _).mpr ⟨n - 1, by omega, by omega, rfl, rfl⟩)
  simp only [Addressable, Width.bytes] at low high
  simp only [InSpace]
  omega

theorem Words.free {P Q : ℤ → Width → Prop} {a b : ℤ} {n m : ℕ} (first : Words P a n)
    (second : Words Q b m) (apart : a + 4 * n ≤ b ∨ b + 4 * m ≤ a) (c : ℤ) (w : Width) (d : ℤ)
    (v : Width) (one : P c w) (two : Q d v) : Apart c w d v := by
  obtain ⟨k, low, high, rfl, rfl⟩ := (first c w).mp one
  obtain ⟨l, low', high', rfl, rfl⟩ := (second d v).mp two
  simp only [Apart, Width.bytes]
  omega

theorem Words.kernargFree {P : ℤ → Width → Prop} {a : ℤ} {n bytes : ℕ} {L : Dispatch}
    (cells : Words P a n) (apart : a + 4 * n ≤ L.kernargBase ∨ L.kernargBase + (bytes : ℤ) ≤ a)
    (c : ℤ) (w : Width) (d : ℤ) (v : Width) (cell : P c w)
    (kernarg : KernargCell L (placementAbi bytes) d v) : Apart c w d v := by
  obtain ⟨k, low, high, rfl, rfl⟩ := (cells c w).mp cell
  obtain ⟨rfl, l, inside, rfl⟩ := kernarg
  simp only [placementAbi] at inside
  simp only [Apart, Width.bytes]
  omega

theorem Words.addressable {P Q : ℤ → Width → Prop} {a : ℤ} {n : ℕ} (cells : Words P a n)
    (space : 0 ≤ a ∧ a + 4 * n ≤ 2 ^ 64) (unread : ∀ c w, ¬Q c w) (c : ℤ) (w : Width) :
    P c w ∨ Q c w → Addressable c w := by
  rintro (cell | cell)
  · obtain ⟨k, low, high, rfl, rfl⟩ := (cells c w).mp cell
    simp only [Addressable, Width.bytes]
    omega
  · exact absurd cell (unread c w)

/-! ### Cells of a view -/

section

variable {T : Type} {binding : Binding} {L : Dispatch} {memory : Memory} {view : TensorLayout T}

theorem pointer_argument {name : String} {offset : ℕ}
    (bound : binding name = some (.kernarg offset (.pointer word))) :
    srcVar (𝕜 := ℚ) binding L name = some (.pointer (address L offset) word) := by
  simp only [srcVar, bound, load_pointer, loadNat_address]

theorem integer_argument {name : String} {offset : ℕ}
    (bound : binding name = some (.kernarg offset (.int .w32 true))) :
    srcVar (𝕜 := ℚ) binding L name = some (.int (signedArgument L offset)) := by
  simp only [srcVar, bound, load_int, loadInt_word, signedArgument]

theorem cellAt_place {i : Index view.shape} {p : ℤ} (placed : view.f_layout.isSome)
    (place : eval (𝕜 := ℚ) binding L memory (elementExpr view i) = some (.pointer p word)) (a : ℤ)
    (w : Width) : CellAt ℚ binding L memory view i a w ↔ a = p ∧ w = .w32 := by
  simp only [CellAt, place]
  constructor
  · rintro ⟨-, target, same, width⟩
    simp only [Option.some.injEq, SrcValue.pointer.injEq] at same
    obtain ⟨rfl, rfl⟩ := same
    exact ⟨rfl, (Option.some.inj width).symm⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨placed, _, rfl, rfl⟩

/-- A word `place` elements after a pointer argument. -/
theorem place_eval {name : String} {offset : ℕ} {place : Layout.Expr} {k : ℤ}
    (bound : binding name = some (.kernarg offset (.pointer word)))
    (value : eval (𝕜 := ℚ) binding L memory place = some (.int k)) :
    eval (𝕜 := ℚ) binding L memory (.add (.var name) place) =
      some (.pointer (address L offset + 4 * k) word) := by
  simp only [eval, value, pointer_argument bound, Option.bind_eq_bind, Option.bind_some,
    SrcValue.add, word, SrcType.width?, Option.map_some, Width.bytes, Nat.cast_ofNat, mul_comm]

theorem no_buffer_cell (unnamed : view.buffer = none) (raw : view.allocated = none) (c : List ℤ)
    (a : ℤ) (w : Width) : ¬BufferCellAt ℚ binding L view c a w := by
  rintro (⟨name, _, _, _, named, _⟩ | ⟨_, _, _, _, given, _⟩)
  · simp [unnamed] at named
  · simp [allocation, raw] at given

theorem buffer_cell {name : String} {offset : ℕ} {dims : List (ℤ × ℤ)}
    (named : view.buffer = some name) (raw : view.allocated = none)
    (bound : binding name = some (.kernarg offset (.pointer word)))
    (sizes : bufferDims ℚ binding L name = some dims) (c : List ℤ) (a : ℤ) (w : Width) :
    BufferCellAt ℚ binding L view c a w ↔
      List.Forall₂ (fun k (dim : ℤ × ℤ) => 0 ≤ k ∧ k < dim.1) c dims ∧
        a = address L offset + 4 * (List.zipWith (fun k (dim : ℤ × ℤ) => k * dim.2) c dims).sum ∧
        w = .w32 := by
  constructor
  · rintro (⟨other, _, _, _, given, pointer, stored, same, inside, place⟩ | ⟨_, _, _, _, given, _⟩)
    · obtain rfl := Option.some.inj (named.symm.trans given)
      rw [pointer_argument bound] at pointer
      simp only [Option.some.injEq, SrcValue.pointer.injEq] at pointer
      obtain ⟨rfl, rfl⟩ := pointer
      obtain rfl := Option.some.inj (sizes.symm.trans same)
      obtain rfl : Width.w32 = w := Option.some.inj stored
      exact ⟨inside, by rw [place, bytes_w32, mul_comm]; rfl, rfl⟩
    · simp [allocation, raw] at given
  · rintro ⟨inside, rfl, rfl⟩
    exact .inl ⟨name, _, _, dims, named, pointer_argument bound, rfl, sizes, inside,
      by rw [bytes_w32, mul_comm]; rfl⟩

/-- A buffer of `n` consecutive words. -/
theorem buffer_words {name : String} {offset n : ℕ} (named : view.buffer = some name)
    (raw : view.allocated = none) (bound : binding name = some (.kernarg offset (.pointer word)))
    (sizes : bufferDims ℚ binding L name = some [((n : ℤ), 1)]) (c : List ℤ) (a : ℤ) (w : Width) :
    BufferCellAt ℚ binding L view c a w ↔
      ∃ k : ℤ, c = [k] ∧ 0 ≤ k ∧ k < n ∧ a = address L offset + 4 * k ∧ w = .w32 := by
  rw [buffer_cell named raw bound sizes]
  constructor
  · rintro ⟨inside, place, stored⟩
    cases inside with
    | @cons k _ _ _ bounds rest =>
      cases rest
      exact ⟨k, rfl, bounds.1, bounds.2, by simpa using place, stored⟩
  · rintro ⟨k, rfl, low, high, place, stored⟩
    exact ⟨.cons ⟨low, high⟩ .nil, by simpa using place, stored⟩

end

/-- Two elements of one-word views at different positions of a list of outputs. -/
theorem same_unit {i j : Unit} : HEq i j := by cases i; cases j; rfl

/-! ### Elements -/

theorem elements_apart_expected : ElementsApartExpected := by
  intro L memory binding y z
  have boundY : binding "Y" = some (.kernarg 0 (.pointer word)) := by decide
  have boundZ : binding "Z" = some (.kernarg 8 (.pointer word)) := by decide
  have boundS : binding "s" = some (.kernarg 16 (.int .w32 true)) := by decide
  let viewY : TensorLayout (Outcome Unit Unit Unit) :=
    { shape := .dim 3 fun _ => .scalar, tensor := fun _ _ => (0 : ℤ), var := fun _ => .var "Y"
      f_layout := some fun i => .mul (.lit (i : ℕ)) (.var "s") }
  let viewZ : TensorLayout (Outcome Unit Unit Unit) := oneWord "Z" (.lit 0)
  have cellY (i : Index viewY.shape) (a : ℤ) (w : Width) :
      CellAt ℚ binding L memory viewY i a w ↔ a = y i.1 ∧ w = .w32 := by
    refine cellAt_place rfl (place_eval boundY ?_) a w
    show eval (𝕜 := ℚ) binding L memory (.mul (.lit _) (.var "s")) = _
    simp only [eval, integer_argument boundS, Option.bind_eq_bind, Option.bind_some, SrcValue.mul]
  have cellZ (i : Index viewZ.shape) (a : ℤ) (w : Width) :
      CellAt ℚ binding L memory viewZ i a w ↔ a = z ∧ w = .w32 := by
    refine (cellAt_place rfl (place_eval (k := 0) boundZ rfl) a w).trans ?_
    simp [z]
  have occupiesY (a : ℤ) (w : Width) :
      Occupies ℚ binding L memory viewY a w ↔ ∃ i, a = y i ∧ w = .w32 := by
    constructor
    · rintro (⟨i, cell⟩ | ⟨c, cell⟩)
      · exact ⟨i.1, (cellY i a w).mp cell⟩
      · exact absurd cell (no_buffer_cell rfl rfl c a w)
    · rintro ⟨i, cell⟩
      exact .inl ⟨⟨i, ()⟩, (cellY _ a w).mpr cell⟩
  have occupiesZ (a : ℤ) (w : Width) :
      Occupies ℚ binding L memory viewZ a w ↔ a = z ∧ w = .w32 := by
    constructor
    · rintro (⟨i, cell⟩ | ⟨c, cell⟩)
      · exact (cellZ i a w).mp cell
      · exact absurd cell (no_buffer_cell rfl rfl c a w)
    · intro cell
      exact .inl ⟨(), (cellZ _ a w).mpr cell⟩
  have readsY (a : ℤ) (w : Width) : ¬ReadCell ℚ binding L memory viewY a w := by
    rintro ⟨⟨i, ⟨⟩⟩, cell⟩
    simp [elementExpr, viewY, entry, cellsRead] at cell
  have readsZ (a : ℤ) (w : Width) : ¬ReadCell ℚ binding L memory viewZ a w := by
    rintro ⟨⟨⟩, cell⟩
    simp [elementExpr, viewZ, oneWord, entry, cellsRead] at cell
  have wordsY (i : Fin 3) : Words (fun a w => a = y i ∧ w = .w32) (y i) 1 := fun a w =>
    ⟨fun ⟨place, stored⟩ => ⟨0, by omega, by omega, by omega, stored⟩,
      fun ⟨k, low, high, place, stored⟩ => ⟨by omega, stored⟩⟩
  have wordsZ : Words (fun a w => a = z ∧ w = .w32) z 1 := fun a w =>
    ⟨fun ⟨place, stored⟩ => ⟨0, by omega, by omega, by omega, stored⟩,
      fun ⟨k, low, high, place, stored⟩ => ⟨by omega, stored⟩⟩
  constructor
  · intro placed
    refine ⟨fun i => ?_, ?_, fun i j different => ?_, fun i => ?_, fun i => ?_, ?_⟩
    · exact (wordsY i).space Nat.one_pos fun c w cell =>
        placed.outputs viewY (.head _) c w (.inl ((occupiesY c w).mpr ⟨i, cell⟩))
    · exact wordsZ.space Nat.one_pos fun c w cell =>
        placed.outputs viewZ (.tail _ (.head _)) c w (.inl ((occupiesZ c w).mpr cell))
    · refine (wordsY i).apart (wordsY j) fun c w d v one two => ?_
      refine placed.apartElements 0 0 viewY viewY rfl rfl ⟨i, ()⟩ ⟨j, ()⟩ c w d v
        ((cellY _ c w).mpr one) ((cellY _ d v).mpr two) fun _ same => different ?_
      exact congrArg Sigma.fst (eq_of_heq same)
    · refine (wordsY i).apart wordsZ fun c w d v one two => ?_
      exact placed.apartElements 0 1 viewY viewZ rfl rfl ⟨i, ()⟩ () c w d v
        ((cellY _ c w).mpr one) ((cellZ _ d v).mpr two) fun wrong => absurd wrong (by decide)
    · exact (wordsY i).kernarg fun c w d v cell => placed.apartKernarg viewY (.head _) c w d v
        ((occupiesY c w).mpr ⟨i, cell⟩)
    · exact wordsZ.kernarg fun c w d v cell =>
        placed.apartKernarg viewZ (.tail _ (.head _)) c w d v ((occupiesZ c w).mpr cell)
  · rintro ⟨spaceY, spaceZ, apartY, apartYZ, kernargY, kernargZ⟩
    have both {P : TensorLayout (Outcome Unit Unit Unit) → Prop} (first : P viewY)
        (second : P viewZ) : ∀ view ∈ stridedLayout.outputs, P view := by
      intro view member
      rcases List.mem_cons.mp member with rfl | member
      · exact first
      · obtain rfl := List.mem_singleton.mp member
        exact second
    simp only [disjoint_iff (show 0 < 4 by decide) (show 0 < 4 by decide),
      disjoint_iff (show 0 < 4 by decide) (show 0 < 24 by decide), InSpace] at *
    refine ⟨fun _ member => (nomatch member), both ?_ ?_, fun _ _ _ _ _ found => (nomatch found), ?_,
      ?_, ?_, ?_, both ?_ ?_⟩
    · rintro a w (cell | cell)
      · obtain ⟨i, rfl, rfl⟩ := (occupiesY a w).mp cell
        exact spaceY i
      · exact absurd cell (readsY a w)
    · rintro a w (cell | cell)
      · obtain ⟨rfl, rfl⟩ := (occupiesZ a w).mp cell
        exact spaceZ
      · exact absurd cell (readsZ a w)
    · intro k l one two foundOne foundTwo i j a w b v cellOne cellTwo different
      rcases k with _ | _ | k <;> rcases l with _ | _ | l <;> cases foundOne <;> cases foundTwo
      · obtain ⟨rfl, rfl⟩ := (cellY i a w).mp cellOne
        obtain ⟨rfl, rfl⟩ := (cellY j b v).mp cellTwo
        refine apartY i.1 j.1 fun same => different rfl (heq_of_eq ?_)
        obtain ⟨i, ⟨⟩⟩ := i
        obtain ⟨j, ⟨⟩⟩ := j
        cases same
        rfl
      · obtain ⟨rfl, rfl⟩ := (cellY i a w).mp cellOne
        obtain ⟨rfl, rfl⟩ := (cellZ j b v).mp cellTwo
        exact apartYZ i.1
      · obtain ⟨rfl, rfl⟩ := (cellZ i a w).mp cellOne
        obtain ⟨rfl, rfl⟩ := (cellY j b v).mp cellTwo
        exact (apartYZ j.1).symm
      · exact absurd same_unit (different rfl)
    · refine both ?_ ?_ <;> rintro _ _ _ a w b v ⟨c, cell⟩
      · exact absurd cell (no_buffer_cell rfl rfl c a w)
      · exact absurd cell (no_buffer_cell rfl rfl c a w)
    · refine both ?_ ?_ <;> intro c _ a _ w cell
      · exact absurd cell (no_buffer_cell rfl rfl c a w)
      · exact absurd cell (no_buffer_cell rfl rfl c a w)
    · rintro _ _ a w b v - (⟨_, member, _⟩ | reads)
      · exact nomatch member
      · obtain ⟨view, member, cell⟩ := reads
        exact absurd cell (both (P := fun view => ¬ReadCell ℚ binding L memory view b v)
          (readsY b v) (readsZ b v) view member)
    · rintro a w b v cell ⟨rfl, k, inside, rfl⟩
      obtain ⟨i, rfl, rfl⟩ := (occupiesY a w).mp cell
      have := kernargY i
      simp only [placementAbi] at inside
      simp only [Apart, Width.bytes]
      omega
    · rintro a w b v cell ⟨rfl, k, inside, rfl⟩
      obtain ⟨rfl, rfl⟩ := (occupiesZ a w).mp cell
      simp only [placementAbi] at inside
      simp only [Apart, Width.bytes]
      omega

/-! ### Buffers -/

section

variable {binding : Binding} {L : Dispatch} {memory : Memory}

/-- One word of a named buffer of `n` words that contains it. -/
theorem occupies_buffer {T : Type} {name : String} {offset n : ℕ} {place : Layout.Expr} {k : ℤ}
    (bound : binding name = some (.kernarg offset (.pointer word)))
    (sizes : bufferDims ℚ binding L name = some [((n : ℤ), 1)])
    (value : eval (𝕜 := ℚ) binding L memory place = some (.int k)) (low : 0 ≤ k) (high : k < n) :
    Words (Occupies ℚ binding L memory { oneWord (T := T) name place with buffer := some name })
      (address L offset) n := by
  intro a w
  constructor
  · rintro (⟨i, cell⟩ | ⟨c, cell⟩)
    · obtain ⟨rfl, rfl⟩ := (cellAt_place rfl (place_eval bound value) a w).mp cell
      exact ⟨k, low, high, rfl, rfl⟩
    · obtain ⟨j, -, inside⟩ := (buffer_words rfl rfl bound sizes c a w).mp cell
      exact ⟨j, inside⟩
  · rintro ⟨j, inside⟩
    exact .inr ⟨[j], (buffer_words rfl rfl bound sizes _ a w).mpr ⟨j, rfl, inside⟩⟩

theorem buffer_cells {T : Type} {name : String} {offset n : ℕ} {place : Layout.Expr}
    (bound : binding name = some (.kernarg offset (.pointer word)))
    (sizes : bufferDims ℚ binding L name = some [((n : ℤ), 1)]) :
    Words (BufferCell ℚ binding L { oneWord (T := T) name place with buffer := some name })
      (address L offset) n := by
  intro a w
  constructor
  · rintro ⟨c, cell⟩
    obtain ⟨j, -, inside⟩ := (buffer_words rfl rfl bound sizes c a w).mp cell
    exact ⟨j, inside⟩
  · rintro ⟨j, inside⟩
    exact ⟨[j], (buffer_words rfl rfl bound sizes _ a w).mpr ⟨j, rfl, inside⟩⟩

theorem occupies_word {T : Type} {name : String} {offset : ℕ} {place : Layout.Expr} {k : ℤ}
    (bound : binding name = some (.kernarg offset (.pointer word)))
    (value : eval (𝕜 := ℚ) binding L memory place = some (.int k)) :
    Words (Occupies ℚ binding L memory (oneWord (T := T) name place)) (address L offset + 4 * k) 1 := by
  intro a w
  constructor
  · rintro (⟨i, cell⟩ | ⟨c, cell⟩)
    · obtain ⟨rfl, rfl⟩ := (cellAt_place rfl (place_eval bound value) a w).mp cell
      exact ⟨0, by omega, by omega, by omega, rfl⟩
    · exact absurd cell (no_buffer_cell rfl rfl c a w)
  · rintro ⟨j, low, high, rfl, rfl⟩
    refine .inl ⟨(), (cellAt_place rfl (place_eval bound value) _ _).mpr ⟨by omega, rfl⟩⟩

theorem literal_unread {T : Type} {name : String} {k : ℤ} {buffer : Option String} (a : ℤ) (w : Width) :
    ¬ReadCell ℚ binding L memory { oneWord (T := T) name (.lit k) with buffer } a w := by
  rintro ⟨⟨⟩, cell⟩
  change (a, w) ∈ ([] ++ [] : List (ℤ × Width)) at cell
  exact nomatch cell

/-- The sizes of a one-dimensional buffer with elements side by side. -/
theorem line_dims {name : String} {n : ℤ}
    (rank : ((List.range 8).takeWhile fun k =>
      (binding (name ++ "." ++ "shape" ++ "[" ++ toString k ++ "]")).isSome).length = 1)
    (shape : binding (name ++ "." ++ "shape" ++ "[" ++ toString 0 ++ "]") = some (.compileTime n))
    (stride : binding (name ++ "." ++ "stride" ++ "[" ++ toString 0 ++ "]") = some (.compileTime 1)) :
    bufferDims ℚ binding L name = some [(n, 1)] := by
  simp only [bufferDims, rank]
  simp only [show List.range 1 = [0] from rfl, List.mapM_cons, List.mapM_nil, srcVar, shape, stride]
  rfl

end

theorem buffers_apart_expected : BuffersApartExpected := by
  intro L memory binding a b p
  have boundA : binding "A" = some (.kernarg 0 (.pointer word)) := by decide
  have boundB : binding "B" = some (.kernarg 8 (.pointer word)) := by decide
  have boundP : binding "P" = some (.kernarg 16 (.pointer word)) := by decide
  have dimsA : bufferDims ℚ binding L "A" = some [(((4 : ℕ) : ℤ), 1)] :=
    line_dims (by decide) (by decide) (by decide)
  have dimsB : bufferDims ℚ binding L "B" = some [(((2 : ℕ) : ℤ), 1)] :=
    line_dims (by decide) (by decide) (by decide)
  let V := TensorLayout (Outcome Unit Unit Unit)
  let viewA0 : V := { oneWord "A" (.lit 0) with buffer := some "A" }
  let viewA1 : V := { oneWord "A" (.lit 1) with buffer := some "A" }
  let viewB : V := { oneWord "B" (.lit 0) with buffer := some "B" }
  let viewP : V := oneWord "P" (.lit 0)
  have occA0 : Words (Occupies ℚ binding L memory viewA0) a 4 :=
    occupies_buffer (k := 0) boundA dimsA rfl (by decide) (by decide)
  have occA1 : Words (Occupies ℚ binding L memory viewA1) a 4 :=
    occupies_buffer (k := 1) boundA dimsA rfl (by decide) (by decide)
  have occB : Words (Occupies ℚ binding L memory viewB) b 2 :=
    occupies_buffer (k := 0) boundB dimsB rfl (by decide) (by decide)
  have occP : Words (Occupies ℚ binding L memory viewP) p 1 := by
    have := occupies_word (T := Outcome Unit Unit Unit) (memory := memory) (k := 0)
      (place := .lit 0) (L := L) boundP rfl
    rwa [mul_zero, add_zero] at this
  have all {P : V → Prop} (a0 : P viewA0) (a1 : P viewA1) (b0 : P viewB) (p0 : P viewP) :
      ∀ view ∈ bufferLayout.outputs, P view := by
    simp only [bufferLayout, List.forall_mem_cons]
    exact ⟨a0, a1, b0, p0, fun _ member => nomatch member⟩
  have inA0 : viewA0 ∈ bufferLayout.outputs := .head _
  have inB : viewB ∈ bufferLayout.outputs := .tail _ (.tail _ (.head _))
  have inP : viewP ∈ bufferLayout.outputs := .tail _ (.tail _ (.tail _ (.head _)))
  constructor
  · intro placed
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact occA0.space (by decide) fun c w cell => placed.outputs _ inA0 c w (.inl cell)
    · exact occB.space (by decide) fun c w cell => placed.outputs _ inB c w (.inl cell)
    · exact occP.space (by decide) fun c w cell => placed.outputs _ inP c w (.inl cell)
    · exact (buffer_cells boundA dimsA).apart occB
        (placed.apartBuffers viewA0 inA0 viewB inB (by decide))
    · exact (buffer_cells boundA dimsA).apart occP
        (placed.apartBuffers viewA0 inA0 viewP inP (by decide))
    · exact (buffer_cells boundB dimsB).apart occP
        (placed.apartBuffers viewB inB viewP inP (by decide))
    · exact occA0.kernarg (placed.apartKernarg _ inA0)
    · exact occB.kernarg (placed.apartKernarg _ inB)
    · exact occP.kernarg (placed.apartKernarg _ inP)
  · rintro ⟨spaceA, spaceB, spaceP, apartAB, apartAP, apartBP, kernargA, kernargB, kernargP⟩
    rw [disjoint_iff (by decide) (by decide)] at apartAB apartAP apartBP kernargA kernargB kernargP
    simp only [InSpace] at spaceA spaceB spaceP
    push_cast at *
    refine ⟨fun _ member => (nomatch member), ?_, fun _ _ _ _ _ found => (nomatch found), ?_, ?_,
      ?_, ?_, ?_⟩
    · exact all (occA0.addressable (by omega) literal_unread) (occA1.addressable (by omega) literal_unread)
        (occB.addressable (by omega) literal_unread) (occP.addressable (by omega) literal_unread)
    · intro k l one two foundOne foundTwo i j c w d v cellOne cellTwo different
      have cells (n : ℕ) (view : V) (found : bufferLayout.outputs[n]? = some view)
          (i : Index view.shape) (c : ℤ) (w : Width) (cell : CellAt ℚ binding L memory view i c w) :
          w = .w32 ∧ (n = 0 ∧ c = a ∨ n = 1 ∧ c = a + 4 ∨ n = 2 ∧ c = b ∨ n = 3 ∧ c = p) := by
        rcases n with _ | _ | _ | _ | n
        · cases found
          obtain ⟨rfl, rfl⟩ := (cellAt_place rfl (place_eval (k := 0) boundA rfl) c w).mp cell
          exact ⟨rfl, .inl ⟨rfl, by omega⟩⟩
        · cases found
          obtain ⟨rfl, rfl⟩ := (cellAt_place rfl (place_eval (k := 1) boundA rfl) c w).mp cell
          exact ⟨rfl, .inr (.inl ⟨rfl, by omega⟩)⟩
        · cases found
          obtain ⟨rfl, rfl⟩ := (cellAt_place rfl (place_eval (k := 0) boundB rfl) c w).mp cell
          exact ⟨rfl, .inr (.inr (.inl ⟨rfl, by omega⟩))⟩
        · cases found
          obtain ⟨rfl, rfl⟩ := (cellAt_place rfl (place_eval (k := 0) boundP rfl) c w).mp cell
          exact ⟨rfl, .inr (.inr (.inr ⟨rfl, by omega⟩))⟩
        · exact absurd found (by simp [bufferLayout])
      have shapes (n : ℕ) (view : V) (found : bufferLayout.outputs[n]? = some view) :
          view.shape = .scalar := by
        rcases n with _ | _ | _ | _ | n
        · cases found; rfl
        · cases found; rfl
        · cases found; rfl
        · cases found; rfl
        · exact absurd found (by simp [bufferLayout])
      obtain ⟨rfl, first⟩ := cells k one foundOne i c w cellOne
      obtain ⟨rfl, second⟩ := cells l two foundTwo j d v cellTwo
      have apart : k ≠ l := by
        rintro rfl
        obtain rfl := Option.some.inj (foundOne.symm.trans foundTwo)
        have shape := shapes k one foundOne
        refine different rfl ?_
        clear cellOne cellTwo different cells shapes foundOne foundTwo
        revert i j
        rw [shape]
        exact fun _ _ => same_unit
      simp only [Apart, Width.bytes]
      omega
    · have cellsA (place : Layout.Expr) := buffer_cells (T := Outcome Unit Unit Unit) (place := place)
        boundA dimsA
      have cellsB := buffer_cells (T := Outcome Unit Unit Unit) (place := .lit 0) boundB dimsB
      have none (c : ℤ) (w : Width) : ¬BufferCell ℚ binding L viewP c w :=
        fun ⟨_, cell⟩ => no_buffer_cell rfl rfl _ _ _ cell
      have rowA (place : Layout.Expr) (two : V) (member : two ∈ bufferLayout.outputs) :
          two.buffer ≠ some "A" → ∀ c w d v,
            BufferCell ℚ binding L { oneWord (T := Outcome Unit Unit Unit) "A" place with
              buffer := some "A" } c w → Occupies ℚ binding L memory two d v → Apart c w d v :=
        all (P := fun two => two.buffer ≠ some "A" → ∀ c w d v, BufferCell ℚ binding L _ c w →
            Occupies ℚ binding L memory two d v → Apart c w d v)
          (absurd rfl) (absurd rfl) (fun _ => (cellsA place).free occB (by push_cast; omega))
          (fun _ => (cellsA place).free occP (by push_cast; omega)) two member
      exact all (rowA _) (rowA _)
        (all (P := fun two => two.buffer ≠ some "B" → ∀ c w d v, BufferCell ℚ binding L viewB c w →
            Occupies ℚ binding L memory two d v → Apart c w d v)
          (fun _ => cellsB.free occA0 (by push_cast; omega)) (fun _ => cellsB.free occA1 (by push_cast; omega))
          (absurd rfl) (fun _ => cellsB.free occP (by push_cast; omega)))
        fun _ _ _ c w _ _ cell => absurd cell (none c w)
    · refine all ?_ ?_ ?_ ?_ <;> intro c d e f w one two different <;>
        first
        | exact absurd one (no_buffer_cell rfl rfl _ _ _)
        | (first
            | (obtain ⟨k, rfl, low, high, rfl, rfl⟩ := (buffer_words rfl rfl boundA dimsA _ _ _).mp one
               obtain ⟨l, rfl, low', high', rfl, -⟩ := (buffer_words rfl rfl boundA dimsA _ _ _).mp two)
            | (obtain ⟨k, rfl, low, high, rfl, rfl⟩ := (buffer_words rfl rfl boundB dimsB _ _ _).mp one
               obtain ⟨l, rfl, low', high', rfl, -⟩ := (buffer_words rfl rfl boundB dimsB _ _ _).mp two)
           have : k ≠ l := fun same => different (same ▸ rfl)
           simp only [Apart, Width.bytes]
           omega)
    · rintro _ _ c w d v - (⟨_, member, _⟩ | ⟨view, member, cell⟩)
      · exact nomatch member
      · exact absurd cell (all (P := fun view => ¬ReadCell ℚ binding L memory view d v)
          (literal_unread d v) (literal_unread d v) (literal_unread d v) (literal_unread d v) view
          member)
    · exact all (occA0.kernargFree (by push_cast; omega)) (occA1.kernargFree (by push_cast; omega))
        (occB.kernargFree (by push_cast; omega)) (occP.kernargFree (by push_cast; omega))

/-! ### Padding -/

theorem padding_apart_expected : PaddingApartExpected := by
  intro L memory binding row
  have boundT : binding "T" = some (.kernarg 0 (.pointer word)) := by decide
  have boundStride : binding "T.stride[0]" = some (.kernarg 8 (.int .w32 true)) := by decide
  have dims : bufferDims ℚ binding L "T" = some [(2, signedArgument L 8), (3, 1)] := by
    have rank : ((List.range 8).takeWhile fun k =>
        (binding ("T" ++ "." ++ "shape" ++ "[" ++ toString k ++ "]")).isSome).length = 2 := by decide
    have shape0 : srcVar (𝕜 := ℚ) binding L ("T" ++ "." ++ "shape" ++ "[" ++ toString 0 ++ "]") =
        some (.int 2) := by
      simp only [srcVar, show binding ("T" ++ "." ++ "shape" ++ "[" ++ toString 0 ++ "]") =
        some (.compileTime 2) by decide]
    have shape1 : srcVar (𝕜 := ℚ) binding L ("T" ++ "." ++ "shape" ++ "[" ++ toString 1 ++ "]") =
        some (.int 3) := by
      simp only [srcVar, show binding ("T" ++ "." ++ "shape" ++ "[" ++ toString 1 ++ "]") =
        some (.compileTime 3) by decide]
    have stride0 : srcVar (𝕜 := ℚ) binding L ("T" ++ "." ++ "stride" ++ "[" ++ toString 0 ++ "]") =
        some (.int (signedArgument L 8)) := integer_argument boundStride
    have stride1 : srcVar (𝕜 := ℚ) binding L ("T" ++ "." ++ "stride" ++ "[" ++ toString 1 ++ "]") =
        some (.int 1) := by
      simp only [srcVar, show binding ("T" ++ "." ++ "stride" ++ "[" ++ toString 1 ++ "]") =
        some (.compileTime 1) by decide]
    simp only [bufferDims, rank]
    simp only [show List.range 2 = [0, 1] from rfl, List.mapM_cons, List.mapM_nil, shape0, shape1,
      stride0, stride1]
    rfl
  let view : TensorLayout (Outcome Unit Unit Unit) := { oneWord "T" (.lit 0) with buffer := some "T" }
  have cells (c : List ℤ) (a : ℤ) (w : Width) : BufferCellAt ℚ binding L view c a w ↔
      ∃ (i : Fin 2) (j : ℤ), c = [(i.val : ℤ), j] ∧ 0 ≤ j ∧ j < 3 ∧ a = row i + 4 * j ∧ w = .w32 := by
    rw [buffer_cell rfl rfl boundT dims]
    constructor
    · rintro ⟨inside, place, stored⟩
      cases inside with
      | @cons i _ _ _ boundI rest =>
        cases rest with
        | @cons j _ _ _ boundJ rest =>
          cases rest
          obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le boundI.1
          refine ⟨⟨i, by have := boundI.2; simp only at this; omega⟩, j, rfl, boundJ.1, boundJ.2, ?_, stored⟩
          rw [place]
          simp only [List.zipWith_cons_cons, List.zipWith_nil_left, List.sum_cons, List.sum_nil, row]
          ring
    · rintro ⟨i, j, rfl, low, high, rfl, rfl⟩
      refine ⟨.cons ⟨by omega, by simp only; omega⟩ (.cons ⟨low, high⟩ .nil), ?_, rfl⟩
      simp only [List.zipWith_cons_cons, List.zipWith_nil_left, List.sum_cons, List.sum_nil, row]
      ring
  have elementCell (i : Index view.shape) (a : ℤ) (w : Width) :
      CellAt ℚ binding L memory view i a w ↔ a = row 0 ∧ w = .w32 := by
    refine (cellAt_place rfl (place_eval (k := 0) boundT rfl) a w).trans ?_
    simp [row]
  have occupies (a : ℤ) (w : Width) : Occupies ℚ binding L memory view a w ↔
      ∃ (i : Fin 2) (j : ℤ), 0 ≤ j ∧ j < 3 ∧ a = row i + 4 * j ∧ w = .w32 := by
    constructor
    · rintro (⟨i, cell⟩ | ⟨c, cell⟩)
      · obtain ⟨rfl, rfl⟩ := (elementCell i a w).mp cell
        exact ⟨0, 0, by omega, by omega, by omega, rfl⟩
      · obtain ⟨i, j, -, inside⟩ := (cells c a w).mp cell
        exact ⟨i, j, inside⟩
    · rintro ⟨i, j, inside⟩
      exact .inr ⟨_, (cells _ a w).mpr ⟨i, j, rfl, inside⟩⟩
  have wordsRow (i : Fin 2) :
      Words (fun a w => ∃ j : ℤ, 0 ≤ j ∧ j < 3 ∧ a = row i + 4 * j ∧ w = .w32) (row i) 3 :=
    fun _ _ => Iff.rfl
  have member : view ∈ paddingLayout.outputs := .head _
  constructor
  · intro placed
    refine ⟨fun i => ?_, ?_, fun i => ?_⟩
    · exact (wordsRow i).space (by decide) fun c w ⟨j, cell⟩ =>
        placed.outputs view member c w (.inl ((occupies c w).mpr ⟨i, j, cell⟩))
    · refine (wordsRow 0).apart (wordsRow 1) ?_
      rintro c w d v ⟨j, low, high, place, rfl⟩ ⟨k, low', high', place', rfl⟩
      exact placed.apartPadding view member [0, j] [1, k] c d .w32
        ((cells _ _ _).mpr ⟨0, j, rfl, low, high, place, rfl⟩)
        ((cells _ _ _).mpr ⟨1, k, rfl, low', high', place', rfl⟩) (by simp)
    · exact (wordsRow i).kernarg fun c w d v ⟨j, cell⟩ =>
        placed.apartKernarg view member c w d v ((occupies c w).mpr ⟨i, j, cell⟩)
  · rintro ⟨space, rows, kernarg⟩
    have only {P : TensorLayout (Outcome Unit Unit Unit) → Prop} (holds : P view) :
        ∀ view ∈ paddingLayout.outputs, P view := by
      intro other found
      obtain rfl := List.mem_singleton.mp found
      exact holds
    simp only [disjoint_iff (show 0 < 12 by decide) (show 0 < 12 by decide),
      disjoint_iff (show 0 < 12 by decide) (show 0 < 16 by decide), InSpace] at space rows kernarg
    refine ⟨fun _ found => (nomatch found), only ?_, fun _ _ _ _ _ found => (nomatch found), ?_,
      only (only fun different => absurd rfl different), only ?_, only ?_, only ?_⟩
    · rintro a w (cell | cell)
      · obtain ⟨i, j, low, high, rfl, rfl⟩ := (occupies a w).mp cell
        have := space i
        simp only [Addressable, Width.bytes]
        omega
      · exact absurd cell (literal_unread a w)
    · intro k l one two foundOne foundTwo i j a w b v _ _ different
      rcases k with _ | k <;> rcases l with _ | l <;> cases foundOne <;> cases foundTwo
      exact absurd same_unit (different rfl)
    · intro c d a b w one two different
      obtain ⟨i, j, rfl, low, high, rfl, rfl⟩ := (cells c a w).mp one
      obtain ⟨k, l, rfl, low', high', rfl, -⟩ := (cells d b _).mp two
      simp only [Apart, Width.bytes]
      by_cases same : i = k
      · subst same
        have : j ≠ l := fun same => different (same ▸ rfl)
        omega
      · have : i = 0 ∧ k = 1 ∨ i = 1 ∧ k = 0 := by omega
        rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    · rintro a w b v - (⟨_, found, _⟩ | ⟨other, found, cell⟩)
      · exact nomatch found
      · obtain rfl := List.mem_singleton.mp found
        exact absurd cell (literal_unread b v)
    · rintro a w b v cell ⟨rfl, k, inside, rfl⟩
      obtain ⟨i, j, low, high, rfl, rfl⟩ := (occupies a w).mp cell
      have := kernarg i
      simp only [placementAbi] at inside
      simp only [Apart, Width.bytes]
      omega

/-! ### Cells read for addresses -/

section

variable {binding : Binding} {L : Dispatch} {memory : Memory} {name : String} {offset k : ℕ}

theorem word_after (base k : ℕ) : (base : ℤ) + (k : ℤ) * (4 : ℕ) = ((base + 4 * k : ℕ) : ℤ) := by
  push_cast; ring

/-- Entry `k` of an array of words behind a pointer argument. -/
theorem get_eval (bound : binding name = some (.kernarg offset (.pointer word)))
    (unbound : (binding (Layout.Expr.get (.var name) (.lit k)).toString).isSome = false) :
    eval (𝕜 := ℚ) binding L memory (.get (.var name) (.lit k)) =
      some (.int (memory.read (address L offset + 4 * k)).toInt) := by
  simp only [eval, unbound, pointer_argument bound, Bool.false_eq_true, ite_false,
    Option.bind_eq_bind, Option.bind_some, SrcValue.add, word, SrcType.width?, Option.map_some,
    Width.bytes, word_after, deref, read, Int.toNat_natCast, load_int, loadInt_word]
  exact ite_eq_right (by omega)

theorem get_cells {tensor : String} (bound : binding name = some (.kernarg offset (.pointer word)))
    (unbound : (binding (Layout.Expr.get (.var name) (.lit k)).toString).isSome = false) :
    cellsRead (𝕜 := ℚ) binding L memory (.add (.var tensor) (.get (.var name) (.lit k))) =
      [((address L offset : ℤ) + 4 * k, .w32)] := by
  simp only [cellsRead, unbound, Bool.false_eq_true, ite_false, eval, pointer_argument bound,
    Option.bind_eq_bind, Option.bind_some, SrcValue.add, word, SrcType.width?, Option.map_some,
    Width.bytes, Option.toList_some, List.nil_append, Nat.cast_ofNat, mul_comm]

end

theorem reads_apart_expected : ReadsApartExpected := by
  intro L memory binding offsets x y buffer
  have boundX : binding "X" = some (.kernarg 0 (.pointer word)) := by decide
  have boundY : binding "Y" = some (.kernarg 8 (.pointer word)) := by decide
  have boundO : binding "offsets" = some (.kernarg 16 (.pointer word)) := by decide
  have free0 : (binding (Layout.Expr.get (.var "offsets") (.lit (0 : ℕ))).toString).isSome = false := by
    decide
  have free1 : (binding (Layout.Expr.get (.var "offsets") (.lit (1 : ℕ))).toString).isSome = false := by
    decide
  have dims : bufferDims ℚ binding L "Y" = some [(((2 : ℕ) : ℤ), 1)] :=
    line_dims (by decide) (by decide) (by decide)
  let viewX : TensorLayout (Unit × Unit) := oneWord "X" (.get (.var "offsets") (.lit (0 : ℕ)))
  let viewY : TensorLayout (Outcome Unit Unit Unit) :=
    { oneWord "Y" (.get (.var "offsets") (.lit (1 : ℕ))) with buffer := some "Y" }
  have cellY (i : Index viewY.shape) (a : ℤ) (w : Width) :
      CellAt ℚ binding L memory viewY i a w ↔ a = y ∧ w = .w32 :=
    cellAt_place rfl (place_eval boundY (get_eval (k := 1) boundO free1)) a w
  have occupiesX (a : ℤ) (w : Width) : Occupies ℚ binding L memory viewX a w ↔ a = x ∧ w = .w32 := by
    have place := place_eval (memory := memory) (L := L) boundX (get_eval (k := 0) boundO free0)
    constructor
    · rintro (⟨i, cell⟩ | ⟨c, cell⟩)
      · exact (cellAt_place rfl place a w).mp cell
      · exact absurd cell (no_buffer_cell rfl rfl c a w)
    · intro cell
      exact .inl ⟨(), (cellAt_place rfl place a w).mpr cell⟩
  have bufferY : Words (BufferCell ℚ binding L viewY) buffer 2 := buffer_cells boundY dims
  have readsX (a : ℤ) (w : Width) :
      ReadCell ℚ binding L memory viewX a w ↔ a = offsets ∧ w = .w32 := by
    have cells := get_cells (memory := memory) (L := L) (tensor := "X") (k := 0) boundO free0
    constructor
    · rintro ⟨⟨⟩, member⟩
      have := List.mem_singleton.mp (cells ▸ member)
      simpa using Prod.mk.inj this
    · rintro ⟨rfl, rfl⟩
      refine ⟨(), (?_ : _ ∈ cellsRead (𝕜 := ℚ) binding L memory
        (.add (.var "X") (.get (.var "offsets") (.lit (0 : ℕ)))))⟩
      rw [cells]
      simp [offsets]
  have readsY (a : ℤ) (w : Width) :
      ReadCell ℚ binding L memory viewY a w ↔ a = offsets + 4 ∧ w = .w32 := by
    have cells := get_cells (memory := memory) (L := L) (tensor := "Y") (k := 1) boundO free1
    constructor
    · rintro ⟨⟨⟩, member⟩
      have := List.mem_singleton.mp (cells ▸ member)
      simpa using Prod.mk.inj this
    · rintro ⟨rfl, rfl⟩
      refine ⟨(), (?_ : _ ∈ cellsRead (𝕜 := ℚ) binding L memory
        (.add (.var "Y") (.get (.var "offsets") (.lit (1 : ℕ)))))⟩
      rw [cells]
      simp [offsets]
  have single (place : ℤ) : Words (fun a w => a = place ∧ w = .w32) place 1 := fun a w =>
    ⟨fun ⟨place, stored⟩ => ⟨0, by omega, by omega, by omega, stored⟩,
      fun ⟨k, low, high, place, stored⟩ => ⟨by omega, stored⟩⟩
  have inX : viewX ∈ indirectLayout.inputs := .head _
  have inY : viewY ∈ indirectLayout.outputs := .head _
  constructor
  · intro placed
    have spaceX := (single x).space Nat.one_pos fun c w cell =>
      placed.inputs viewX inX c w (.inl ((occupiesX c w).mpr cell))
    have spaceY := (single y).space Nat.one_pos fun c w cell =>
      placed.outputs viewY inY c w (.inl (.inl ⟨(), (cellY () c w).mpr cell⟩))
    have spaceB := bufferY.space (by decide) fun c w cell =>
      placed.outputs viewY inY c w (.inl (.inr cell))
    have spaceO := (single offsets).space Nat.one_pos fun c w cell =>
      placed.inputs viewX inX c w (.inr ((readsX c w).mpr cell))
    have spaceO' := (single (offsets + 4)).space Nat.one_pos fun c w cell =>
      placed.outputs viewY inY c w (.inr ((readsY c w).mpr cell))
    refine ⟨spaceX, spaceY, spaceB, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [InSpace] at spaceO spaceO' ⊢
      omega
    · have first := (single y).apart (single offsets) fun c w d v one two =>
        placed.apartReads viewY inY c w d v ⟨(), (cellY () c w).mpr one⟩
          (.inl ⟨viewX, inX, (readsX d v).mpr two⟩)
      have second := (single y).apart (single (offsets + 4)) fun c w d v one two =>
        placed.apartReads viewY inY c w d v ⟨(), (cellY () c w).mpr one⟩
          (.inr ⟨viewY, inY, (readsY d v).mpr two⟩)
      intro byte inside
      by_cases early : byte < offsets + 4
      · exact first byte (by push_cast at *; omega)
      · exact second byte (by push_cast at *; omega)
    · exact (single y).apart (single x) fun c w d v one two =>
        placed.apartInputs 0 0 viewY viewX rfl rfl (by simp [StateViews.Shared]) c w d v
          (.inl ⟨(), (cellY () c w).mpr one⟩) ((occupiesX d v).mpr two)
    · exact bufferY.apart (single x) fun c w d v one two =>
        placed.apartInputs 0 0 viewY viewX rfl rfl (by simp [StateViews.Shared]) c w d v
          (.inr one) ((occupiesX d v).mpr two)
    · exact (single y).kernarg fun c w d v cell =>
        placed.apartKernarg viewY inY c w d v (.inl ⟨(), (cellY () c w).mpr cell⟩)
    · exact bufferY.kernarg fun c w d v cell => placed.apartKernarg viewY inY c w d v (.inr cell)
  · rintro ⟨spaceX, spaceY, spaceB, spaceO, apartYO, apartYX, apartBX, kernargY, kernargB⟩
    rw [disjoint_iff (by decide) (by decide)] at apartYO apartYX apartBX kernargY kernargB
    simp only [InSpace] at spaceX spaceY spaceB spaceO
    have onlyX {P : TensorLayout (Unit × Unit) → Prop} (holds : P viewX) :
        ∀ view ∈ indirectLayout.inputs, P view := by
      intro other found
      obtain rfl := List.mem_singleton.mp found
      exact holds
    have onlyY {P : TensorLayout (Outcome Unit Unit Unit) → Prop} (holds : P viewY) :
        ∀ view ∈ indirectLayout.outputs, P view := by
      intro other found
      obtain rfl := List.mem_singleton.mp found
      exact holds
    refine ⟨onlyX ?_, onlyY ?_, ?_, ?_, onlyY (onlyY fun different => absurd rfl different),
      onlyY ?_, onlyY ?_, onlyY ?_⟩
    · rintro a w (cell | cell)
      · obtain ⟨rfl, rfl⟩ := (occupiesX a w).mp cell
        exact spaceX
      · obtain ⟨rfl, rfl⟩ := (readsX a w).mp cell
        simp only [Addressable, Width.bytes]
        omega
    · rintro a w ((⟨i, cell⟩ | cell) | cell)
      · obtain ⟨rfl, rfl⟩ := (cellY i a w).mp cell
        exact spaceY
      · obtain ⟨k, low, high, rfl, rfl⟩ := (bufferY a w).mp cell
        simp only [Addressable, Width.bytes]
        omega
      · obtain ⟨rfl, rfl⟩ := (readsY a w).mp cell
        simp only [Addressable, Width.bytes]
        omega
    · intro k j output input foundOut foundIn _ a w b v one two
      obtain rfl : output = viewY := List.mem_singleton.mp (List.mem_of_getElem? foundOut)
      obtain rfl : input = viewX := List.mem_singleton.mp (List.mem_of_getElem? foundIn)
      obtain ⟨rfl, rfl⟩ := (occupiesX b v).mp two
      rcases one with ⟨i, cell⟩ | cell
      · obtain ⟨rfl, rfl⟩ := (cellY i a w).mp cell
        exact apartYX
      · obtain ⟨k, low, high, rfl, rfl⟩ := (bufferY a w).mp cell
        simp only [Apart, Width.bytes]
        omega
    · intro k l one two foundOne foundTwo i j a w b v _ _ different
      rcases k with _ | k <;> rcases l with _ | l <;> cases foundOne <;> cases foundTwo
      exact absurd same_unit (different rfl)
    · intro c d a b w one two different
      obtain ⟨k, rfl, low, high, rfl, rfl⟩ := (buffer_words rfl rfl boundY dims c a w).mp one
      obtain ⟨l, rfl, low', high', rfl, -⟩ := (buffer_words rfl rfl boundY dims d b _).mp two
      have : k ≠ l := fun same => different (same ▸ rfl)
      simp only [Apart, Width.bytes]
      omega
    · rintro a w b v ⟨i, cell⟩ reads
      obtain ⟨rfl, rfl⟩ := (cellY i a w).mp cell
      have : (b = offsets ∨ b = offsets + 4) ∧ v = .w32 := by
        rcases reads with ⟨other, found, cell⟩ | ⟨other, found, cell⟩
        · obtain rfl := List.mem_singleton.mp found
          exact ⟨.inl ((readsX b v).mp cell).1, ((readsX b v).mp cell).2⟩
        · obtain rfl := List.mem_singleton.mp found
          exact ⟨.inr ((readsY b v).mp cell).1, ((readsY b v).mp cell).2⟩
      obtain ⟨place, rfl⟩ := this
      simp only [Apart, Width.bytes]
      omega
    · rintro a w b v cell ⟨rfl, k, inside, rfl⟩
      simp only [placementAbi] at inside
      rcases cell with ⟨i, cell⟩ | cell
      · obtain ⟨rfl, rfl⟩ := (cellY i a w).mp cell
        simp only [Apart, Width.bytes]
        omega
      · obtain ⟨j, low, high, rfl, rfl⟩ := (bufferY a w).mp cell
        simp only [Apart, Width.bytes]
        omega

/-- The kernarg segment is at 16384. `X` is at 4096, `Y` at 8192 and the offsets at 8188. -/
theorem offsets_in_padding : OffsetsInPadding := by
  let L : Dispatch :=
    { groups := ⟨1, 1, 1⟩, groupSize := ⟨1, 1, 1⟩, kernargBase := 16384
      kernarg := fun k => if k = 1 then 0x10 else if k = 9 then 0x20 else if k = 16 then 0xfc else
        if k = 17 then 0x1f else 0 }
  let memory : Memory := fun byte => if byte = 8192 then 1 else 0
  have x : address L 0 = 4096 := by decide
  have y : address L 8 = 8192 := by decide
  have offsets : address L 16 = 8188 := by decide
  have first : (memory.read 8188).toInt = 0 := by decide
  have second : (memory.read 8192).toInt = 1 := by decide
  refine ⟨L, memory, by rw [offsets, y], by rw [y, second], (reads_apart_expected L memory).mpr ?_⟩
  simp only [x, y, offsets, first, second, show L.kernargBase = 16384 from rfl]
  simp only [disjoint_iff (show 0 < 4 by decide) (show 0 < 8 by decide),
    disjoint_iff (show 0 < 4 by decide) (show 0 < 4 by decide),
    disjoint_iff (show 0 < 8 by decide) (show 0 < 4 by decide),
    disjoint_iff (show 0 < 4 by decide) (show 0 < 24 by decide),
    disjoint_iff (show 0 < 8 by decide) (show 0 < 24 by decide), InSpace]
  norm_num

end AMDGPU.Lowering.Contract
