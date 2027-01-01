import AMDGPU.Lowering.Contract.LoweredSpec
import AMDGPU.Lowering.Contract.MemSpecSpec
import AMDGPU.Reconstruct.Outcome

namespace AMDGPU.Lowering.Contract

open Spec

/-! ### Cells of a vector -/

theorem word_place (base : ℤ) (index : ℕ) : base + index * (4 : ℕ) = base + 4 * index := by
  push_cast; ring

/-- The cells of a vector behind a pointer argument. -/
theorem cellAt_words {T : Type} {binding : Binding} {L : Dispatch} {memory : Memory} {name : String}
    {offset n : ℕ} {vector : T → Fin n → ℤ}
    (bound : binding name = some (.kernarg offset (.pointer (.int .w32 true))))
    (i : Index (.dim n fun _ => .scalar)) (a : ℤ) (w : Width) :
    CellAt ℚ binding L memory (wordsAt name n vector) i a w ↔
      a = address L offset + 4 * i.1.val ∧ w = .w32 := by
  have place : eval (𝕜 := ℚ) binding L memory (elementExpr (wordsAt name n vector) i) =
      some (.pointer (address L offset + 4 * i.1.val) (.int .w32 true)) := by
    obtain ⟨i, ⟨⟩⟩ := i
    simp only [elementExpr, wordsAt, entry, eval, srcVar, bound, load_pointer, loadNat_address,
      Option.bind_eq_bind, Option.bind_some, SrcValue.add, SrcType.width?, Option.map_some,
      bytes_w32, word_place]
  simp only [CellAt, place]
  constructor
  · rintro ⟨-, target, same, width⟩
    simp only [Option.some.injEq, SrcValue.pointer.injEq] at same
    obtain ⟨rfl, rfl⟩ := same
    exact ⟨rfl, (Option.some.inj width).symm⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, _, rfl, rfl⟩

theorem no_buffer {T : Type} {binding : Binding} {L : Dispatch} {view : TensorLayout T}
    (unnamed : view.buffer = none) (raw : view.allocated = none) (c : List ℤ) (a : ℤ) (w : Width) :
    ¬BufferCellAt ℚ binding L view c a w := by
  rintro (⟨name, _, _, _, named, _⟩ | ⟨_, _, _, _, given, _⟩)
  · simp [unnamed] at named
  · simp [allocation, raw] at given

theorem occupies_words {T : Type} {binding : Binding} {L : Dispatch} {memory : Memory}
    {name : String} {offset n : ℕ} {vector : T → Fin n → ℤ}
    (bound : binding name = some (.kernarg offset (.pointer (.int .w32 true)))) (a : ℤ) (w : Width) :
    Occupies ℚ binding L memory (wordsAt name n vector) a w ↔
      ∃ i < n, a = address L offset + 4 * (i : ℕ) ∧ w = .w32 := by
  constructor
  · rintro (⟨i, cell⟩ | ⟨c, cell⟩)
    · exact ⟨i.1.val, i.1.isLt, (cellAt_words bound i a w).mp cell⟩
    · exact absurd cell (no_buffer rfl rfl c a w)
  · rintro ⟨i, inside, cell⟩
    exact .inl ⟨⟨⟨i, inside⟩, ()⟩, (cellAt_words bound _ a w).mpr cell⟩

theorem no_reads_words {T : Type} {binding : Binding} {L : Dispatch} {memory : Memory}
    {name : String} {n : ℕ} {vector : T → Fin n → ℤ} (a : ℤ) (w : Width) :
    ¬ReadCell ℚ binding L memory (wordsAt name n vector) a w := by
  rintro ⟨⟨i, ⟨⟩⟩, cell⟩
  simp [elementExpr, wordsAt, entry, cellsRead] at cell

/-! ### The copy kernel -/

theorem copy_Y : copyKernel.binding "Y" = some (.kernarg 0 (.pointer (.int .w32 true))) := by decide
theorem copy_X : copyKernel.binding "X" = some (.kernarg 8 (.pointer (.int .w32 true))) := by decide
theorem copy_n : copyKernel.binding "n" = some (.kernarg 16 (.int .w32 true)) := by decide

def sizeView (n : ℕ) : TensorLayout (Unit × (Fin n → ℤ)) :=
  { shape := .scalar, tensor := fun _ => (n : ℤ), var := .var "n", f_layout := none }

def copyLayout (n : ℕ) : Layout Unit (Fin n → ℤ) (Fin n → ℤ) :=
  { inputs := [wordsAt "X" n fun launch => launch.2, sizeView n]
    outputs := [wordsAt "Y" n fun outcome => outcome.output] }

theorem size_untouched (n : ℕ) (L : Dispatch) (memory : Memory) (a : ℤ) (w : Width) :
    ¬Occupies ℚ copyKernel.binding L memory (sizeView n) a w ∧
      ¬ReadCell ℚ copyKernel.binding L memory (sizeView n) a w := by
  refine ⟨?_, ?_⟩
  · rintro (⟨i, placed, _⟩ | ⟨c, cell⟩)
    · simp [sizeView] at placed
    · exact no_buffer rfl rfl c a w cell
  · rintro ⟨i, cell⟩
    simp [elementExpr, sizeView, entry, cellsRead] at cell

theorem copy_holds (L : Dispatch) (memory : Memory) (n : ℕ) (state : Unit) (x : Fin n → ℤ) :
    copyKernel.Holds ℚ L memory n state x ↔
      (∀ j : Fin n, element memory (address L 8) j = x j) ∧ copySize L = n := by
  change LaunchHolds ℚ (copySpec n) copyKernel.binding L state x memory ↔ _
  amd_lowered_simp [copyKernel, copySpec, wordsAt]
  simp only [loadNat_address, word_at, true_and, copySize]
  rw [loadInt_word]

theorem copy_exit (L : Dispatch) (memory : Memory) (n : ℕ) (state : Unit) (x : Fin n → ℤ) :
    ExitHolds ℚ (copySpec n) copyKernel.binding L state x memory ↔
      ∀ j : Fin n, element memory (address L 0) j = x j := by
  amd_lowered_simp [copyKernel, copySpec, wordsAt]
  simp only [loadNat_address, word_at]

/-- The host's placement of the copy's tensors, in cells. -/
theorem copy_placed (L : Dispatch) (memory : Memory) (n : ℕ) :
    Placed ℚ copyKernel.binding L memory (copyLayout n) copyKernel.abi {} ↔
      ∀ i < n, address L 8 + 4 * i + 4 ≤ 2 ^ 64 ∧ address L 0 + 4 * i + 4 ≤ 2 ^ 64 ∧
        ∀ byte, InRange (address L 0 + 4 * i) 4 byte →
          ¬InRange (address L 8) (4 * n) byte ∧ ¬InRange L.kernargBase 24 byte := by
  have occupiesX := fun a w => occupies_words (L := L) (memory := memory) (n := n)
    (vector := fun launch : Unit × (Fin n → ℤ) => launch.2) copy_X a w
  have occupiesY := fun a w => occupies_words (L := L) (memory := memory) (n := n)
    (vector := fun outcome : Outcome Unit (Fin n → ℤ) (Fin n → ℤ) => outcome.output) copy_Y a w
  constructor
  · intro placed i inside
    have cellY := (occupiesY _ _).mpr ⟨i, inside, rfl, rfl⟩
    have boundX := (placed.inputs _ (.head _) _ _ (.inl ((occupiesX _ _).mpr ⟨i, inside, rfl, rfl⟩))).2
    have boundY := (placed.outputs _ (.head _) _ _ (.inl cellY)).2
    simp only [Width.bytes] at boundX boundY
    refine ⟨by omega, by omega, fun byte inY => ⟨fun inX => ?_, fun inK => ?_⟩⟩
    · simp only [InRange] at inY inX
      have apart := placed.apartInputs 0 0 _ _ rfl rfl (by simp [StateViews.Shared]) _ _ _ _ cellY
        ((occupiesX _ _).mpr ⟨(byte - address L 8) / 4, by omega, rfl, rfl⟩)
      simp only [Apart, Width.bytes] at apart
      omega
    · simp only [InRange] at inY inK
      have apart := placed.apartKernarg _ (.head _) _ _ _ .w8 cellY
        ⟨rfl, byte - L.kernargBase, by simp only [copyKernel]; omega, rfl⟩
      simp only [Apart, Width.bytes] at apart
      omega
  · intro host
    have onlyY {P : TensorLayout (Outcome Unit (Fin n → ℤ) (Fin n → ℤ)) → Prop}
        (holds : P (wordsAt "Y" n fun outcome => outcome.output)) :
        ∀ view ∈ (copyLayout n).outputs, P view := by
      simpa only [copyLayout, List.mem_singleton, forall_eq] using holds
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [copyLayout, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      constructor
      · rintro a w (cell | cell)
        · obtain ⟨i, inside, rfl, rfl⟩ := (occupiesX _ _).mp cell
          have := (host i inside).1
          simp only [Addressable, Width.bytes]
          omega
        · exact absurd cell (no_reads_words a w)
      · rintro a w (cell | cell)
        · exact absurd cell (size_untouched n L memory a w).1
        · exact absurd cell (size_untouched n L memory a w).2
    · refine onlyY ?_
      rintro a w (cell | cell)
      · obtain ⟨i, inside, rfl, rfl⟩ := (occupiesY _ _).mp cell
        have := (host i inside).2.1
        simp only [Addressable, Width.bytes]
        omega
      · exact absurd cell (no_reads_words a w)
    · intro k j output input foundOut foundIn _ a w b v cellY cellIn
      obtain rfl : output = _ := List.mem_singleton.mp (List.mem_of_getElem? foundOut)
      obtain ⟨i, inside, rfl, rfl⟩ := (occupiesY _ _).mp cellY
      have member := List.mem_of_getElem? foundIn
      simp only [copyLayout, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · obtain ⟨j, insideJ, rfl, rfl⟩ := (occupiesX _ _).mp cellIn
        have free (k : ℕ) (small : k < 4) := ((host i inside).2.2 (address L 0 + 4 * i + k)
          ⟨by omega, by omega⟩).1
        have first := free 0 (by omega)
        have last := free 3 (by omega)
        simp only [InRange] at first last
        simp only [Apart, Width.bytes]
        omega
      · exact absurd cellIn (size_untouched n L memory b v).1
    · intro k l one two foundOne foundTwo i j a w b v cellOne cellTwo different
      obtain ⟨boundK, -⟩ := List.getElem?_eq_some_iff.mp foundOne
      obtain ⟨boundL, -⟩ := List.getElem?_eq_some_iff.mp foundTwo
      simp only [copyLayout, List.length_singleton, Nat.lt_one_iff] at boundK boundL
      subst boundK boundL
      obtain rfl : one = _ := List.mem_singleton.mp (List.mem_of_getElem? foundOne)
      obtain rfl : two = _ := List.mem_singleton.mp (List.mem_of_getElem? foundTwo)
      obtain ⟨rfl, rfl⟩ := (cellAt_words copy_Y i a w).mp cellOne
      obtain ⟨rfl, rfl⟩ := (cellAt_words copy_Y j b v).mp cellTwo
      have : i.1.val ≠ j.1.val := by
        intro same
        refine different rfl (heq_of_eq ?_)
        obtain ⟨i, ⟨⟩⟩ := i
        obtain ⟨j, ⟨⟩⟩ := j
        obtain rfl := Fin.ext same
        rfl
      simp only [Apart, Width.bytes]
      omega
    · refine onlyY (onlyY ?_)
      exact fun different => absurd rfl different
    · exact onlyY fun c _ a _ w cell => absurd cell (no_buffer rfl rfl c a w)
    · refine onlyY ?_
      rintro a w b v - (⟨input, member, cell⟩ | ⟨other, member, cell⟩)
      · simp only [copyLayout, List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl
        · exact absurd cell (no_reads_words b v)
        · exact absurd cell (size_untouched n L memory b v).2
      · obtain rfl := List.mem_singleton.mp member
        exact absurd cell (no_reads_words b v)
    · refine onlyY ?_
      rintro a w b v cell ⟨rfl, k, inside, rfl⟩
      obtain ⟨i, insideI, rfl, rfl⟩ := (occupiesY _ _).mp cell
      simp only [copyKernel] at inside
      have free (k : ℕ) (small : k < 4) := ((host i insideI).2.2 (address L 0 + 4 * i + k)
        ⟨by omega, by omega⟩).2
      have h0 := free 0 (by omega)
      have h1 := free 1 (by omega)
      have h2 := free 2 (by omega)
      have h3 := free 3 (by omega)
      simp only [InRange] at h0 h1 h2 h3
      simp only [Apart, Width.bytes]
      omega

/-- The input the launch holds. -/
theorem copy_input (L : Dispatch) (memory : Memory) (n : ℕ) (size : copySize L = n) :
    copyKernel.Holds ℚ L memory n () fun j => element memory (address L 8) j :=
  (copy_holds ..).mpr ⟨fun _ => rfl, size⟩

theorem copy_size_unique {L : Dispatch} {memory : Memory} {n m : ℕ} {state : Unit} {x : Fin m → ℤ}
    (size : copySize L = n) (held : copyKernel.Holds ℚ L memory m state x) : m = n := by
  have := ((copy_holds ..).mp held).2
  omega

theorem pre_expected : PreExpected := by
  intro L before
  have divides : (∀ entry ∈ copyKernel.divisibleBy,
      DivisibleAt ℚ copyKernel.binding L entry.1 entry.2) ↔ (4 : ℤ) ∣ copySize L := by
    have value : srcVar (𝕜 := ℚ) copyKernel.binding L "n" = some (.int (copySize L)) := by
      simp only [srcVar, copy_n, load_int, loadInt_word, copySize]
    change (∀ entry ∈ [("n", 4)], _) ↔ _
    simp [DivisibleAt, value, SrcValue.toInt]
  constructor
  · intro launch
    obtain ⟨n, state, x, held⟩ := launch.holds
    have size := ((copy_holds ..).mp held).2
    exact ⟨launch.groupSize, launch.legal, launch.kernarg, divides.mp launch.divisible, n, size,
      (copy_placed L before n).mp (launch.placed n state x held (copyLayout n) rfl)⟩
  · rintro ⟨groupSize, legal, kernarg, multiple, n, size, host⟩
    refine ⟨groupSize, legal, divides.mpr multiple, kernarg, ⟨n, (), _, copy_input L before n size⟩, ?_⟩
    intro m state x held layout given
    obtain rfl := copy_size_unique size held
    obtain rfl : copyLayout m = layout := Option.some.inj given
    exact (copy_placed L before m).mpr host

theorem post_expected : PostExpected := by
  intro L before after n size
  have words : copyKernel.post ℚ L before after ↔
      ∀ j : Fin n, element after (address L 0) j = element before (address L 8) j := by
    constructor
    · intro right
      exact (copy_exit ..).mp (right n () _ (copy_input L before n size))
    · intro right m state x held
      obtain rfl := copy_size_unique size held
      refine (copy_exit ..).mpr fun j => (right j).trans ?_
      exact ((copy_holds ..).mp held).1 j
  rw [words, Fin.forall_iff]
  simp only [element, BitVec.toInt_inj]

theorem copy_byteOf (L : Dispatch) (before : Memory) (n : ℕ) (size : copySize L = n)
    (cell : (m : ℕ) → Layout Unit (Fin m → ℤ) (Fin m → ℤ) → ℤ → Width → Prop) (byte : ℕ) :
    copyKernel.ByteOf ℚ L before cell byte ↔
      ∃ a w, cell n (copyLayout n) a w ∧ a ≤ byte ∧ byte < a + w.bytes := by
  constructor
  · rintro ⟨m, state, x, layout, a, w, held, given, found⟩
    obtain rfl := copy_size_unique size held
    obtain rfl : copyLayout m = layout := Option.some.inj given
    exact ⟨a, w, found⟩
  · rintro ⟨a, w, found⟩
    exact ⟨n, (), _, copyLayout n, a, w, copy_input L before n size, rfl, found⟩

theorem word_range (base n byte : ℕ) :
    (∃ a w, (∃ i < n, a = (base : ℤ) + 4 * (i : ℕ) ∧ w = Width.w32) ∧
      a ≤ (byte : ℤ) ∧ (byte : ℤ) < a + w.bytes) ↔ InRange base (4 * n) byte := by
  simp only [InRange]
  constructor
  · rintro ⟨_, _, ⟨i, inside, rfl, rfl⟩, low, high⟩
    simp only [Width.bytes] at high
    omega
  · intro inside
    refine ⟨_, _, ⟨(byte - base) / 4, by omega, rfl, rfl⟩, ?_⟩
    simp only [Width.bytes]
    omega

theorem footprint_expected : FootprintExpected := by
  intro L before after n size access
  have writable (byte : ℕ) : access.writable byte ↔ InRange (address L 0) (4 * n) byte := by
    have cells (a : ℤ) (w : Width) : (∃ view ∈ (copyLayout n).outputs,
        Occupies ℚ copyKernel.binding L before view a w) ↔
        ∃ i < n, a = address L 0 + 4 * (i : ℕ) ∧ w = .w32 := by
      simp only [copyLayout, List.mem_singleton, exists_eq_left, occupies_words copy_Y]
    exact (copy_byteOf L before n size _ byte).trans
      ((exists₂_congr fun a w => and_congr_left' (cells a w)).trans (word_range _ _ _))
  refine ⟨writable, fun byte => ?_, rfl, ?_⟩
  · refine or_congr ?_ (or_congr (writable byte) ?_)
    · simp only [InRange, copyKernel]
      constructor
      · rintro ⟨k, inside, rfl⟩
        omega
      · intro inside
        exact ⟨byte - L.kernargBase, by omega, by omega⟩
    · have cells (a : ℤ) (w : Width) : ((∃ view ∈ (copyLayout n).inputs,
          Occupies ℚ copyKernel.binding L before view a w ∨
            ReadCell ℚ copyKernel.binding L before view a w) ∨
          ∃ view ∈ (copyLayout n).outputs, ReadCell ℚ copyKernel.binding L before view a w) ↔
          ∃ i < n, a = address L 8 + 4 * (i : ℕ) ∧ w = .w32 := by
        simp only [copyLayout, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, no_reads_words, occupies_words copy_X, (size_untouched n L before _ _).1,
          (size_untouched n L before _ _).2]
      exact (copy_byteOf L before n size _ byte).trans
        ((exists₂_congr fun a w => and_congr_left' (cells a w)).trans (word_range _ _ _))
  · exact forall_congr' fun byte => by rw [← writable byte]; rfl

/-! ### Launches that exist -/

/-- Memory that holds a kernarg segment at 65536 and zeros. -/
def launchMemory (bytes : ℕ) (kernarg : Memory) : Memory := fun byte =>
  if 65536 ≤ byte ∧ byte < 65536 + bytes then kernarg (byte - 65536) else 0

def oneGroup (kernarg : Memory) : Dispatch :=
  { groups := ⟨1, 1, 1⟩, groupSize := ⟨64, 1, 1⟩, kernargBase := 65536, kernarg }

theorem oneGroup_legal (kernarg : Memory) (bytes : ℕ) (small : bytes ≤ 4096) :
    (oneGroup kernarg).Legal { userSgprCount := 2, kernargBytes := bytes, kernargAlign := 8, mode := .standard } := by
  refine ⟨?_, ?_, ⟨rfl, show 2 ≤ 16 by decide⟩, show 65536 % 8 = 0 from rfl, ?_, ?_, by simp⟩
  · intro axis; cases axis <;> simp [oneGroup, Extent.along]
  · intro axis; cases axis <;> simp [oneGroup, Extent.along]
  · simp only [oneGroup]; omega
  · simp

theorem oneGroup_kernarg (kernarg : Memory) (bytes : ℕ) :
    (oneGroup kernarg).KernargIn { userSgprCount := 2, kernargBytes := bytes, kernargAlign := 8, mode := .standard }
      (launchMemory bytes kernarg) := by
  intro k inside
  have inside : k < bytes := inside
  change launchMemory bytes kernarg (65536 + k) = kernarg k
  unfold launchMemory
  rw [ite_eq_left ⟨by omega, by omega⟩, Nat.add_sub_cancel_left]

/-- `Y` at 4096, `X` at 8192 and size 4. -/
def copyArguments : Memory := fun byte =>
  if byte = 1 then 0x10 else if byte = 9 then 0x20 else if byte = 16 then 4 else 0

theorem copy_launch (before : Memory)
    (kernarg : (oneGroup copyArguments).KernargIn copyKernel.abi before) :
    copyKernel.pre ℚ (oneGroup copyArguments) before := by
  have size : copySize (oneGroup copyArguments) = 4 := by decide
  have placeY : address (oneGroup copyArguments) 0 = 4096 := by decide
  have placeX : address (oneGroup copyArguments) 8 = 8192 := by decide
  refine (pre_expected _ _).mpr ⟨rfl, oneGroup_legal _ 24 (by decide), kernarg, by simp [size], 4,
    size, fun i inside => ?_⟩
  have base : (oneGroup copyArguments).kernargBase = 65536 := rfl
  rw [placeX, placeY, base]
  simp only [InRange]
  exact ⟨by omega, by omega, fun byte inY => ⟨by omega, by omega⟩⟩

theorem launch_exists : LaunchExists :=
  ⟨oneGroup copyArguments, launchMemory 24 copyArguments, by decide,
    copy_launch _ (oneGroup_kernarg copyArguments 24)⟩

/-! ### Places -/

theorem increment_Y (stateViews : StateViews) : (incrementKernel stateViews).binding "Y" =
    some (.kernarg 0 (.pointer (.int .w32 true))) := by
  change Binding.ofVars _ "Y" = _
  decide

theorem increment_holds (stateViews : StateViews) (L : Dispatch) (memory : Memory) (y : Fin 1 → ℤ) :
    (incrementKernel stateViews).Holds ℚ L memory () y () ↔
      ∀ j : Fin 1, element memory (address L 0) j = y j := by
  change LaunchHolds ℚ incrementSpec (incrementKernel stateViews).binding L y () memory ↔ _
  amd_lowered_simp [incrementKernel, incrementSpec, wordsAt]
  simp only [loadNat_address, word_at, true_and]

def incrementLayout : Layout (Fin 1 → ℤ) Unit Unit :=
  { inputs := [wordsAt "Y" 1 fun launch => launch.1]
    outputs := [wordsAt "Y" 1 fun outcome => outcome.state] }

/-- The state's one cell at 4096 is placed as the host places it. -/
theorem increment_placed (L : Dispatch) (memory : Memory) (placeY : address L 0 = 4096)
    (base : L.kernargBase = 65536) (abi : Abi) :
    Placed ℚ (incrementKernel {}).binding L memory incrementLayout abi
      { inputs := [0], outputs := [0] } := by
  have cellY {T : Type} {vector : T → Fin 1 → ℤ} {a : ℤ} {w : Width}
      (cell : Occupies ℚ (incrementKernel {}).binding L memory (wordsAt "Y" 1 vector) a w) :
      a = 4096 ∧ w = .w32 := by
    obtain ⟨i, inside, rfl, rfl⟩ := (occupies_words (increment_Y _) _ _).mp cell
    rw [placeY]
    exact ⟨by omega, rfl⟩
  have inSpace {T : Type} {vector : T → Fin 1 → ℤ} (a : ℤ) (w : Width)
      (cell : Occupies ℚ (incrementKernel {}).binding L memory (wordsAt "Y" 1 vector) a w ∨
        ReadCell ℚ (incrementKernel {}).binding L memory (wordsAt "Y" 1 vector) a w) :
      Addressable a w := by
    rcases cell with cell | cell
    · obtain ⟨rfl, rfl⟩ := cellY cell
      simp [Addressable, Width.bytes]
    · exact absurd cell (no_reads_words a w)
  constructor <;> simp only [incrementLayout, List.mem_singleton, forall_eq, exists_eq_left]
  · exact inSpace
  · exact inSpace
  · intro k j output input foundOut foundIn notShared
    obtain ⟨boundK, -⟩ := List.getElem?_eq_some_iff.mp foundOut
    obtain ⟨boundJ, -⟩ := List.getElem?_eq_some_iff.mp foundIn
    simp only [List.length_singleton, Nat.lt_one_iff] at boundK boundJ
    subst boundK boundJ
    exact absurd ⟨by simp, by simp⟩ notShared
  · intro k l one two foundOne foundTwo i j a w b v _ _ different
    obtain ⟨boundK, -⟩ := List.getElem?_eq_some_iff.mp foundOne
    obtain ⟨boundL, -⟩ := List.getElem?_eq_some_iff.mp foundTwo
    simp only [List.length_singleton, Nat.lt_one_iff] at boundK boundL
    subst boundK boundL
    obtain rfl := List.mem_singleton.mp (List.mem_of_getElem? foundOne)
    obtain rfl := List.mem_singleton.mp (List.mem_of_getElem? foundTwo)
    obtain ⟨i, ⟨⟩⟩ := i
    obtain ⟨j, ⟨⟩⟩ := j
    obtain rfl : i = j := Subsingleton.elim (α := Fin 1) i j
    exact absurd HEq.rfl (different rfl)
  · exact fun different => absurd rfl different
  · exact fun c _ a _ w cell => absurd cell (no_buffer rfl rfl c a w)
  · rintro a w b v - (cell | cell) <;> exact absurd cell (no_reads_words b v)
  · rintro a w b v cell ⟨rfl, k, inside, rfl⟩
    obtain ⟨rfl, rfl⟩ := cellY cell
    simp only [Apart, Width.bytes, base]
    omega

theorem in_place_expected : InPlaceExpected := by
  refine ⟨?_, ?_⟩
  · let arguments : Memory := fun byte => if byte = 1 then 0x10 else 0
    have placeY : address (oneGroup arguments) 0 = 4096 := by decide
    refine ⟨oneGroup arguments, launchMemory 8 arguments, rfl, oneGroup_legal _ 8 (by decide),
      by simp [incrementKernel], oneGroup_kernarg arguments 8,
      ⟨(), _, (), (increment_holds ..).mpr fun _ => rfl⟩, ?_⟩
    intro _ y _ held layout given
    obtain rfl : incrementLayout = layout := Option.some.inj given
    exact increment_placed _ _ placeY rfl _
  · intro L before launch
    have placed := launch.placed () (fun j => element before (address L 0) j) ()
      ((increment_holds ..).mpr fun _ => rfl) _ rfl
    have cell {T : Type} (vector : T → Fin 1 → ℤ) := (occupies_words (L := L) (memory := before)
      (vector := vector) (increment_Y {}) _ _).mpr ⟨0, Nat.one_pos, rfl, rfl⟩
    have apart := placed.apartInputs 0 0 _ _ rfl rfl
      (by simp [StateViews.Shared, incrementKernel]) _ _ _ _ (cell _) (cell _)
    simp only [Apart, Width.bytes] at apart
    omega

theorem buffer_expected : BufferExpected := by
  intro L a width binding plain cell
  have pointerT : srcVar (𝕜 := ℚ) binding L "T" = some (.pointer (address L 0) (.float .bf16)) := by
    rw [srcVar, show binding "T" = some (.kernarg 0 (.pointer (.float .bf16))) by decide]
    simp only [load_pointer, loadNat_address]
  have pointerP : srcVar (𝕜 := ℚ) binding L "p" = some (.pointer (address L 16) (.int .w32 true)) := by
    rw [srcVar, show binding "p" = some (.kernarg 16 (.pointer (.int .w32 true))) by decide]
    simp only [load_pointer, loadNat_address]
  have countN : srcVar (𝕜 := ℚ) binding L "n" = some (.int (L.kernarg.read 24).toInt) := by
    rw [srcVar, show binding "n" = some (.kernarg 24 (.int .w32 true)) by decide]
    simp only [load_int, loadInt_word]
  have rankT : ((List.range 8).takeWhile fun k =>
      (binding ("T" ++ "." ++ "shape" ++ "[" ++ toString k ++ "]")).isSome).length = 2 := by decide
  have rankP : ((List.range 8).takeWhile fun k =>
      (binding ("p" ++ "." ++ "shape" ++ "[" ++ toString k ++ "]")).isSome).length = 0 := by decide
  have dimsT : bufferDims ℚ binding L "T" = some [(2, (L.kernarg.read 8).toInt), (3, 1)] := by
    have shape0 : binding ("T" ++ "." ++ "shape" ++ "[" ++ toString 0 ++ "]") =
      some (.compileTime 2) := by decide
    have shape1 : binding ("T" ++ "." ++ "shape" ++ "[" ++ toString 1 ++ "]") =
      some (.compileTime 3) := by decide
    have stride0 : binding ("T" ++ "." ++ "stride" ++ "[" ++ toString 0 ++ "]") =
      some (.kernarg 8 (.int .w32 true)) := by decide
    have stride1 : binding ("T" ++ "." ++ "stride" ++ "[" ++ toString 1 ++ "]") =
      some (.compileTime 1) := by decide
    simp only [bufferDims, rankT]
    simp only [show List.range 2 = [0, 1] from rfl, List.mapM_cons, List.mapM_nil, srcVar, shape0,
      shape1, stride0, stride1, load_int, loadInt_word]
    rfl
  have dimsP : bufferDims ℚ binding L "p" = none := by
    simp only [bufferDims, rankP, ite_true]
  have given : allocation ℚ binding L { plain with allocated := some (.var "p", .var "n") } =
      some ((address L 16 : ℤ), SrcType.int .w32 true, (L.kernarg.read 24).toInt) := by
    simp [allocation, cellsRead, eval, pointerP, countN, SrcValue.toInt]
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    · rintro ⟨c, ⟨name, base, target, dims, named, pointer, stored, sizes, inside, rfl⟩ |
        ⟨_, _, _, _, raw, _⟩⟩
      · obtain rfl : "T" = name := Option.some.inj named
        rw [pointerT, Option.some.injEq, SrcValue.pointer.injEq] at pointer
        obtain ⟨rfl, rfl⟩ := pointer
        rw [dimsT, Option.some.injEq] at sizes
        subst sizes
        obtain rfl : Width.w16 = width := Option.some.inj stored
        cases inside with
        | @cons i _ _ _ inI rest =>
          cases rest with
          | @cons j _ _ _ inJ rest =>
            cases rest
            refine ⟨rfl, i, j, inI.1, inI.2, inJ.1, inJ.2, ?_⟩
            simp [bytes_w16]
            ring
      · simp [allocation, plain] at raw
    · rintro ⟨rfl, i, j, lowI, highI, lowJ, highJ, rfl⟩
      refine ⟨[i, j], .inl ⟨"T", _, _, _, rfl, pointerT, rfl, dimsT,
        .cons ⟨lowI, highI⟩ (.cons ⟨lowJ, highJ⟩ .nil), ?_⟩⟩
      simp [bytes_w16]
      ring
  · constructor
    · rintro ⟨c, ⟨_, _, _, _, named, _⟩ | ⟨base, target, count, k, raw, stored, rfl, low, high, rfl⟩⟩
      · simp [plain] at named
      · rw [given, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq] at raw
        obtain ⟨rfl, rfl, rfl⟩ := raw
        obtain rfl : Width.w32 = width := Option.some.inj stored
        exact ⟨rfl, k, low, high, by simp [bytes_w32, mul_comm]⟩
    · rintro ⟨rfl, k, low, high, rfl⟩
      exact ⟨[k], .inr ⟨_, _, _, k, given, rfl, rfl, low, high, by simp [bytes_w32, mul_comm]⟩⟩
  · rintro ⟨c, cell⟩
    exact no_buffer rfl rfl c a width cell
  · rintro ⟨c, ⟨name, base, target, dims, named, _, _, sizes, _⟩ | ⟨_, _, _, _, raw, _⟩⟩
    · obtain rfl : "p" = name := Option.some.inj named
      simp [dimsP] at sizes
    · simp [allocation, plain] at raw

theorem read_cell_expected : ReadCellExpected := by
  intro L memory a width binding view
  have argument (name : String) (offset : ℕ)
      (bound : binding name = some (.kernarg offset (.pointer (.int .w32 true)))) :
      srcVar (𝕜 := ℚ) binding L name = some (.pointer (address L offset) (.int .w32 true)) := by
    simp only [srcVar, bound, load_pointer, loadNat_address]
  have pX := argument "X" 0 (by decide)
  have pO := argument "offsets" 8 (by decide)
  have name : (Layout.Expr.get (.var "offsets") (.lit 2)).toString = "offsets[2]" := by decide
  have unbound : (binding "offsets[2]").isSome = false := by decide
  have moved : (address L 8 : ℤ) + 2 * (4 : ℕ) = ((address L 8 + 8 : ℕ) : ℤ) := by push_cast; ring
  have offset : eval (𝕜 := ℚ) binding L memory (.get (.var "offsets") (.lit 2)) =
      some (.int (memory.read (address L 8 + 8)).toInt) := by
    simp only [eval, name, unbound, pO, Bool.false_eq_true, ite_false, Option.bind_eq_bind,
      Option.bind_some, SrcValue.add, SrcType.width?, Option.map_some, Width.bytes, moved, deref,
      read, Int.toNat_natCast, load_int, loadInt_word]
    exact ite_eq_right (by omega)
  constructor
  · have cells : cellsRead (𝕜 := ℚ) binding L memory (elementExpr view ()) =
        [((address L 8 : ℤ) + 8, .w32)] := by
      simp only [elementExpr, view, entry, cellsRead, name, unbound, Bool.false_eq_true, ite_false,
        eval, pO, Option.bind_eq_bind, Option.bind_some, SrcValue.add, SrcType.width?,
        Option.map_some, Width.bytes, Option.toList_some, List.nil_append]
      norm_num
    constructor
    · rintro ⟨⟨⟩, member⟩
      rw [cells, List.mem_singleton] at member
      exact Prod.mk.inj member
    · rintro ⟨rfl, rfl⟩
      exact ⟨(), by rw [cells]; exact List.mem_singleton_self _⟩
  · have place : eval (𝕜 := ℚ) binding L memory (elementExpr view ()) = some (.pointer
        (address L 0 + 4 * (memory.read (address L 8 + 8)).toInt) (.int .w32 true)) := by
      change ((eval (𝕜 := ℚ) binding L memory (.var "X")).bind fun a =>
        (eval (𝕜 := ℚ) binding L memory (.get (.var "offsets") (.lit 2))).bind (a.add ·)) = _
      rw [offset]
      simp only [eval, pX, Option.bind_some, SrcValue.add, SrcType.width?, Option.map_some,
        Width.bytes, mul_comm]
      rfl
    simp only [CellAt, place]
    constructor
    · rintro ⟨-, target, same, width⟩
      simp only [Option.some.injEq, SrcValue.pointer.injEq] at same
      obtain ⟨rfl, rfl⟩ := same
      exact ⟨rfl, (Option.some.inj width).symm⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨rfl, _, rfl, rfl⟩

/-! ### Verified programs -/

theorem verified_expected : VerifiedExpected := by
  intro target program entry verified L before n size launch firmware waves start starts
  obtain ⟨spaced, finishes, states⟩ := Machine.meets_expected _ _ _ _ _ _ _ _ _
    (verified.correct firmware L before launch waves start starts)
  refine ⟨spaced, finishes, fun m reached => ?_⟩
  obtain ⟨fine, harmless, -⟩ := states m reached
  refine ⟨harmless fun _ => id, fine, fun done memory left => ?_⟩
  have result := Machine.meets_leaves_expected _ _ _ _ _ _ _ _ _ (verified.correct firmware L before launch waves start starts)
    m reached done memory left
  exact ⟨(post_expected L before memory n size).mp result.1,
    (footprint_expected L before memory n size).2.2.2.mp result.2⟩

/-- States of a program that ends at once: memory is untouched and each wave is about to end or has
ended. -/
structure Ending {Group : Type} {waves : ℕ} (memory : Memory) (m : Machine Group waves) : Prop where
  global : m.global = memory
  settled : ∀ byte, m.Settled byte
  idle : ∀ g i, (m.wave g i).vm = [] ∧ (m.wave g i).lgkm = [] ∧ (m.wave g i).flat = []
  status : ∀ g i, (m.wave g i).status = .running ∨ (m.wave g i).status = .done

/-- The waves that have not ended. -/
def unfinished {Group : Type} [Fintype Group] {waves : ℕ} (m : Machine Group waves) : ℕ :=
  (Finset.univ.filter fun place : Group × Fin waves => (m.wave place.1 place.2).status ≠ .done).card

theorem Ending.step {Group : Type} [DecidableEq Group] [Fintype Group] {waves : ℕ}
    {memory : Memory} {m m' : Machine Group waves} (ending : Ending memory m)
    (step : m.Step exitProgram m') : Ending memory m' ∧ unfinished m' < unfinished m := by
  cases step with
  | issue g i issue =>
    cases issue with
    | regs _ fetch effect | memory _ fetch effect | wait _ fetch effect | barrier _ fetch effect =>
      cases fetch
      simp [Instr.effect] at effect
    | exit running =>
      have wave (h : Group) (j : Fin waves) :
          (m.setWave g i { m.wave g i with status := .done }).wave h j =
            if h = g ∧ j = i then { m.wave g i with status := .done } else m.wave h j := by
        by_cases group : h = g
        · subst group
          by_cases index : j = i
          · subst index; simp [Machine.setWave]
          · simp [Machine.setWave, index]
        · simp [Machine.setWave, group]
      refine ⟨⟨ending.global, ending.settled, fun h j => ?_, fun h j => ?_⟩, ?_⟩
      · rw [wave]; split
        · exact ending.idle g i
        · exact ending.idle h j
      · rw [wave]; split
        · exact .inr rfl
        · exact ending.status h j
      · refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ⟨(g, i), ?_, ?_⟩)
        · intro place
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, wave]
          split
          · exact fun wrong => absurd rfl wrong
          · exact id
        · simp [running]
        · simp [wave]
  | completeVm g i head => simp [(ending.idle g i).1] at head
  | completeLgkm g i member => simp [(ending.idle g i).2.1] at member
  | completeFlat g i member => simp [(ending.idle g i).2.2] at member
  | release g waiting =>
    obtain ⟨i, atBarrier⟩ := waiting
    rcases ending.status g i with other | other <;> simp [other] at atBarrier

theorem exit_correct {Group : Type} [DecidableEq Group] [Fintype Group] {waves : ℕ}
    (access : Access) {start : Machine Group waves}
    (ending : Ending start.global start) :
    start.Correct exitProgram access start.global (unfinished start) := by
  have reached : ∀ m, Machine.Reachable exitProgram start m → Ending start.global m := by
    intro m reachable
    induction reachable with
    | start => exact ending
    | step _ step previous => exact (previous.step step).1
  refine ⟨?_, ?_, ?_, ?_, fun m reachable _ => (reached m reachable).global, fun m reachable _ memory left =>
    (funext fun byte => ((reached m reachable).settled byte).stays left).trans (reached m reachable).global⟩
  · rintro m reachable g i ⟨-, fault⟩
    simp [exitProgram, Wave.Blocked, (reached m reachable).idle g i, Instr.effect] at fault
  · rintro m reachable ⟨g, i, _, _, _, op, member, _⟩
    simp [Wave.outstanding, (reached m reachable).idle g i] at member
  · intro m reachable unfinished
    simp only [Machine.Finished, not_forall] at unfinished
    obtain ⟨g, i, running⟩ := unfinished
    have running := ((reached m reachable).status g i).resolve_right running
    exact ⟨_, .issue g i (.exit running rfl rfl
      (by simp [Wave.outstanding, (reached m reachable).idle g i]))⟩
  · intro run steps first step
    have falls : ∀ k ≤ steps, Ending start.global (run k) ∧ unfinished (run k) + k ≤ unfinished start := by
      intro k inside
      induction k with
      | zero => rw [first]; exact ⟨ending, le_rfl⟩
      | succ k previous =>
        have previous := previous (by omega)
        have next := previous.1.step (step k (by omega))
        exact ⟨next.1, by omega⟩
    have := (falls steps le_rfl).2
    omega

theorem starts_ending {abi : Abi} {firmware : Firmware} {L : Dispatch} {entry : ℕ} {memory : Memory}
    {waves : ℕ} {start : Machine L.Group waves} (starts : L.Starts abi firmware entry memory start) :
    Ending start.global start :=
  ⟨rfl, Machine.settled_of_stale starts.coherent, fun g i => (starts.wave g i).fresh.2.2, fun g i => .inl (starts.wave g i).fresh.2.1⟩

theorem empty_lowered {T : Type} (binding : Binding) (L : Dispatch) (values : T) (memory : Memory) :
    lower (𝕜 := ℚ) binding L [] values memory := fun _ member => absurd member List.not_mem_nil

theorem empty_placed (binding : Binding) (L : Dispatch) (memory : Memory) (abi : Abi)
    (stateViews : StateViews) :
    Placed ℚ binding L memory ({} : Layout Unit Unit Unit) abi stateViews := by
  constructor <;> simp

theorem empty_launch : emptyKernel.pre ℚ (oneGroup fun _ => 0) (launchMemory 8 fun _ => 0) := by
  refine ⟨rfl, oneGroup_legal _ 8 (by decide), by simp [emptyKernel], oneGroup_kernarg _ 8,
    ⟨(), (), (), ?_⟩, ?_⟩
  · exact ⟨trivial, empty_lowered _ _ _ _⟩
  · intro _ _ _ _ layout given
    obtain rfl : ({} : Layout Unit Unit Unit) = layout := Option.some.inj given
    exact empty_placed _ _ _ _ _

/-- A wave that ends at once issues nothing else. -/
theorem exit_spaced {Group : Type} [DecidableEq Group] {waves : ℕ} (target : Target)
    (start : Machine Group waves) : start.Spaced target exitProgram := by
  intro g i list m issued
  have path := Machine.issued_path_expected _ _ _ _ _ _ _ _ issued
  cases path with
  | nil => rfl
  | last fetch => cases fetch; rfl
  | step fetch successor _ => cases fetch; exact absurd successor List.not_mem_nil

theorem exit_program_expected : ExitProgramExpected := by
  intro target entry
  constructor
  · refine ⟨fun _ => rfl, ⟨_, _, empty_launch⟩, ?_⟩
    · intro _ _ before _ _ start starts
      refine Machine.meets_mono_expected _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => id) (fun _ _ _ => False.elim)
        (fun _ => id) (Machine.meets_one_expected _ _ _ _ _ _ _ ?_)
      refine ⟨start.global, _, ⟨exit_spaced _ _, exit_correct _ (starts_ending starts)⟩, ?_, ?_⟩
      · intro _ _ _ _
        exact empty_lowered _ _ _ _
      · intro byte _
        rw [starts.global]
  · intro verified
    let before : Memory := fun byte => if byte = 8192 then 1 else launchMemory 24 copyArguments byte
    have kernarg : (oneGroup copyArguments).KernargIn copyKernel.abi before := by
      intro k inside
      have held := oneGroup_kernarg copyArguments 24 k inside
      simp only [before]
      rw [ite_eq_right (by simp only [oneGroup]; omega)]
      exact held
    have launch := copy_launch before kernarg
    obtain ⟨start, starts⟩ := starts_exists copyKernel.abi .plain _ entry before launch.legal
    obtain ⟨-, ⟨m, reached, done⟩, right⟩ :=
      verified_expected _ _ _ verified _ _ 4 (by decide) launch _ _ start starts
    have copied := ((right m reached).2.2 done m.global m.leaves_global).1 0 (by omega)
    have same := (exit_correct
      (copyKernel.access ℚ (oneGroup copyArguments) before) (starts_ending starts)).result m reached done
    rw [same, starts.global] at copied
    exact absurd copied (by decide)

theorem unspaced_rejected : UnspacedRejected := by
  intro target verified
  obtain ⟨start, starts⟩ := starts_exists emptyKernel.abi .plain (oneGroup fun _ => 0) 0
    (launchMemory 8 fun _ => 0) empty_launch.legal
  obtain ⟨_, spaced, -⟩ := verified.correct .plain _ _ empty_launch _ start starts
  let g : (oneGroup fun _ => 0).Group := (⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩)
  let i : Fin (oneGroup fun _ => 0).waves := ⟨0, by decide⟩
  have fresh := (starts.wave g i).fresh
  have pc : (start.wave g i).pc = 0 := fresh.1
  let program : Program := fun pc =>
    [Instr.vop1 .mov 0 (.scalar (.lit 0)), .movDpp 1 0 .rowHalfMirror, .endpgm][pc]?.map (·, 1)
  have first := Machine.Issued.issue (program := program) (start := start) (g := g) (i := i) (instr := .vop1 .mov 0 (.scalar (.lit 0))) (size := 1) .start
    (by rw [pc]; rfl) ⟨_, .regs fresh.2.1 (by rw [pc]; rfl) rfl, rfl⟩
  have second := first.issue (instr := .movDpp 1 0 .rowHalfMirror) (size := 1)
    (by rw [Machine.setWave_self, pc]; rfl)
    ⟨_, .regs (by rw [Machine.setWave_self]; exact fresh.2.1)
      (by rw [Machine.setWave_self, pc]; rfl) rfl, rfl⟩
  have wrong := spaced g i _ _ second
  cases target <;> exact absurd wrong (by decide)

theorem unsatisfiable_rejected : UnsatisfiableRejected := by
  intro target program entry verified
  obtain ⟨L, before, launch⟩ := verified.satisfiable
  exact in_place_expected.2 L before launch

end AMDGPU.Lowering.Contract
