import AMDGPU.Reconstruct.Summary
import AMDGPU.Symbolic.Replay.Code.BwdPreprocess950

/-! The global stores of the captured `_bwd_preprocess` kernel of gfx950 have one writer, for all pointers,
strides, extents and numbers of workgroups. The kernel stores one word for each row, head and batch entry. -/

namespace AMDGPU.Separation.BwdPreprocess950

open Symbolic Symbolic.Replay.BwdPreprocess950

set_option maxRecDepth 1000000

/-- Every lane is active. -/
def start : SymPoint := { regs := .launch [(126, 0xffffffff), (127, 0xffffffff)], pc := 64 }

evaluate_def result := run code [] 1000 [] start

theorem ran : run code [] 1000 [] start = .ok result := by kernel_rfl

theorem finished : result.1.finished = true := by kernel_rfl

def graph : Graph := result.1.regs.graph

def uniforms (i : Fin 8) : Uniform := launchUniform graph (64 * i)

/-- The buffer in `s[4:7]`. Its rows are 4 bytes long, and `s15` and `s14` hold the other two strides in
words. `s16` counts blocks of 64 rows, `s18` and `s17` index the other dimensions. -/
def tensors (rows : Nat) : List Tensor :=
  [{ low := 29, high := 237, size := 4
     dims := [⟨⟨4, []⟩, rows, some 16⟩, ⟨⟨0, [(15, 4)]⟩, 1, some 18⟩, ⟨⟨0, [(14, 4)]⟩, 1, some 17⟩] }]

def place (_ : Fin 8) (_ : Nat) (lane : Fin 64) : Nat × List Nat := (0, [lane, 0, 0])

theorem checked : check graph uniforms 14 (tensors 64) result.2 place = true := by kernel_rfl

/-- The check fails for blocks of 32 or 128 rows, if two lanes are said to share an element, and if two waves
store. -/
theorem rejected : check graph uniforms 14 (tensors 32) result.2 place = false ∧
    check graph uniforms 14 (tensors 128) result.2 place = false ∧
    check graph uniforms 14 (tensors 64) result.2 (fun _ _ lane => (0, [lane / 2, 0, 0])) = false ∧
    check graph (fun _ : Fin 2 => launchUniform graph 0) 14 (tensors 64) result.2
      (fun _ _ lane => (0, [lane, 0, 0])) = false := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> kernel_rfl

theorem pieces_eq : (globalPieces result.2).map (·.address) = [.buffer 29 237 234 65] := by kernel_rfl

/-- What the code computes for each lane. Only the first wave stores, and only rows below the row count, which
is the argument at byte 56. -/
def masked (i : Fin 8) (lane : Fin 64) : Masked where
  guard := if i = 0 then .less ⟨lane, [(16, 64)]⟩ ⟨0, [(142, 1)]⟩ else .const false
  offset := ⟨4 * lane, [(16, 256), (launchAtom 14 17, 4), (launchAtom 15 18, 4)]⟩
  outside := 0x80000000
where launchAtom (a b : Nat) := 2 ^ 16 + 256 * a + b

theorem masked_eq : ∀ (i : Fin 8) (lane : Fin 64),
    graph.masked (uniforms i) 14 lane 234 = some (masked i lane) := by
  decide +kernel

theorem low_node : graph.get 29 = some ⟨.sgpr 6, []⟩ := by kernel_rfl

theorem high_node : graph.get 237 = some ⟨.lanes (.bin .and), [30, 236]⟩ := by kernel_rfl

theorem upper_node : graph.get 30 = some ⟨.sgpr 7, []⟩ := by kernel_rfl

theorem limit_node : graph.get 236 = some ⟨.const 65535, []⟩ := by kernel_rfl

/-- The launch of a grid. `scalars` are the registers that all waves of a workgroup share. -/
structure Launch {Group : Type} (machine : Machine Group 8) (scalars : Group → SReg → Word)
    (base rows heads batches headStride batchStride : Nat) : Prop where
  registers : ∀ g i, Machine.Runs machine g i → ∀ index < 128,
    (machine.wave g i).regs.sgpr index = scalars g index
  items : ∀ g i, Machine.Runs machine g i → ∀ lane : Fin 64,
    ((machine.wave g i).regs.vgpr 0)[lane] = BitVec.ofNat 32 (64 * i.val + lane)
  base : ∀ g, (pair (scalars g 6) (scalars g 7 &&& 0xffff)).toNat = base
  /-- The strides count words. -/
  strides : ∀ g, 4 * (scalars g 15).toNat = headStride ∧ 4 * (scalars g 14).toNat = batchStride ∧
    headStride < 2 ^ 32 ∧ batchStride < 2 ^ 32
  /-- The rows of a head fit in its stride, and the heads in that of a batch entry. -/
  nested : 4 * rows ≤ headStride ∧ (heads - 1) * headStride + 4 * rows ≤ batchStride ∧
    (batches - 1) * batchStride + ((heads - 1) * headStride + 4 * rows) ≤ 2 ^ 32
  rows : 0 < rows ∧ rows < 2 ^ 31 ∧ ∀ g, machine.global.read
    ((pair (scalars g 0) (scalars g 1)).toNat + 56) = BitVec.ofNat 32 rows
  groups : ∀ g h, scalars g 16 = scalars h 16 → scalars g 18 = scalars h 18 →
    scalars g 17 = scalars h 17 → g = h
  heads : ∀ g, (scalars g 18).toNat < heads
  batches : ∀ g, (scalars g 17).toNat < batches
  blocks : ∀ g, 64 * (scalars g 16).toNat + 64 ≤ 2 ^ 31

/-- The tensor and the coordinates of this launch. -/
theorem layout {Group : Type} {machine : Machine Group 8} {scalars : Group → SReg → Word}
    {base rows heads batches headStride batchStride : Nat} (wf : graph.Wf)
    (launch : Launch machine scalars base rows heads batches headStride batchStride) :
    Layout machine graph result.2 uniforms 14 (tensors 64) place
      (fun g => launchAtoms (scalars g) machine.global)
      [⟨base, 4, [⟨4, rows⟩, ⟨headStride, heads⟩, ⟨batchStride, batches⟩]⟩] := by
  have one : ∀ g, ∀ index < 128, launchAtoms (scalars g) machine.global index = scalars g index := by
    intro g index small
    unfold launchAtoms
    dsimp only
    rw [ite_eq_left (Nat.lt_trans small (by decide)), ite_eq_left small]
  have stride (g : Group) (index : Nat) (small : index < 128) (bound : 4 * (scalars g index).toNat < 2 ^ 32) :
      ((⟨0, [(index, 4)]⟩ : Affine).value (launchAtoms (scalars g) machine.global)).toNat =
        4 * (scalars g index).toNat := by
    simp only [Affine.value, List.foldr_cons, List.foldr_nil, one g index small]
    rw [show BitVec.ofNat 32 0 = 0#32 from rfl, BitVec.add_zero, BitVec.toNat_mul]
    exact Nat.mod_eq_of_lt bound
  have only {n : Nat} {tensor : Tensor} (found : (tensors 64)[n]? = some tensor) : n = 0 := by
    have := (List.getElem?_eq_some_iff.mp found).1
    simpa [tensors] using this
  constructor
  · intro g i runs
    exact launch_uniform_expected graph (storeEnv machine graph result.2 g i) (64 * i) (scalars g) wf
      (launch.registers g i runs) (launch.items g i runs)
  · rfl
  · intro g i runs n tensor region found same lane
    obtain rfl := only found
    cases found
    cases same
    have word (index : Nat) (small : index < 128) :
        (storeEnv machine graph result.2 g i).regs.sgpr index = scalars g index :=
      launch.registers g i runs index small
    rw [Graph.value_of_get _ wf low_node, Graph.value_of_get _ wf high_node]
    show (pair ((storeEnv machine graph result.2 g i).regs.sgpr 6)
      (graph.value (storeEnv machine graph result.2 g i) 30 lane &&&
        graph.value (storeEnv machine graph result.2 g i) 236 lane)).toNat = base
    rw [Graph.value_of_get _ wf upper_node, Graph.value_of_get _ wf limit_node, word 6 (by decide)]
    show (pair (scalars g 6) ((storeEnv machine graph result.2 g i).regs.sgpr 7 &&& 0xffff)).toNat = base
    rw [word 7 (by decide)]
    exact launch.base g
  · intro g n tensor region found same
    obtain rfl := only found
    cases found
    cases same
    obtain ⟨headWords, batchWords, headSmall, batchSmall⟩ := launch.strides g
    simp only [List.map_cons, List.map_nil, stride g 15 (by decide) (headWords ▸ headSmall),
      stride g 14 (by decide) (batchWords ▸ batchSmall), headWords, batchWords]
    rfl
  · intro region member
    obtain rfl := List.mem_singleton.mp member
    have := launch.nested
    have := launch.rows.1
    have first : (rows - 1) * 4 + 4 = 4 * rows := by omega
    simp only [Nested, span, first, and_true]
    omega
  · exact List.pairwise_singleton _ _
  · intro g h tensor member same
    obtain rfl := List.mem_singleton.mp member
    have equal (dim : Dim) (inside : dim ∈ (tensors 64)[0].dims) (atom : Nat) (small : atom < 128)
        (found : dim.group = some atom) : scalars g atom = scalars h atom := by
      have := same dim inside atom found
      rwa [one g atom small, one h atom small] at this
    exact launch.groups g h
      (equal _ (List.mem_cons_self) 16 (by decide) rfl)
      (equal _ (List.mem_cons_of_mem _ List.mem_cons_self) 18 (by decide) rfl)
      (equal _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) 17 (by decide) rfl)
  · intro g i runs n piece found lane tensor region foundTensor same _ enabled
    cases foundTensor
    cases same
    have shape := masked_eq i lane
    have address : piece.address = .buffer 29 237 234 65 := by
      have member := List.mem_map_of_mem (f := (·.address)) (List.mem_of_getElem? found)
      rw [pieces_eq] at member
      exact List.mem_singleton.mp member
    have guard := enabled 29 237 234 65 _ address shape
    by_cases first : i = 0
    swap
    · simp only [masked, first, ite_false] at guard
      cases guard
    simp only [masked, first, ite_true, Guard.holds, Affine.value, List.foldr_cons, List.foldr_nil] at guard
    have count : launchAtoms (scalars g) machine.global 142 = BitVec.ofNat 32 rows := by
      rw [← launch.rows.2.2 g]; rfl
    rw [one g 16 (by decide), count] at guard
    have blocks := launch.blocks g
    have small := launch.rows.2.1
    have below : 64 * (scalars g 16).toNat + lane.val < rows := by
      have left : (BitVec.ofNat 32 64 * scalars g 16 + BitVec.ofNat 32 lane.val).toNat =
          64 * (scalars g 16).toNat + lane.val := by
        rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        have := lane.isLt
        omega
      have right : (BitVec.ofNat 32 1 * BitVec.ofNat 32 rows + BitVec.ofNat 32 0).toNat = rows := by
        rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        omega
      rw [BitVec.slt_eq_ult_of_msb_eq] at guard
      · rw [BitVec.ult_eq_decide, left, right] at guard
        exact of_decide_eq_true guard
      · rw [BitVec.msb_eq_decide, BitVec.msb_eq_decide, left, right]
        have := lane.isLt
        simp only [Nat.reduceSub, decide_eq_decide]
        omega
    show InRange [⟨4, rows⟩, ⟨headStride, heads⟩, ⟨batchStride, batches⟩]
      [lane.val + 64 * (launchAtoms (scalars g) machine.global 16).toNat,
        0 + 1 * (launchAtoms (scalars g) machine.global 18).toNat,
        0 + 1 * (launchAtoms (scalars g) machine.global 17).toNat]
    rw [one g 16 (by decide), one g 18 (by decide), one g 17 (by decide)]
    have := launch.heads g
    have := launch.batches g
    simp only [InRange, and_true]
    omega

theorem wf_of_launch {Group : Type} [DecidableEq Group] {machine : Machine Group 8} {P : Plan Group 8}
    (launched : Launched P machine 64 [(126, 0xffffffff), (127, 0xffffffff)]) {g : Group} {i : Fin 8}
    (runs : Machine.Runs machine g i) : graph.Wf :=
  (Footprint.formed_of_run ⟨fun _ => False, fun _ => False, 0⟩ (code_eq ▸ Code.of_entries entries) ran launched runs).1

/-- Every global store of the grid has one writer. -/
theorem one_writer {Group : Type} [DecidableEq Group] {machine : Machine Group 8} {P : Plan Group 8}
    (launched : Launched P machine 64 [(126, 0xffffffff), (127, 0xffffffff)]) {scalars : Group → SReg → Word}
    {base rows heads batches headStride batchStride : Nat}
    (launch : Launch machine scalars base rows heads batches headStride batchStride) :
    OneWriter (Footprint.allStores machine graph result.2).global := by
  by_cases some : ∃ g i, Machine.Runs machine g i
  · obtain ⟨g, i, runs⟩ := some
    have wf := wf_of_launch launched runs
    exact check_expected Group 8 machine graph result.2 uniforms 14 (tensors 64) place _ _ wf checked
      (layout wf launch)
  · intro v w a member
    simp only [Footprint.allStores, ite_eq_right fun runs => some ⟨_, _, runs⟩] at member
    cases member

theorem piece_eq : (globalPieces result.2)[0]? = some ⟨0, 0, .buffer 29 237 234 65, 0, 4, 227⟩ := by kernel_rfl

theorem mask_node : graph.get 0 = some ⟨.const 0xffffffff, []⟩ := by kernel_rfl

theorem records_node : graph.get 65 = some ⟨.const 0x7ffffffe, []⟩ := by kernel_rfl

theorem full_mask : ∀ lane : Fin 64, (maskOf (BitVec.ofNat 32 0xffffffff) (BitVec.ofNat 32 0xffffffff))[lane] = true := by
  decide

/-- After the grid, the word of each row that a workgroup computes is the value of node 227 of the run. This is an
LDS word, which holds the result of the row. -/
theorem row_value {Group : Type} [DecidableEq Group] {machine : Machine Group 8} {P : Plan Group 8}
    (launched : Launched P machine 64 [(126, 0xffffffff), (127, 0xffffffff)]) {scalars : Group → SReg → Word}
    {base rows heads batches headStride batchStride : Nat}
    (launch : Launch machine scalars base rows heads batches headStride batchStride)
    (small : (batches - 1) * batchStride + ((heads - 1) * headStride + 4 * rows) < 0x7ffffffe)
    {memory : Memory} (holds : Summary.Holds machine graph result.2 memory) (g : Group)
    (runs : Machine.Runs machine g 0) (lane : Fin 64) (row : Nat) (at_row : row = 64 * (scalars g 16).toNat + lane)
    (below : row < rows) :
    ∀ k < 4, memory (base + (4 * row + headStride * (scalars g 18).toNat + batchStride * (scalars g 17).toNat) + k) =
      wordByte (graph.value (storeEnv machine graph result.2 g 0) 227 lane) k := by
  have wf := wf_of_launch launched runs
  have placed := layout wf launch
  have one : ∀ index < 128, launchAtoms (scalars g) machine.global index = scalars g index := by
    intro index less
    unfold launchAtoms
    dsimp only
    rw [ite_eq_left (Nat.lt_trans less (by decide)), ite_eq_left less]
  have uniform := placed.uniform g 0 runs
  have products : ∀ a b c, launchProduct a b = some c → launchAtoms (scalars g) machine.global a *
      launchAtoms (scalars g) machine.global b = launchAtoms (scalars g) machine.global c := uniform.product
  let element := [row, (scalars g 18).toNat, (scalars g 17).toNat]
  let axes : List Axis := [⟨4, rows⟩, ⟨headStride, heads⟩, ⟨batchStride, batches⟩]
  have inside : InRange axes element := ⟨below, launch.heads g, launch.batches g, trivial⟩
  have extent : offset axes element + 4 ≤ (batches - 1) * batchStride + ((heads - 1) * headStride + 4 * rows) := by
    have := offset_span (size := 4) inside
    have := launch.rows.1
    simp only [axes, span] at *
    omega
  obtain ⟨headWords, batchWords, -, -⟩ := launch.strides g
  -- The guard of the lane holds, so its offset is the one of the element.
  have guard : (masked 0 lane).guard.holds (launchAtoms (scalars g) machine.global) = true := by
    have count : launchAtoms (scalars g) machine.global 142 = BitVec.ofNat 32 rows := by
      rw [← launch.rows.2.2 g]; rfl
    have bound := launch.rows.2.1
    simp only [masked, ite_true, Guard.holds, Affine.value, List.foldr_cons, List.foldr_nil, count, one 16 (by decide)]
    have left : (BitVec.ofNat 32 64 * scalars g 16 + BitVec.ofNat 32 lane.val).toNat = row := by
      rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      have := lane.isLt
      omega
    have right : (BitVec.ofNat 32 1 * BitVec.ofNat 32 rows + BitVec.ofNat 32 0).toNat = rows := by
      rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    rw [BitVec.slt_eq_ult_of_msb_eq, BitVec.ult_eq_decide, left, right]
    · exact decide_eq_true below
    · rw [BitVec.msb_eq_decide, BitVec.msb_eq_decide, left, right]
      simp only [Nat.reduceSub, decide_eq_decide]
      omega
  have offsetValue : graph.value (storeEnv machine graph result.2 g 0) 234 lane =
      BitVec.ofNat 32 (offset axes element) := by
    rw [graph.masked_sound wf uniform (masked_eq 0 lane), Masked.value, guard, ite_eq_left rfl]
    have self (x : Word) : x = BitVec.ofNat 32 x.toNat := BitVec.eq_of_toNat_eq (by simp)
    have batch := products 14 17 _ rfl
    have head := products 15 18 _ rfl
    rw [one 14 (by decide), one 17 (by decide)] at batch
    rw [one 15 (by decide), one 18 (by decide)] at head
    change _ = launchAtoms (scalars g) machine.global (2 ^ 16 + 256 * 14 + 17) at batch
    change _ = launchAtoms (scalars g) machine.global (2 ^ 16 + 256 * 15 + 18) at head
    simp only [masked, masked.launchAtom, Affine.value, List.foldr_cons, List.foldr_nil, ← batch, ← head,
      one 16 (by decide)]
    rw [self (scalars g 14), self (scalars g 15), self (scalars g 16), self (scalars g 17), self (scalars g 18)]
    simp only [← BitVec.ofNat_mul, ← BitVec.ofNat_add]
    refine congrArg _ ?_
    simp only [axes, element, offset, ← headWords, ← batchWords, at_row]
    ring
  have address : Symbolic.Address.byte? (storeEnv machine graph result.2 g 0) graph 0 lane (.buffer 29 237 234 65) =
      some ((pair (graph.value (storeEnv machine graph result.2 g 0) 29 lane)
        (graph.value (storeEnv machine graph result.2 g 0) 237 lane)).toNat +
          (graph.value (storeEnv machine graph result.2 g 0) 234 lane).toNat + 0) := by
    refine ite_eq_left ?_
    rw [offsetValue, Graph.value_of_get _ wf records_node, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    show offset axes element + 0 < (BitVec.ofNat 32 0x7ffffffe).toNat
    rw [BitVec.toNat_ofNat]
    omega
  have active : (laneMask (storeEnv machine graph result.2 g 0) graph 0 0)[lane] = true := by
    simp only [laneMask, Graph.value_of_get _ wf mask_node]
    exact full_mask lane
  obtain ⟨tensor, region, foundTensor, foundRegion, -, stored⟩ := Summary.element_expected Group 8 machine graph result.2
    uniforms 14 (tensors 64) place _ _ memory wf checked placed holds g 0 runs 0 _ lane _ piece_eq active address
  cases foundTensor
  cases foundRegion
  have same : indices (launchAtoms (scalars g) machine.global) ((tensors 64)[0]'(by decide)).dims [lane.val, 0, 0] =
      element := by
    show [lane.val + 64 * (launchAtoms (scalars g) machine.global 16).toNat,
      0 + 1 * (launchAtoms (scalars g) machine.global 18).toNat,
      0 + 1 * (launchAtoms (scalars g) machine.global 17).toNat] = _
    rw [one 16 (by decide), one 18 (by decide), one 17 (by decide), Nat.zero_add, Nat.one_mul, Nat.zero_add,
      Nat.one_mul, Nat.add_comm, ← at_row]
  intro k less
  have value := stored k less
  have position : offset axes element = 4 * row + headStride * (scalars g 18).toNat + batchStride * (scalars g 17).toNat := by
    simp only [axes, element, offset]; omega
  rw [← position, ← same]
  exact value

end AMDGPU.Separation.BwdPreprocess950
