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

evaluate_def table := (.ok ((List.range 8).map fun i => graph.wides (launchUniform graph (64 * i))) :
  Except Unit (List (Log (Option Wide))))

theorem table_eq : (List.range 8).map (fun i => graph.wides (launchUniform graph (64 * i))) = table := by kernel_rfl

def forms (i : Fin 8) : Log (Option Wide) := table[i.val]'(by rw [← table_eq]; simp)

theorem forms_eq (i : Fin 8) : graph.wides (uniforms i) = forms i := by
  unfold forms uniforms
  simp only [← table_eq, List.getElem_map, List.getElem_range]

/-- The buffer in `s[4:7]`. Its rows are 4 bytes long, and `s15` and `s14` hold the other two strides in
words. `s16` counts blocks of 64 rows, `s18` and `s17` index the other dimensions. -/
def tensors (rows : Nat) : List Tensor :=
  [{ pointers := [(29, 237)], size := 4
     dims := [⟨⟨4, []⟩, rows, some 16⟩, ⟨⟨0, [(15, 4)]⟩, 1, some 18⟩, ⟨⟨0, [(14, 4)]⟩, 1, some 17⟩] }]

def place (_ : Fin 8) (_ : Nat) (lane : Fin 64) : Nat × List Nat := (0, [lane, 0, 0])

theorem checked : check graph uniforms forms 14 (tensors 64) result.2 place = true := by kernel_rfl

/-- The check fails for blocks of 32 or 128 rows, if two lanes are said to share an element, and if two waves
store. -/
theorem rejected : check graph uniforms forms 14 (tensors 32) result.2 place = false ∧
    check graph uniforms forms 14 (tensors 128) result.2 place = false ∧
    check graph uniforms forms 14 (tensors 64) result.2 (fun _ _ lane => (0, [lane / 2, 0, 0])) = false ∧
    check graph (fun _ : Fin 2 => launchUniform graph 0) (fun _ => forms 0) 14 (tensors 64) result.2
      (fun _ _ lane => (0, [lane, 0, 0])) = false := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> kernel_rfl

theorem pieces_eq : (globalPieces result.2).map (·.address) = [.buffer 29 237 234 65] := by kernel_rfl

/-- The waves after the first store nothing. -/
theorem idle : ∀ (i : Fin 8), i ≠ 0 → ∀ piece ∈ globalPieces result.2, ∀ lane : Fin 64,
    silent graph (forms i) 14 piece lane = true := by
  have all : ((List.finRange 8).all fun i => i == 0 || (globalPieces result.2).all fun piece =>
      (List.finRange 64).all fun lane => silent graph (forms i) 14 piece lane) = true := by kernel_rfl
  intro i later piece member lane
  have := List.all_eq_true.mp all i (List.mem_finRange i)
  rw [Bool.or_eq_true, beq_iff_eq] at this
  exact List.all_eq_true.mp (List.all_eq_true.mp (this.resolve_left later) piece member) lane (List.mem_finRange lane)

theorem offset_node : graph.get 234 = some ⟨.lanes .select, [233, 230, 69]⟩ := by kernel_rfl

-- The condition of the store in the first wave.
evaluate_def guard := match graph.wideGuard (forms 0) 14 233 with
  | some guard => .ok guard
  | none => (.error () : Except Unit WideGuard)

theorem guard_eq : graph.wideGuard (forms 0) 14 233 = some guard := by kernel_rfl

theorem guard_on : guard.on = Lanes.ones := by kernel_rfl

/-- It is `64 * s16 + lane < rows`, where the argument at byte 56 is the row count. -/
theorem guard_forms : ∀ lane : Fin 64, guard.test.map (fun test => (laneForm test.1 lane, laneForm test.2 lane)) =
    some (⟨lane, [(16, 64)]⟩, ⟨0, [(142, 1)]⟩) := by
  decide +kernel

evaluate_def outside := match (forms 0).get 69 with
  | some (some form) => .ok form
  | _ => (.error () : Except Unit Wide)

theorem outside_eq : ((forms 0).get 69).join = some outside := by kernel_rfl

theorem outside_beyond : ∀ lane : Fin 64, beyond graph ⟨0, 0, .buffer 29 237 234 65, 0, 4, 227⟩ (laneForm outside lane) = true := by
  decide +kernel

theorem offset_eq : ∀ lane : Fin 64, ((forms 0).get 230).join.map (laneForm · lane) =
    some ⟨4 * lane, [(16, 256), (2 ^ 16 + 256 * 14 + 17, 4), (2 ^ 16 + 256 * 15 + 18, 4)]⟩ := by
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

theorem all_pieces : globalPieces result.2 = [⟨0, 0, .buffer 29 237 234 65, 0, 4, 227⟩] := by kernel_rfl

/-- The comparison of the guard says that the row exists. -/
theorem row_guard {Group : Type} {machine : Machine Group 8} {scalars : Group → SReg → Word}
    {base rows heads batches headStride batchStride : Nat}
    (launch : Launch machine scalars base rows heads batches headStride batchStride) (g : Group) (lane : Fin 64) :
    ((⟨lane, [(16, 64)]⟩ : Affine).value (launchAtoms (scalars g) machine.global unnamed)).slt
      ((⟨0, [(142, 1)]⟩ : Affine).value (launchAtoms (scalars g) machine.global unnamed)) = true ↔
      64 * (scalars g 16).toNat + lane < rows := by
  have count : launchAtoms (scalars g) machine.global unnamed 142 = BitVec.ofNat 32 rows := by
    rw [← launch.rows.2.2 g]; rfl
  have block : launchAtoms (scalars g) machine.global unnamed 16 = scalars g 16 := rfl
  simp only [Affine.value, List.foldr_cons, List.foldr_nil, count, block]
  have blocks := launch.blocks g
  have small := launch.rows.2.1
  have left : (BitVec.ofNat 32 64 * scalars g 16 + BitVec.ofNat 32 lane.val).toNat =
      64 * (scalars g 16).toNat + lane.val := by
    rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have := lane.isLt
    omega
  have right : (BitVec.ofNat 32 1 * BitVec.ofNat 32 rows + BitVec.ofNat 32 0).toNat = rows := by
    rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  rw [BitVec.slt_eq_ult_of_msb_eq, BitVec.ult_eq_decide, left, right, decide_eq_true_iff]
  rw [BitVec.msb_eq_decide, BitVec.msb_eq_decide, left, right]
  have := lane.isLt
  simp only [Nat.reduceSub, decide_eq_decide]
  omega

/-- The guard is this comparison. -/
theorem below_rows {Group : Type} {machine : Machine Group 8} {scalars : Group → SReg → Word}
    {base rows heads batches headStride batchStride : Nat}
    (launch : Launch machine scalars base rows heads batches headStride batchStride) {g : Group} {holds : Fin 64 → Bool}
    (stands : WideGuard.Stands (launchAtoms (scalars g) machine.global unnamed) guard holds) (lane : Fin 64) :
    holds lane = true ↔ 64 * (scalars g 16).toNat + lane < rows := by
  rw [← row_guard launch g lane]
  obtain ⟨on, same, test⟩ := stands
  have shape := guard_forms lane
  have full : guard.on = Lanes.ofWords fun _ => 1 := by rw [guard_on, Lanes.ones_words]
  have active : on lane = true := by
    have := congrFun (Wide.ofWords_inj (same.symm.trans full)) lane
    cases here : on lane with
    | true => rfl
    | false => rw [here] at this; exact absurd this (by decide)
  split at test
  · rename_i none; rw [none] at shape; cases shape
  · rename_i x y found
    rw [found] at shape
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at shape
    obtain ⟨a, b, left, right, each⟩ := test
    rw [each, active, Bool.true_and, lane_form_value left lane, lane_form_value right lane, shape.1, shape.2]

/-- The tensor and the coordinates of this launch. -/
theorem layout {Group : Type} {machine : Machine Group 8} {scalars : Group → SReg → Word}
    {base rows heads batches headStride batchStride : Nat} (wf : graph.Wf)
    (launch : Launch machine scalars base rows heads batches headStride batchStride) :
    Layout machine graph result.2 uniforms (tensors 64) place
      (fun g => launchAtoms (scalars g) machine.global unnamed)
      [⟨base, 4, [⟨4, rows⟩, ⟨headStride, heads⟩, ⟨batchStride, batches⟩]⟩] := by
  have one : ∀ g, ∀ index < 128, launchAtoms (scalars g) machine.global unnamed index = scalars g index := by
    intro g index small
    unfold launchAtoms
    dsimp only
    rw [ite_eq_left (Nat.lt_trans small (by decide)), ite_eq_left small]
  have stride (g : Group) (index : Nat) (small : index < 128) (bound : 4 * (scalars g index).toNat < 2 ^ 32) :
      ((⟨0, [(index, 4)]⟩ : Affine).value (launchAtoms (scalars g) machine.global unnamed)).toNat =
        4 * (scalars g index).toNat := by
    simp only [Affine.value, List.foldr_cons, List.foldr_nil, one g index small]
    rw [show BitVec.ofNat 32 0 = 0#32 from rfl, BitVec.add_zero, BitVec.toNat_mul]
    exact Nat.mod_eq_of_lt bound
  have only {n : Nat} {tensor : Tensor} (found : (tensors 64)[n]? = some tensor) : n = 0 := by
    have := (List.getElem?_eq_some_iff.mp found).1
    simpa [tensors] using this
  have uniform (g : Group) (i : Fin 8) (runs : Machine.Runs machine g i) :
      (uniforms i).Holds (launchAtoms (scalars g) machine.global unnamed) graph (storeEnv machine graph result.2 g i) :=
    launch_uniform_expected graph (storeEnv machine graph result.2 g i) (64 * i) [] [] (scalars g) unnamed wf
      (by simp) (launch.registers g i runs) (by simp) (launch.items g i runs)
  refine ⟨fun g => ⟨uniform g, rfl, ?_, ?_, ?_⟩, ⟨?_, List.pairwise_singleton _ _⟩, ?_⟩
  · intro i runs n tensor region found same pointer member lane
    obtain rfl := only found
    cases found
    cases same
    obtain rfl := List.mem_singleton.mp member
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
  · intro n tensor region found same
    obtain rfl := only found
    cases found
    cases same
    obtain ⟨headWords, batchWords, headSmall, batchSmall⟩ := launch.strides g
    simp only [List.map_cons, List.map_nil, stride g 15 (by decide) (headWords ▸ headSmall),
      stride g 14 (by decide) (batchWords ▸ batchSmall), headWords, batchWords]
    rfl
  · intro i runs n piece found lane tensor region foundTensor same active ⟨address, stored⟩
    cases foundTensor
    cases same
    have known := forms_eq i ▸ Wide.wides_known wf (uniform g i runs)
    by_cases first : i = 0
    swap
    · have loud := not_silent (fuel := 14) wf known active stored
      rw [idle i first piece (List.mem_of_getElem? found) lane] at loud
      cases loud
    subst first
    obtain rfl : piece = ⟨0, 0, .buffer 29 237 234 65, 0, 4, 227⟩ := by
      have := List.mem_of_getElem? found
      rw [all_pieces] at this
      exact List.mem_singleton.mp this
    have taken := selected wf known rfl offset_node outside_eq (outside_beyond lane) stored
    obtain ⟨holds, stands, value⟩ := Graph.wideGuard_sound wf known _ _ _ guard_eq
    have here : holds lane = true := by
      by_contra not
      rw [value, Bool.not_eq_true _ |>.mp not] at taken
      exact taken rfl
    have below := (below_rows launch stands lane).mp here
    show InRange [⟨4, rows⟩, ⟨headStride, heads⟩, ⟨batchStride, batches⟩]
      [lane.val + 64 * (launchAtoms (scalars g) machine.global unnamed 16).toNat,
        0 + 1 * (launchAtoms (scalars g) machine.global unnamed 18).toNat,
        0 + 1 * (launchAtoms (scalars g) machine.global unnamed 17).toNat]
    rw [one g 16 (by decide), one g 18 (by decide), one g 17 (by decide)]
    have := launch.heads g
    have := launch.batches g
    simp only [InRange, and_true]
    omega
  · intro region member
    obtain rfl := List.mem_singleton.mp member
    have := launch.nested
    have := launch.rows.1
    have first : (rows - 1) * 4 + 4 = 4 * rows := by omega
    simp only [Nested, span, first, and_true]
    omega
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
    exact check_expected Group 8 machine graph result.2 uniforms forms 14 (tensors 64) place _ _ wf forms_eq checked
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
  have one : ∀ index < 128, launchAtoms (scalars g) machine.global unnamed index = scalars g index := by
    intro index less
    unfold launchAtoms
    dsimp only
    rw [ite_eq_left (Nat.lt_trans less (by decide)), ite_eq_left less]
  have uniform := (placed.each g).uniform 0 runs
  have products : ∀ a b c, launchProduct a b = some c → launchAtoms (scalars g) machine.global unnamed a *
      launchAtoms (scalars g) machine.global unnamed b = launchAtoms (scalars g) machine.global unnamed c := uniform.product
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
  have known : Wide.Known? (launchAtoms (scalars g) machine.global unnamed) (storeEnv machine graph result.2 g 0) graph
      (forms 0) := forms_eq 0 ▸ Wide.wides_known wf uniform
  have guard : graph.value (storeEnv machine graph result.2 g 0) 233 lane ≠ 0 := by
    obtain ⟨on, stands, value⟩ := Graph.wideGuard_sound wf known _ _ _ guard_eq
    rw [value, (below_rows launch stands lane).mpr (at_row ▸ below)]
    decide
  have formed : graph.value (storeEnv machine graph result.2 g 0) 230 lane =
      (⟨4 * lane, [(16, 256), (2 ^ 16 + 256 * 14 + 17, 4), (2 ^ 16 + 256 * 15 + 18, 4)]⟩ : Affine).value
        (launchAtoms (scalars g) machine.global unnamed) := by
    obtain ⟨form, there, same⟩ := Option.map_eq_some_iff.mp (offset_eq lane)
    rw [lane_form_value (known _ _ there) lane, same]
  have offsetValue : graph.value (storeEnv machine graph result.2 g 0) 234 lane =
      BitVec.ofNat 32 (offset axes element) := by
    rw [Graph.value_of_get _ wf offset_node]
    change (if graph.value (storeEnv machine graph result.2 g 0) 233 lane = 0 then _
      else graph.value (storeEnv machine graph result.2 g 0) 230 lane) = _
    rw [ite_eq_right guard, formed]
    have self (x : Word) : x = BitVec.ofNat 32 x.toNat := BitVec.eq_of_toNat_eq (by simp)
    have batch := products 14 17 _ rfl
    have head := products 15 18 _ rfl
    rw [one 14 (by decide), one 17 (by decide)] at batch
    rw [one 15 (by decide), one 18 (by decide)] at head
    change _ = launchAtoms (scalars g) machine.global unnamed (2 ^ 16 + 256 * 14 + 17) at batch
    change _ = launchAtoms (scalars g) machine.global unnamed (2 ^ 16 + 256 * 15 + 18) at head
    simp only [Affine.value, List.foldr_cons, List.foldr_nil, ← batch, ← head,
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
    uniforms forms 14 (tensors 64) place _ _ memory wf forms_eq checked placed holds g 0 runs 0 _ lane _ piece_eq active address
  cases foundTensor
  cases foundRegion
  have same : indices (launchAtoms (scalars g) machine.global unnamed) ((tensors 64)[0]'(by decide)).dims [lane.val, 0, 0] =
      element := by
    show [lane.val + 64 * (launchAtoms (scalars g) machine.global unnamed 16).toNat,
      0 + 1 * (launchAtoms (scalars g) machine.global unnamed 18).toNat,
      0 + 1 * (launchAtoms (scalars g) machine.global unnamed 17).toNat] = _
    rw [one 16 (by decide), one 18 (by decide), one 17 (by decide), Nat.zero_add, Nat.one_mul, Nat.zero_add,
      Nat.one_mul, Nat.add_comm, ← at_row]
  intro k less
  have value := stored k less
  have position : offset axes element = 4 * row + headStride * (scalars g 18).toNat + batchStride * (scalars g 17).toNat := by
    simp only [axes, element, offset]; omega
  rw [← position, ← same]
  exact value

end AMDGPU.Separation.BwdPreprocess950
