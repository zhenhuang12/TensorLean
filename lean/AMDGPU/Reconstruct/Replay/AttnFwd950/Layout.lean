import AMDGPU.Reconstruct.Replay.AttnFwd950.Stores

/-! The tensors that the captured `attn_fwd` kernel of gfx950 writes, and that its stores have one writer. -/

namespace AMDGPU.Footprint.AttnFwd950

open Symbolic Separation

set_option maxRecDepth 1000000

/-- Where the two tensors of a launch lie. Strides are in bytes. The first tensor has one number for each row, and
the second has 64 words for each row. -/
structure Shape where
  rowsBase : Nat
  outBase : Nat
  /-- The blocks of 128 rows. -/
  blocks : Nat
  batches : Nat
  rowsHead : Nat
  rowsBatch : Nat
  outRow : Nat
  outHead : Nat
  outBatch : Nat

def Shape.regions (shape : Shape) : List Region :=
  [⟨shape.rowsBase, 4, [⟨4, 128 * shape.blocks⟩, ⟨shape.rowsHead, 2⟩, ⟨shape.rowsBatch, shape.batches⟩]⟩,
    ⟨shape.outBase, 4, [⟨4, 64⟩, ⟨shape.outRow, 128 * shape.blocks⟩, ⟨shape.outHead, 2⟩,
      ⟨shape.outBatch, shape.batches⟩]⟩]

/-- The launch of a grid. `scalars` are the registers that the waves of a workgroup share. -/
structure Launch {Group : Type} (machine : Machine Group 4) (scalars : Group → SReg → Word) (shape : Shape) :
    Prop where
  registers : ∀ g i, Machine.Runs machine g i → ∀ index < 128, (machine.wave g i).regs.sgpr index = scalars g index
  items : ∀ g i, Machine.Runs machine g i → ∀ lane : Fin 64,
    ((machine.wave g i).regs.vgpr 0)[lane] = BitVec.ofNat 32 (64 * i.val + lane)
  /-- The pointers, whose upper 16 bits the program ignores. -/
  bases : ∀ g, (pair (scalars g 8) (scalars g 9 &&& 0xffff)).toNat = shape.rowsBase ∧
    (pair (scalars g 10) (scalars g 11 &&& 0xffff)).toNat = shape.outBase
  /-- The arguments count strides in elements. -/
  strides : ∀ g,
    let argument (offset : Nat) := (machine.global.read ((pair (scalars g 0) (scalars g 1)).toNat + offset)).toNat
    4 * argument 132 = shape.rowsHead ∧ 4 * argument 128 = shape.rowsBatch ∧ 2 * argument 84 = shape.outRow ∧
      2 * argument 80 = shape.outHead ∧ 2 * argument 76 = shape.outBatch
  words : shape.rowsHead < 2 ^ 32 ∧ shape.rowsBatch < 2 ^ 32 ∧ shape.outRow < 2 ^ 32 ∧ shape.outHead < 2 ^ 32 ∧
    shape.outBatch < 2 ^ 32
  /-- Every dimension fits in the stride of the next one, and a tensor in 4 GiB. -/
  placed : Placed shape.regions
  heads : ∀ g, (scalars g 16).toNat < 2
  block : ∀ g, (scalars g 17).toNat < shape.blocks
  batch : ∀ g, (scalars g 18).toNat < shape.batches
  groups : ∀ g h, scalars g 16 = scalars h 16 → scalars g 17 = scalars h 17 → scalars g 18 = scalars h 18 → g = h

variable {Group : Type} {machine : Machine Group 4} {scalars : Group → SReg → Word} {shape : Shape}

/-- How the program calculates node 30. -/
def headNodes : List (Id × Node) :=
  [(3, ⟨.sgpr 16, []⟩), (4, ⟨.const 31, []⟩), (6, ⟨.lanes (.bin .sar), [3, 4]⟩), (8, ⟨.const 29, []⟩),
    (9, ⟨.lanes (.bin .shr), [6, 8]⟩), (11, ⟨.lanes (.bin .add), [3, 9]⟩), (15, ⟨.const 3, []⟩),
    (16, ⟨.lanes (.bin .sar), [11, 15]⟩), (18, ⟨.const 4294967288, []⟩), (19, ⟨.lanes (.bin .and), [11, 18]⟩),
    (24, ⟨.lanes (.bin .sub), [3, 19]⟩), (26, ⟨.const 2, []⟩), (27, ⟨.lanes (.scmp .ltI32), [24, 26]⟩),
    (28, ⟨.lanes .select, [27, 24, 16]⟩), (29, ⟨.lanes .select, [27, 16, 26]⟩),
    (30, ⟨.lanes (.bin .add), [28, 29]⟩)]

theorem head_nodes : ∀ taken, ∀ entry ∈ headNodes, (graph taken).get entry.1 = some entry.2 := by
  have all : ([true, false].all fun taken => headNodes.all fun entry => (graph taken).get entry.1 == some entry.2) =
      true := by kernel_rfl
  intro taken entry member
  have := List.all_eq_true.mp (List.all_eq_true.mp all taken (by cases taken <;> simp)) entry member
  exact beq_iff_eq.mp this

theorem head_value {G : Graph} {env : Env} (wf : G.Wf) (nodes : ∀ entry ∈ headNodes, G.get entry.1 = some entry.2)
    (lane : Fin 64) : G.value env 30 lane = head (env.regs.sgpr 16) := by
  have value (index : Nat) {entry : Id × Node} (found : headNodes[index]? = some entry) :=
    Graph.value_of_get env wf (nodes _ (List.mem_of_getElem? found))
  generalize same : env.regs.sgpr 16 = x
  have v3 : G.value env 3 lane = x := by rw [value 0 rfl]; exact same
  have v4 : G.value env 4 lane = 31 := by rw [value 1 rfl]; rfl
  have v6 : G.value env 6 lane = x.sshiftRight 31 := by
    rw [value 2 rfl]
    change BitVec.sshiftRight (G.value env 3 lane) ((G.value env 4 lane).toNat % 32) = _
    rw [v3, v4]; rfl
  have v8 : G.value env 8 lane = 29 := by rw [value 3 rfl]; rfl
  have v9 : G.value env 9 lane = x.sshiftRight 31 >>> 29 := by
    rw [value 4 rfl]
    change G.value env 6 lane >>> ((G.value env 8 lane).toNat % 32) = _
    rw [v6, v8]; rfl
  have v11 : G.value env 11 lane = x + x.sshiftRight 31 >>> 29 := by
    rw [value 5 rfl]
    change G.value env 3 lane + G.value env 9 lane = _
    rw [v3, v9]
  have v15 : G.value env 15 lane = 3 := by rw [value 6 rfl]; rfl
  have v16 : G.value env 16 lane = (x + x.sshiftRight 31 >>> 29).sshiftRight 3 := by
    rw [value 7 rfl]
    change BitVec.sshiftRight (G.value env 11 lane) ((G.value env 15 lane).toNat % 32) = _
    rw [v11, v15]; rfl
  have v18 : G.value env 18 lane = 0xfffffff8 := by rw [value 8 rfl]; rfl
  have v24 : G.value env 24 lane = x - ((x + x.sshiftRight 31 >>> 29) &&& 0xfffffff8) := by
    rw [value 10 rfl]
    change G.value env 3 lane - G.value env 19 lane = _
    rw [value 9 rfl]
    change G.value env 3 lane - (G.value env 11 lane &&& G.value env 18 lane) = _
    rw [v3, v11, v18]
  have v26 : G.value env 26 lane = 2 := by rw [value 11 rfl]; rfl
  rw [value 15 rfl]
  change G.value env 28 lane + G.value env 29 lane = _
  rw [value 13 rfl, value 14 rfl]
  change (if G.value env 27 lane = 0 then G.value env 16 lane else G.value env 24 lane) +
    (if G.value env 27 lane = 0 then G.value env 26 lane else G.value env 16 lane) = _
  rw [value 12 rfl]
  change (if flag ((G.value env 24 lane).slt (G.value env 26 lane)) = 0 then G.value env 16 lane
      else G.value env 24 lane) + (if flag ((G.value env 24 lane).slt (G.value env 26 lane)) = 0
      then G.value env 26 lane else G.value env 16 lane) = _
  rw [v16, v24, v26]
  unfold head
  dsimp only
  cases (x - ((x + x.sshiftRight 31 >>> 29) &&& 0xfffffff8)).slt 2 <;> rfl

/-- The upper word of every pointer is masked to 16 bits. -/
def isPointer (G : Graph) (index : Nat) (pointer : Id × Id) : Bool :=
  G.isSgpr index pointer.1 && match G.get pointer.2 with
    | some ⟨.lanes (.bin .and), [upper, mask]⟩ => G.isSgpr (index + 1) upper && G.const? mask == some 0xffff
    | _ => false

theorem pointer_value {G : Graph} {env : Env} (wf : G.Wf) {index : Nat} {pointer : Id × Id}
    (h : isPointer G index pointer = true) (lane : Fin 64) :
    pair (G.value env pointer.1 lane) (G.value env pointer.2 lane) =
      pair (env.regs.sgpr index) (env.regs.sgpr (index + 1) &&& 0xffff) := by
  unfold isPointer at h
  rw [Bool.and_eq_true] at h
  obtain ⟨low, high⟩ := h
  split at high
  · rename_i upper mask found
    rw [Bool.and_eq_true, beq_iff_eq] at high
    rw [Graph.isSgpr_value env wf low, Graph.value_of_get env wf found]
    change pair _ (G.value env upper lane &&& G.value env mask lane) = _
    rw [Graph.isSgpr_value env wf high.1, (wf.consistent env).const high.2]
    rfl
  · cases high

theorem pointers_checked : ∀ taken, ∀ index ∈ [8, 10], ∀ pointer ∈ pointers taken index,
    isPointer (graph taken) index pointer = true := by
  have all : ([true, false].all fun taken => [8, 10].all fun index => (pointers taken index).all
      (isPointer (graph taken) index)) = true := by kernel_rfl
  intro taken index listed pointer member
  exact List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp all taken (by cases taken <;> simp)) index listed)
    pointer member

/-- The values of the atoms in a workgroup. -/
def atoms (machine : Machine Group 4) (scalars : Group → SReg → Word) (g : Group) : Nat → Word :=
  launchAtoms (scalars g) machine.global fun _ => head (scalars g 16)

theorem uniform_holds (launch : Launch machine scalars shape) (taken : Bool) {g : Group} {i : Fin 4}
    (runs : Machine.Runs machine g i) (wf : (graph taken).Wf) :
    (uniforms taken i).Holds (atoms machine scalars g) (graph taken)
      (storeEnv machine (graph taken) (events taken) g i) := by
  refine launch_uniform_expected (graph taken) (storeEnv machine (graph taken) (events taken) g i) (64 * i) [] [30]
    (scalars g) _ wf (by simp) (launch.registers g i runs) ?_ (launch.items g i runs)
  intro index id found lane
  obtain rfl : id = 30 := by
    have := List.mem_of_getElem? found
    simpa using this
  rw [head_value wf (head_nodes taken)]
  exact congrArg head (launch.registers g i runs 16 (by decide))

/-- Waves 2 and 3 do not store the number of a row, because they have the numbers of the first two. -/
theorem idle : ∀ taken (i : Fin 4) (lane : Fin 64) (piece : Piece), (globalPieces (events taken))[0]? = some piece →
    silent (graph taken) (forms taken i) 20 piece lane = false → i.val < 2 := by
  have all : ([true, false].all fun taken => (List.finRange 4).all fun i => Nat.blt i.val 2 ||
      (List.finRange 64).all fun lane => (globalPieces (events taken))[0]?.all fun piece =>
        silent (graph taken) (forms taken i) 20 piece lane) = true := by kernel_rfl
  intro taken i lane piece found loud
  have := List.all_eq_true.mp (List.all_eq_true.mp all taken (by cases taken <;> simp)) i (List.mem_finRange i)
  rcases Bool.or_eq_true _ _ ▸ this with low | quiet
  · exact Nat.blt_eq.mp low
  · have := List.all_eq_true.mp quiet lane (List.mem_finRange lane)
    rw [found, Option.all_some, loud] at this
    cases this

theorem piece_count : ∀ taken, (globalPieces (events taken)).length = 33 := by
  have a : (globalPieces (events true)).length = 33 := by kernel_rfl
  have b : (globalPieces (events false)).length = 33 := by kernel_rfl
  exact fun taken => match taken with | true => a | false => b

theorem group_layout (launch : Launch machine scalars shape) (taken : Bool) (g : Group)
    (wf : ∀ i, Machine.Runs machine g i → (graph taken).Wf) :
    GroupLayout machine (graph taken) (events taken) (uniforms taken) (tensors taken) place (atoms machine scalars g)
      shape.regions g := by
  have scaled (atom factor size : Nat) (value : factor * (atoms machine scalars g atom).toNat = size)
      (small : size < 2 ^ 32) (factorSmall : factor < 2 ^ 32) :
      ((⟨0, [(atom, factor)]⟩ : Affine).value (atoms machine scalars g)).toNat = size := by
    simp only [Affine.value, List.foldr_cons, List.foldr_nil]
    rw [show BitVec.ofNat 32 0 = 0#32 from rfl, BitVec.add_zero, BitVec.toNat_mul, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt factorSmall, value, Nat.mod_eq_of_lt small]
  refine ⟨fun i runs => ?_, rfl, ?_, ?_, ?_⟩
  · exact uniform_holds launch taken runs (wf i runs)
  · intro i runs n tensor region foundTensor foundRegion pointer member lane
    have word (index : Nat) (small : index < 128) :
        (storeEnv machine (graph taken) (events taken) g i).regs.sgpr index = scalars g index :=
      launch.registers g i runs index small
    match n with
    | 0 =>
      cases foundTensor; cases foundRegion
      rw [pointer_value (wf i runs) (pointers_checked taken 8 (by simp) pointer member), word 8 (by decide),
        word 9 (by decide)]
      exact (launch.bases g).1
    | 1 =>
      cases foundTensor; cases foundRegion
      rw [pointer_value (wf i runs) (pointers_checked taken 10 (by simp) pointer member), word 10 (by decide),
        word 11 (by decide)]
      exact (launch.bases g).2
    | n + 2 => cases foundTensor
  · intro n tensor region foundTensor foundRegion
    obtain ⟨a, b, c, d, e⟩ := launch.strides g
    obtain ⟨sa, sb, sc, sd, se⟩ := launch.words
    match n with
    | 0 =>
      cases foundTensor; cases foundRegion
      simp only [List.map_cons, List.map_nil, scaled 161 4 shape.rowsHead a sa (by decide),
        scaled 160 4 shape.rowsBatch b sb (by decide)]
      rfl
    | 1 =>
      cases foundTensor; cases foundRegion
      simp only [List.map_cons, List.map_nil, scaled 149 2 shape.outRow c sc (by decide),
        scaled 148 2 shape.outHead d sd (by decide), scaled 147 2 shape.outBatch e se (by decide)]
      rfl
    | n + 2 => cases foundTensor
  · intro i runs n piece found lane tensor region foundTensor foundRegion active ⟨address, stored⟩
    have blockAtom : atoms machine scalars g 17 = scalars g 17 := rfl
    have batchAtom : atoms machine scalars g 18 = scalars g 18 := rfl
    have headAtom : atoms machine scalars g 240 = scalars g 16 := head_eq _ (launch.heads g)
    have := launch.heads g
    have := launch.block g
    have := launch.batch g
    have := i.isLt
    have := lane.isLt
    have count : n < 33 := by
      have := (List.getElem?_eq_some_iff.mp found).1
      rwa [piece_count] at this
    by_cases first : n = 0
    · have loud := not_silent (fuel := 20) (wf i runs) (forms_eq taken i ▸ Wide.wides_known (wf i runs)
        (uniform_holds launch taken runs (wf i runs))) active stored
      have low := idle taken i lane piece (first ▸ found) loud
      subst first
      simp only [place, ite_true] at foundTensor foundRegion ⊢
      cases foundTensor; cases foundRegion
      simp only [indices, InRange, Option.elim_some, blockAtom, batchAtom, headAtom, and_true]
      omega
    · simp only [place, first, ite_false] at foundTensor foundRegion ⊢
      cases foundTensor; cases foundRegion
      simp only [indices, InRange, Option.elim_some, Option.elim_none, blockAtom, batchAtom, headAtom, and_true]
      omega

/-- The global stores of a grid have one writer, whichever path each workgroup takes. -/
theorem one_writer (launch : Launch machine scalars shape) (route : Group → Route 4) (taken : Group → Bool)
    (last : ∀ g, (route g).last = (path (taken g)).1)
    (same : ∀ g, (route g).events = events (taken g)) (wf : ∀ taken g i, Machine.Runs machine g i → (graph taken).Wf) :
    OneWriter (routeStores machine route).global := by
  refine Separation.routes_expected Group 4 machine route
    (fun g => ⟨uniforms (taken g), forms (taken g), 20, tensors (taken g), place⟩) (atoms machine scalars)
    shape.regions (fun g i runs => ?_)
    (fun g => ?_) (fun g => ?_) (fun g => ?_) launch.placed (fun _ _ => rfl) ?_
  · dsimp only; rw [last]; exact wf _ g i runs
  · dsimp only; rw [last]; exact forms_eq (taken g)
  · dsimp only; rw [last, same]; exact stores_checked (taken g)
  · dsimp only; rw [last, same]; exact group_layout launch (taken g) g (wf (taken g) g)
  · intro g h tensor member equal
    have atom (index position : Nat) (named : tensor.dims[position]?.bind Dim.group = some index) :
        atoms machine scalars g index = atoms machine scalars h index := by
      obtain ⟨dim, found, named⟩ := Option.bind_eq_some_iff.mp named
      exact equal dim (List.mem_of_getElem? found) index named
    have headAtom (g : Group) : atoms machine scalars g 240 = scalars g 16 := head_eq _ (launch.heads g)
    have groups := launch.groups g h
    simp only [tensors, List.mem_cons, List.not_mem_nil, or_false] at member
    rw [← headAtom g, ← headAtom h] at groups
    rcases member with rfl | rfl
    · exact groups (atom 240 1 rfl) (atom 17 0 rfl) (atom 18 2 rfl)
    · exact groups (atom 240 2 rfl) (atom 17 1 rfl) (atom 18 3 rfl)

end AMDGPU.Footprint.AttnFwd950
