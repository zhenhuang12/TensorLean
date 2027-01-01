import AMDGPU.Frontend.DecodeMode
import AMDGPU.Reconstruct.FlowGrid
import AMDGPU.Reconstruct.LoopedGlobalCases
import AMDGPU.Reconstruct.LoopedGridCasesSpec
import AMDGPU.Symbolic.Contracts.GridSoundVal

/-! The program with a loop, barriers, LDS and global stores as a whole grid. -/

namespace AMDGPU.Timeline

open Symbolic

variable {waves nodes : Nat}

theorem iterate_lds (last : SymPoint) (env : Env) (pass : Nat) : (last.iterate env pass).lds = env.lds := by
  induction pass with
  | zero => rfl
  | succ pass ih => exact ih

theorem issued_append (node : Fin nodes → Node waves) (xs ys : List (Fin nodes)) (env : Env) :
    issuedOn node (xs ++ ys) env = issuedOn node xs env ++ issuedOn node ys (through node xs env) := by
  induction xs generalizing env with
  | nil => rfl
  | cons first rest ih => simp only [List.cons_append, issuedOn, through, ih, List.append_assoc]

theorem through_append (node : Fin nodes → Node waves) (xs ys : List (Fin nodes)) (env : Env) :
    through node (xs ++ ys) env = through node ys (through node xs env) := by
  induction xs generalizing env with
  | nil => rfl
  | cons first rest ih => exact ih _

theorem through_replicate (node : Fin nodes → Node waves) (n : Fin nodes) (env : Env) (count : Nat) :
    through node (List.replicate count n) env = (node n).1.last.iterate env count := by
  induction count with
  | zero => rfl
  | succ count ih => rw [List.replicate_succ', through_append, ih]; rfl

theorem issued_replicate (node : Fin nodes → Node waves) (n : Fin nodes) (env : Env) (count : Nat) :
    issuedOn node (List.replicate count n) env = (List.range count).flatMap fun pass =>
      operations ((node n).1.last.iterate env pass) (node n).1.last.regs.graph (node n).1.events := by
  induction count with
  | zero => rfl
  | succ count ih =>
    rw [List.replicate_succ', issued_append, ih, through_replicate, List.range_succ, List.flatMap_append]
    simp [issuedOn]

end AMDGPU.Timeline

namespace AMDGPU.Timeline.Rows

open Symbolic Separation

set_option maxRecDepth 100000

theorem whole_checked_expected : WholeCheckedExpected := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> kernel_rfl

theorem leave_ran : run (Code.ofEntries entries) [0] 100 [false]
    { regs := .launch [(126, 0xffffffff), (127, 0xffffffff)], pc := 0, olderVm := true } = .ok leave := by kernel_rfl

theorem decoded (target : Target) : Decode.codeInMode target .standard good = .ok entries := by
  cases target <;> kernel_rfl

theorem spaced (target : Target) : Instr.unspaced target (Decode.program entries) entries.length = [] := by
  cases target <;> kernel_rfl

abbrev run (n : Fin 2) : Stretch 2 := stretch back leave n

theorem flowing : flows 512 128 1 2 id run next = true := by kernel_rfl

theorem back_prompt : (run 0).prompt = true := by kernel_rfl

theorem leave_prompt : (run 1).prompt = true := by kernel_rfl

theorem prompted (n : Fin 2) : (run n).prompt = true := match n with
  | 0 => back_prompt
  | 1 => leave_prompt

theorem continued : back.1.continuesAt head.point = true := by kernel_rfl

def node (n : Fin 2) : Node 2 := (run n, fun wave => ((run n).found 512 id wave).getD [])

theorem node_graph (n : Fin 2) : (node n).1.last.regs.graph = graph := by
  match n with
  | 0 => rfl
  | 1 => exact leave_graph

theorem run_formed (n : Fin 2) : (run n).last.regs.graph.Wf ∧ (∀ index id, (run n).last.regs.sgpr.get index = some id ∨
    (run n).last.regs.vgpr.get index = some id → id < (run n).last.regs.graph.size) ∧
    Bounded (run n).last.regs.graph (run n).events := by
  match n with
  | 0 => exact known_formed ran ⟨fun _ => 0xffffffff, by simp⟩
  | 1 => exact known_formed leave_ran ⟨fun _ => 0xffffffff, by simp⟩

theorem linked : Linked (Code.ofEntries entries) run next fun _ => head where
  ran n := by
    match n with
    | 0 => exact ⟨[0], 100, [true], [], ran⟩
    | 1 => exact ⟨[0], 100, [false], [], leave_ran⟩
  registers _ := rfl
  active _ := rfl
  onward n after member := by
    match n, member with
    | 0, _ => exact continued
    | 1, member => cases member
  prompt := prompted

theorem leave_finished : leave.1.finished = true := by kernel_rfl

theorem constants : Constants run fun _ => head := by
  intro n wave entry member
  have same : ((run n).facts wave) = facts wave := rfl
  rw [same]
  simp only [head, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ List.mem_cons_self

/-- The path of a workgroup. -/
def path (rows : Nat) : List (Fin 2) := List.replicate (rows - 1) 0 ++ [1]

theorem path_chain (rows : Nat) : Path next (path rows) := by
  rw [path, Path, List.isChain_append]
  refine ⟨List.isChain_replicate_of_rel _ (by decide), List.isChain_singleton _, fun a inA b inB => ?_⟩
  cases inB
  have := List.eq_of_mem_replicate (List.mem_of_mem_getLast? inA)
  subst this
  decide

/-- Before a run on the path the loop has been passed `line` times, for a row `line`. -/
theorem path_visits {rows : Nat} (used : 0 < rows) {env now : Env} {n : Fin 2} (visits : Visits node (path rows) env n now) :
    ∃ line < rows, now = back.1.iterate env line ∧ (n = 0 ∧ line + 1 < rows ∨ n = 1 ∧ line + 1 = rows) := by
  obtain ⟨before, after, eq, rfl⟩ := visits
  rw [path] at eq
  have size := congrArg List.length eq
  simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at size
  have at' (k : Nat) (small : k < before.length) : before[k]? = some 0 := by
    have : (List.replicate (rows - 1) (0 : Fin 2) ++ [1])[k]? = (before ++ n :: after)[k]? := by rw [eq]
    rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left small, List.getElem?_replicate,
      ite_eq_left (by omega)] at this
    exact this.symm
  have all : before = List.replicate before.length 0 := List.ext_getElem? fun k => by
    rw [List.getElem?_replicate]
    split
    · exact at' k ‹_›
    · exact List.getElem?_eq_none (by omega)
  have here : (List.replicate (rows - 1) (0 : Fin 2) ++ [1])[before.length]? = some n := by
    rw [eq, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
  refine ⟨before.length, by omega, ?_, ?_⟩
  · conv_lhs => rw [all]
    exact through_replicate node 0 env _
  · rcases Nat.lt_or_ge (before.length + 1) rows with more | last
    · rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate, ite_eq_left (by omega)] at here
      exact .inl ⟨(Option.some.inj here).symm, more⟩
    · rw [List.getElem?_append_right (by simp; omega), List.length_replicate, show before.length - (rows - 1) = 0 by omega] at here
      exact .inr ⟨(Option.some.inj here).symm, by omega⟩

theorem visits_path {rows line : Nat} (small : line < rows) (env : Env) :
    ∃ n, Visits node (path rows) env n (back.1.iterate env line) := by
  rcases Nat.lt_or_ge (line + 1) rows with more | last
  · refine ⟨0, List.replicate line 0, List.replicate (rows - 2 - line) 0 ++ [1], ?_, (through_replicate node 0 env _).symm⟩
    rw [path, show rows - 1 = line + (1 + (rows - 2 - line)) by omega, List.replicate_add, List.replicate_add, List.append_assoc]
    rfl
  · refine ⟨1, List.replicate line 0, [], ?_, (through_replicate node 0 env _).symm⟩
    rw [path, show rows - 1 = line by omega]

/-! ### What a pass does -/

theorem back_events : back.2 = [.access 0 (.store 0 0 (.lds 4) [(0, 5)]), .access 1 (.vload 5 0 0 (.lds 8) [0]),
    .check (.raw 22 24), .access 2 (.store 0 0 (.buffer 21 26 20 23) [(0, 9)]), .decided 31 true] := by kernel_rfl

theorem leave_events : leave.2 = [.access 0 (.store 0 0 (.lds 4) [(0, 5)]), .access 1 (.vload 5 0 0 (.lds 8) [0]),
    .check (.raw 22 24), .access 2 (.store 0 0 (.buffer 21 26 20 23) [(0, 9)]), .decided 31 false] := by kernel_rfl

/-- The events of both runs, up to the decision. -/
theorem events (n : Fin 2) : (node n).1.events = [.access 0 (.store 0 0 (.lds 4) [(0, 5)]), .access 1 (.vload 5 0 0 (.lds 8) [0]),
    .check (.raw 22 24), .access 2 (.store 0 0 (.buffer 21 26 20 23) [(0, 9)]), .decided 31 (n = 0)] := by
  match n with
  | 0 => exact back_events
  | 1 => exact leave_events

theorem more_nodes : graph.get 3 = some ⟨.vgpr 0, []⟩ ∧ graph.get 2 = some ⟨.const 2, []⟩ ∧
    graph.get 4 = some ⟨.lanes (.bin .shl), [3, 2]⟩ ∧ graph.get 5 = some ⟨.vgpr 2, []⟩ ∧ graph.get 6 = some ⟨.const 127, []⟩ ∧
    graph.get 7 = some ⟨.lanes (.bin .xor), [3, 6]⟩ ∧ graph.get 8 = some ⟨.lanes (.bin .shl), [7, 2]⟩ ∧
    graph.get 9 = some ⟨.readLds 1 0, [8]⟩ ∧ graph.get 15 = some ⟨.sgpr 8, []⟩ ∧ graph.get 16 = some ⟨.const 7, []⟩ ∧
    graph.get 17 = some ⟨.lanes (.bin .shl), [15, 16]⟩ ∧ graph.get 18 = some ⟨.lanes (.bin .add), [17, 3]⟩ ∧
    graph.get 19 = some ⟨.lanes (.bin .shl), [18, 2]⟩ ∧ graph.get 20 = some ⟨.lanes (.bin .add), [19, 13]⟩ ∧
    graph.get 23 = some ⟨.sgpr 2, []⟩ ∧ graph.get 24 = some ⟨.sgpr 3, []⟩ ∧ graph.get 30 = some ⟨.sgpr 7, []⟩ ∧
    graph.get 31 = some ⟨.lanes (.scmp .lgU32), [28, 30]⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> kernel_rfl

section Values

variable {groups : Nat} {env : Fin groups → Fin 2 → Env} {base stride rows : Nat} (start : Start env base stride rows)
  (g : Fin groups) (i : Fin 2) (line : Nat)

theorem data_kept : back.1.regs.vgpr.get 2 = some 5 := by kernel_rfl

theorem iterate_data (env : Env) (pass : Nat) : (back.1.iterate env pass).regs.vgpr 2 = env.regs.vgpr 2 := by
  induction pass with
  | zero => rfl
  | succ pass ih =>
    rw [← ih]
    show (back.1.regs.values (back.1.iterate env pass)).vgpr 2 = _
    simp only [SymRegs.values, data_kept]
    rw [show back.1.regs.graph.value _ 5 = _ from Graph.value_of_get _ formed more_nodes.2.2.2.1]
    exact Vector.ext fun lane inside => by simp [Op.eval]

include start

theorem scalar_value {index : SReg} (small : index ∈ [0, 1, 2, 3, 6, 7, 8]) :
    (back.1.iterate (env g i) line).regs.sgpr index = (env g i).regs.sgpr index := by
  have less : index < 128 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at small
    rcases small with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  rw [(iterate_regs (env g i) line).1 index less, (advance_regs _ line).2 index small]

theorem counter_value : (back.1.iterate (env g i) line).regs.sgpr 4 = BitVec.ofNat 32 line := by
  rw [(iterate_regs (env g i) line).1 4 (by decide), (advance_regs _ line).1, start.first]
  exact BitVec.zero_add _

theorem item_value (lane : Fin 64) : graph.value (back.1.iterate (env g i) line) 3 lane =
    BitVec.ofNat 32 (64 * i.val + lane.val) := by
  rw [Graph.value_of_get _ formed more_nodes.1]
  show ((back.1.iterate (env g i) line).regs.vgpr 0)[lane] = _
  rw [(iterate_regs (env g i) line).2]
  exact start.items g i lane

theorem filled_value (lane : Fin 64) : (graph.value (back.1.iterate (env g i) line) 4 lane).toNat =
    4 * (64 * i.val + lane.val) := by
  obtain ⟨-, two, shifted, -⟩ := more_nodes
  rw [Graph.value_of_get _ formed shifted]
  show (graph.value _ 3 lane <<< ((graph.value _ 2 lane).toNat % 32)).toNat = _
  rw [item_value start, Graph.value_of_get _ formed two]
  have := i.isLt
  have := lane.isLt
  show (BitVec.ofNat 32 (64 * i.val + lane.val) <<< 2).toNat = _
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

theorem read_value (lane : Fin 64) : (graph.value (back.1.iterate (env g i) line) 8 lane).toNat =
    4 * (64 * i.rev.val + lane.rev.val) := by
  obtain ⟨-, two, -, -, mask, other, shifted, -⟩ := more_nodes
  rw [Graph.value_of_get _ formed shifted]
  show (graph.value _ 7 lane <<< ((graph.value _ 2 lane).toNat % 32)).toNat = _
  rw [Graph.value_of_get _ formed other, Graph.value_of_get _ formed two]
  show ((graph.value _ 3 lane ^^^ graph.value _ 6 lane) <<< 2).toNat = _
  rw [item_value start, Graph.value_of_get _ formed mask]
  show ((BitVec.ofNat 32 (64 * i.val + lane.val) ^^^ 127#32) <<< 2).toNat = _
  revert i lane
  decide +kernel

theorem offset_value (small : (128 * g.val + 127) * 4 + 4 + line * stride ≤ 2 ^ 32) (lane : Fin 64) :
    (graph.value (back.1.iterate (env g i) line) 20 lane).toNat = line * stride + (128 * g.val + (64 * i.val + lane.val)) * 4 := by
  obtain ⟨-, two, -, -, -, -, -, -, group, seven, high, item, bytes, total, -⟩ := more_nodes
  obtain ⟨-, rowNode, strideNode, product, -⟩ := nodes
  have := i.isLt
  have := lane.isLt
  rw [Graph.value_of_get _ formed total]
  show (graph.value _ 19 lane + graph.value _ 13 lane).toNat = _
  rw [Graph.value_of_get _ formed bytes, Graph.value_of_get _ formed product]
  show (graph.value _ 18 lane <<< ((graph.value _ 2 lane).toNat % 32) + graph.value _ 10 lane * graph.value _ 11 lane).toNat = _
  rw [Graph.value_of_get _ formed item, Graph.value_of_get _ formed two, Graph.value_of_get _ formed rowNode,
    Graph.value_of_get _ formed strideNode]
  show ((graph.value _ 17 lane + graph.value _ 3 lane) <<< 2 + (back.1.iterate (env g i) line).regs.sgpr 4 *
    (back.1.iterate (env g i) line).regs.sgpr 6).toNat = _
  rw [Graph.value_of_get _ formed high, item_value start, counter_value start, scalar_value start g i line (by simp), start.stride]
  show ((graph.value _ 15 lane <<< ((graph.value _ 16 lane).toNat % 32) + _) <<< 2 + _).toNat = _
  rw [Graph.value_of_get _ formed group, Graph.value_of_get _ formed seven]
  show (((back.1.iterate (env g i) line).regs.sgpr 8 <<< 7 + _) <<< 2 + _).toNat = _
  rw [scalar_value start g i line (by simp), start.group]
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [← Nat.mul_mod]
  generalize line * stride = product at *
  omega

theorem decision_value (few : rows < 2 ^ 32) (small : line < rows) :
    (graph.value (back.1.iterate (env g i) line) 31 0 != 0) = decide (line + 1 ≠ rows) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, bound, test⟩ := more_nodes
  obtain ⟨-, rowNode, -, -, -, -, -, -, one, following⟩ := nodes
  rw [Graph.value_of_get _ formed test]
  show (flag (SCmp.lgU32.eval (graph.value _ 28 0) (graph.value _ 30 0)) != 0) = _
  rw [Graph.value_of_get _ formed following, Graph.value_of_get _ formed bound]
  show (flag (SCmp.lgU32.eval (graph.value _ 10 0 + graph.value _ 27 0) _) != 0) = _
  rw [Graph.value_of_get _ formed rowNode, Graph.value_of_get _ formed one]
  show (flag ((back.1.iterate (env g i) line).regs.sgpr 4 + 1#32 != (back.1.iterate (env g i) line).regs.sgpr 7) != 0) = _
  rw [counter_value start, scalar_value start g i line (by simp), start.rows, Simplify.flag_ne_zero]
  have same : BitVec.ofNat 32 line + 1#32 = BitVec.ofNat 32 rows ↔ line + 1 = rows := by
    rw [← BitVec.toNat_inj, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  rw [Bool.eq_iff_iff, bne_iff_ne, decide_eq_true_eq]
  exact not_congr same

omit start in
theorem full_mask (now : Env) (lane : Fin 64) : (laneMask now graph 0 0)[lane] = true := by
  have word : graph.value now 0 0 = 0xffffffff := by rw [Graph.value_of_get _ formed nodes.1]; rfl
  unfold laneMask
  rw [word]
  revert lane
  decide +kernel

theorem lds_entries {entry : Stored} : entry ∈ entriesOf ((SymOp.store 0 0 (.lds 4) [(0, 5)]).denote
    (back.1.iterate (env g i) line) graph) .lds ↔
      ∃ lane : Fin 64, entry = ⟨4 * (64 * i.val + lane.val), 4, ((env g i).regs.vgpr 2)[lane]⟩ := by
  have value (lane : Fin 64) : graph.value (back.1.iterate (env g i) line) 5 lane = ((env g i).regs.vgpr 2)[lane] := by
    rw [Graph.value_of_get _ formed more_nodes.2.2.2.1, ← iterate_data (env g i) line]; rfl
  simp only [entriesOf, SymOp.denote, Pending.stores, Symbolic.Address.space, ite_true, full_mask, Symbolic.Address.byte?,
    List.filterMap_cons, List.filterMap_nil, Option.map_some, filled_value start, value, List.mem_map, List.mem_flatMap,
    List.mem_finRange, true_and, List.mem_singleton, Pending.size, Nat.add_zero]
  constructor
  · rintro ⟨_, ⟨lane, rfl⟩, rfl⟩; exact ⟨lane, rfl⟩
  · rintro ⟨lane, rfl⟩; exact ⟨_, ⟨lane, rfl⟩, rfl⟩

theorem buffer_entries (small : (128 * g.val + 127) * 4 + 4 + line * stride ≤ 2 ^ 32)
    (records : (128 * g.val + 127) * 4 + 4 + line * stride ≤ ((env g i).regs.sgpr 2).toNat) {entry : Stored} :
    entry ∈ entriesOf ((SymOp.store 0 0 (.buffer 21 26 20 23) [(0, 9)]).denote (back.1.iterate (env g i) line) graph) .global ↔
      ∃ lane : Fin 64, entry = ⟨base + (line * stride + (128 * g.val + (64 * i.val + lane.val)) * 4), 4,
        graph.value (back.1.iterate (env g i) line) 9 lane⟩ := by
  have pointer (lane : Fin 64) : (pair (graph.value (back.1.iterate (env g i) line) 21 lane)
      (graph.value (back.1.iterate (env g i) line) 26 lane)).toNat = base := by
    obtain ⟨-, -, -, -, low, upper, limit, high, -, -⟩ := nodes
    rw [Graph.value_of_get _ formed low, Graph.value_of_get _ formed high]
    show (pair ((back.1.iterate (env g i) line).regs.sgpr 0) (graph.value _ 22 lane &&& graph.value _ 25 lane)).toNat = base
    rw [Graph.value_of_get _ formed upper, Graph.value_of_get _ formed limit]
    show (pair _ ((back.1.iterate (env g i) line).regs.sgpr 1 &&& 0xffff)).toNat = base
    rw [scalar_value start g i line (by simp), scalar_value start g i line (by simp)]
    exact start.pointer g i
  have bytes (lane : Fin 64) : (Symbolic.Address.buffer 21 26 20 23).byte? (back.1.iterate (env g i) line) graph 0 lane =
      some (base + (line * stride + (128 * g.val + (64 * i.val + lane.val)) * 4)) := by
    have room : graph.value (back.1.iterate (env g i) line) 23 lane = (env g i).regs.sgpr 2 := by
      rw [Graph.value_of_get _ formed more_nodes.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      exact scalar_value start g i line (by simp)
    have := i.isLt
    have := lane.isLt
    simp only [Symbolic.Address.byte?, offset_value start g i line small lane, pointer, room]
    rw [ite_eq_left (by omega)]
    rfl
  simp only [entriesOf, SymOp.denote, Pending.stores, Symbolic.Address.space, ite_true, full_mask, bytes,
    List.filterMap_cons, List.filterMap_nil, Option.map_some, List.mem_map, List.mem_flatMap,
    List.mem_finRange, true_and, List.mem_singleton, Pending.size]
  constructor
  · rintro ⟨_, ⟨lane, rfl⟩, rfl⟩; exact ⟨lane, rfl⟩
  · rintro ⟨lane, rfl⟩; exact ⟨_, ⟨lane, rfl⟩, rfl⟩

end Values

section

attribute [local irreducible] Lanes.ones Lanes.full Lanes.ofWords

theorem facts_hold {env : Env} {i : Fin 2} (full : env.regs.sgpr 126 = 0xffffffff ∧ env.regs.sgpr 127 = 0xffffffff)
    (items : ∀ lane : Fin 64, (env.regs.vgpr 0)[lane] = BitVec.ofNat 32 (64 * i.val + lane.val)) : (facts i).Holds env := by
  have uniform : (0xffffffff : Word).toNat * Lanes.ones = Lanes.ofWords fun _ => 0xffffffff :=
    Footprint.ofWords_uniform (0xffffffff : Word).isLt fun _ => rfl
  refine ⟨fun entry member => ?_, nofun⟩
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · refine Eq.trans ?_ uniform.symm
    exact congrArg Lanes.ofWords (funext fun _ => full.1)
  · refine Eq.trans ?_ uniform.symm
    exact congrArg Lanes.ofWords (funext fun _ => full.2)
  · exact congrArg Lanes.ofWords (funext items)

end

theorem rows_grid_expected : RowsGridExpected := by
  intro target groups start regs base stride rows access entries' isEntries launch used apart bounded limit writable place
  cases (decoded target).symm.trans isEntries
  obtain ⟨flow, short, walked⟩ := flows_expected 2 2 512 128 1 2 id run next run_formed flowing
  have few (g : Fin groups) : rows < 2 ^ 32 := by
    have := g.isLt
    have : rows * 1 ≤ rows * stride := Nat.mul_le_mul_left _ (by omega)
    omega
  have room (g : Fin groups) {line : Nat} (inside : line < rows) : (128 * g.val + 127) * 4 + 4 + line * stride ≤ rows * stride := by
    have := g.isLt
    have : (line + 1) * stride ≤ rows * stride := Nat.mul_le_mul_right _ inside
    rw [Nat.succ_mul] at this
    omega
  let env (content : Fin groups → Nat → Memory) (g : Fin groups) (i : Fin 2) : Env := waveEnv start.global (regs g i) (content g)
  have begun (content) : Start (env content) base stride rows :=
    ⟨launch.registers.items, launch.registers.shared, launch.registers.memory, launch.registers.pointer, launch.registers.first,
      launch.registers.stride, launch.registers.rows, launch.registers.group⟩
  have known (g : Fin groups) (i : Fin 2) (lds : Nat → Memory) : (facts i).Holds (waveEnv start.global (regs g i) lds) :=
    facts_hold (launch.full g i) (launch.registers.items g i)
  have runs (g : Fin groups) (i : Fin 2) : Machine.Runs start g i := by rw [Machine.Runs, launch.wave]
  refine flow_meets_expected (Fin groups) 2 2 128 1 2 target (Decode.program entries) entries.length access start
    (Code.ofEntries entries) node next (fun _ => head) regs (fun _ => path rows) 0 _ (Code.of_entries entries) (fun pc outside => ?_)
    (spaced target) linked constants (limit ▸ flow) Nat.one_pos short walked ?_ fun content fixed => ?_
  · rw [Decode.program, List.getElem?_eq_none outside]; rfl
  · refine { wave := fun g i => .inr (launch.wave g i), stale := launch.stale, chain := fun _ => path_chain rows
             first := fun g => ?_, finished := fun g n member => ?_ }
    · obtain ⟨n, before, after, eq, -⟩ := visits_path (rows := rows) used (env (fun _ _ => start.global) g 0)
      obtain ⟨n, isHead⟩ : ∃ n, (path rows).head? = some n := by
        cases found : (path rows).head? with
        | none => rw [List.head?_eq_none_iff.mp found] at eq; simp at eq
        | some n => exact ⟨n, rfl⟩
      exact ⟨n, isHead, ⟨true, false, rfl⟩, fun i lds => known g i lds⟩
    · rw [path, List.getLast?_concat] at member
      cases member
      exact leave_finished
  intro stores
  have small (g : Fin groups) {line : Nat} (inside : line < rows) := (room g inside).trans (Nat.le_of_lt bounded)
  have records (content) (g : Fin groups) (i : Fin 2) {line : Nat} (inside : line < rows) :=
    (room g inside).trans (launch.records g i : rows * stride ≤ ((env content g i).regs.sgpr 2).toNat)
  -- what each wave stores to global memory
  have stored (g : Fin groups) (i : Fin 2) (entry : Stored) : entry ∈ stores.global (g, i) ↔ ∃ line < rows, ∃ lane : Fin 64,
      entry = ⟨place line g i lane, 4, graph.value (back.1.iterate (env content g i) line) 9 lane⟩ := by
    rw [path_stores_expected]
    constructor
    · rintro ⟨-, n, now, visits, issued, member, into⟩
      obtain ⟨line, inside, rfl, -⟩ := path_visits used visits
      rw [node_graph, events] at member
      have cases' : issued.2 = (SymOp.store 0 0 (.lds 4) [(0, 5)]).denote (back.1.iterate (env content g i) line) graph ∨
          issued.2 = (SymOp.vload 5 0 0 (.lds 8) [0]).denote (back.1.iterate (env content g i) line) graph ∨
          issued.2 = (SymOp.store 0 0 (.buffer 21 26 20 23) [(0, 9)]).denote (back.1.iterate (env content g i) line) graph := by
        simp only [operations, List.filterMap_cons, List.filterMap_nil, List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl | rfl
        · exact .inl rfl
        · exact .inr (.inl rfl)
        · exact .inr (.inr rfl)
      rcases cases' with same | same | same <;> rw [same] at into
      · cases into
      · cases into
      · obtain ⟨lane, rfl⟩ := (buffer_entries (begun content) g i line (small g inside) (records content g i inside)).mp into
        exact ⟨line, inside, lane, rfl⟩
    · rintro ⟨line, inside, lane, rfl⟩
      obtain ⟨n, visits⟩ := visits_path inside (env content g i)
      refine ⟨runs g i, n, _, visits, ((back.1.iterate (env content g i) line).start + 2, (SymOp.store 0 0 (.buffer 21 26 20 23) [(0, 9)]).denote _ graph), ?_,
        (buffer_entries (begun content) g i line (small g inside) (records content g i inside)).mpr ⟨lane, rfl⟩⟩
      rw [node_graph, events]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  -- the word that a lane has loaded is the one of the opposite lane
  have loaded (g : Fin groups) (i : Fin 2) {line : Nat} (inside : line < rows) (lane : Fin 64) :
      graph.value (back.1.iterate (env content g i) line) 9 lane = ((regs g i.rev).vgpr 2)[lane.rev] := by
    obtain ⟨-, leaves⟩ := lds_leaves_expected (Fin groups) 2 2 512 start node regs (fun _ _ => path rows) content g
      ((back.1.iterate (env content g i) line).start) (flow_clean_expected 2 2 512 128 1 2 node next (path rows) _ _ flow Nat.one_pos
        short walked (path_chain rows) (fun _ => rfl) fun n member j => known g j _) fixed
    rw [Graph.value_of_get _ formed more_nodes.2.2.2.2.2.2.2.1]
    show ((back.1.iterate (env content g i) line).lds ((back.1.iterate (env content g i) line).start + 1)).read
      ((graph.value (back.1.iterate (env content g i) line) 8 lane).toNat + 0) = _
    rw [read_value (begun content), Nat.add_zero, iterate_lds]
    refine Symbolic.Contracts.read_of_bytes fun k less => ?_
    refine leaves.written i.rev ⟨4 * (64 * i.rev.val + lane.rev.val), 4, ((regs g i.rev).vgpr 2)[lane.rev]⟩ ?_ k less
    refine lds_lists (op := (SymOp.store 0 0 (.lds 4) [(0, 5)]).denote (back.1.iterate (env content g i.rev) line) graph)
      (runs g i.rev) ?_ ((lds_entries (begun content) g i.rev line).mpr ⟨lane.rev, rfl⟩)
    obtain ⟨n, visits⟩ := visits_path inside (env content g i.rev)
    rw [live_path]
    refine mem_path.mpr ⟨n, _, visits, operation_mem.mpr ⟨(0, .store 0 0 (.lds 4) [(0, 5)]), term_access ?_, ?_⟩⟩
    · rw [events]; exact List.mem_cons_self
    · rw [node_graph, iterate_start, iterate_start]; rfl
  have disjoint {g h : Fin groups} {i j : Fin 2} {lane lane' : Fin 64} {line line' byte : Nat}
      (first : place line g i lane ≤ byte ∧ byte < place line g i lane + 4)
      (second : place line' h j lane' ≤ byte ∧ byte < place line' h j lane' + 4) :
      line = line' ∧ g = h ∧ i = j ∧ lane = lane' := by
    have := g.isLt
    have := h.isLt
    have := i.isLt
    have := j.isLt
    have := lane.isLt
    have := lane'.isLt
    dsimp only [place] at first second
    have lines : line = line' := by
      rcases Nat.lt_trichotomy line line' with less | same | less
      · have : (line + 1) * stride ≤ line' * stride := Nat.mul_le_mul_right _ less
        rw [Nat.succ_mul] at this
        omega
      · exact same
      · have : (line' + 1) * stride ≤ line * stride := Nat.mul_le_mul_right _ less
        rw [Nat.succ_mul] at this
        omega
    subst lines
    generalize line * stride = product at *
    exact ⟨rfl, Fin.ext (by omega), Fin.ext (by omega), Fin.ext (by omega)⟩
  refine ⟨?_, ?_, fun memory leaves => ⟨fun line inside g i lane => ?_, fun byte free => ?_⟩⟩
  · rintro ⟨g, i⟩ ⟨h, j⟩ a inA b inB byte atA atB
    obtain ⟨line, inside, lane, rfl⟩ := (stored g i a).mp inA
    obtain ⟨line', inside', lane', rfl⟩ := (stored h j b).mp inB
    obtain ⟨rfl, rfl, rfl, rfl⟩ := disjoint atA atB
    exact ⟨rfl, rfl⟩
  · intro g i _ n now visits event member
    obtain ⟨line, inside, rfl, last⟩ := path_visits used visits
    have begun := begun content
    change event ∈ (node n).1.events at member
    show Rest stores access _ (node n).1.last.regs.graph event
    rw [events] at member
    rw [node_graph]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl
    · exact ⟨nofun, nofun⟩
    · refine ⟨fun read member space => ?_, nofun⟩
      simp only [SymOp.denote, Pending.reads, List.mem_flatMap, List.mem_filterMap] at member
      obtain ⟨_, -, _, -, found⟩ := member
      split at found
      · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp found
        cases space
      · cases found
    · show RawWords (graph.value _ 22 0) (graph.value _ 24 0)
      rw [Graph.value_of_get _ formed nodes.2.2.2.2.2.1, Graph.value_of_get _ formed more_nodes.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      show RawWords ((back.1.iterate (env content g i) line).regs.sgpr 1) ((back.1.iterate (env content g i) line).regs.sgpr 3)
      rw [scalar_value begun g i line (by simp), scalar_value begun g i line (by simp)]
      exact launch.raw g i
    · refine ⟨nofun, fun store member => ?_⟩
      obtain ⟨lane, same⟩ := (buffer_entries begun g i line (small g inside) (records content g i inside)).mp
        (List.mem_map_of_mem member)
      have address : store.1 = base + (line * stride + (128 * g.val + (64 * i.val + lane.val)) * 4) := congrArg Stored.address same
      have := i.isLt
      have := lane.isLt
      have := room g inside
      show store.1 % 4 = 0 ∧ ∀ k < 4, access.writable (store.1 + k)
      rw [address]
      refine ⟨?_, fun k less => writable _ (by omega) (by omega)⟩
      have : 4 ∣ base + (line * stride + (128 * g.val + (64 * i.val + lane.val)) * 4) :=
        Nat.dvd_add (Nat.dvd_of_mod_eq_zero launch.aligned.1) (Nat.dvd_add
          ((Nat.dvd_of_mod_eq_zero launch.aligned.2).mul_left _) (Nat.dvd_mul_left ..))
      exact Nat.mod_eq_zero_of_dvd this
    · show (graph.value _ 31 0 != 0) = decide (n = 0)
      rw [decision_value begun g i line (few g) inside]
      rcases last with ⟨rfl, more⟩ | ⟨rfl, same⟩
      · simp; omega
      · simp [same]
  · refine Symbolic.Contracts.read_of_bytes fun k less => ?_
    rw [← loaded g i inside lane]
    exact leaves.written (g, i) _ ((stored g i _).mpr ⟨line, inside, lane, rfl⟩) k less
  · refine leaves.unwritten byte fun w entry member => ?_
    obtain ⟨line, inside, lane, rfl⟩ := (stored w.1 w.2 entry).mp member
    exact free line inside w.1 w.2 lane

end AMDGPU.Timeline.Rows
