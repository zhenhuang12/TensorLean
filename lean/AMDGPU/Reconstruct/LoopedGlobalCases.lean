import AMDGPU.Frontend.DecodeMode
import AMDGPU.Reconstruct.LoopedGlobal
import AMDGPU.Reconstruct.LoopedGlobalCasesSpec

/-! The program with a loop that stores the rows of a buffer. -/

namespace AMDGPU.Timeline.Rows

open Symbolic Separation

set_option maxRecDepth 100000

theorem rows_checked_expected : RowsCheckedExpected := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> kernel_rfl

/-! ### The two runs -/

evaluate_def back := (pass good true).elim (Except.error ()) Except.ok
evaluate_def leave := (pass good false).elim (Except.error ()) Except.ok

theorem back_eq : pass good true = some back := by kernel_rfl

theorem leave_eq : pass good false = some leave := by kernel_rfl

/-- Both runs have the graph of this one. -/
def graph : Graph := back.1.regs.graph

theorem leave_graph : leave.1.regs.graph = graph := by kernel_rfl

evaluate_def entries := Decode.codeInMode .gfx950 .standard good

theorem ran : run (Code.ofEntries entries) [0] 100 [true]
    { regs := .launch [(126, 0xffffffff), (127, 0xffffffff)], pc := 0, olderVm := true } = .ok back := by kernel_rfl

theorem formed : graph.Wf := (known_formed ran ⟨fun _ => 0xffffffff, by simp⟩).1

theorem nodes : graph.get 0 = some ⟨.const 0xffffffff, []⟩ ∧ graph.get 10 = some ⟨.sgpr 4, []⟩ ∧
    graph.get 11 = some ⟨.sgpr 6, []⟩ ∧ graph.get 13 = some ⟨.lanes (.bin .mul), [10, 11]⟩ ∧
    graph.get 21 = some ⟨.sgpr 0, []⟩ ∧ graph.get 22 = some ⟨.sgpr 1, []⟩ ∧ graph.get 25 = some ⟨.const 65535, []⟩ ∧
    graph.get 26 = some ⟨.lanes (.bin .and), [22, 25]⟩ ∧ graph.get 27 = some ⟨.const 1, []⟩ ∧
    graph.get 28 = some ⟨.lanes (.bin .add), [10, 27]⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> kernel_rfl

/-! ### Registers at the head of the loop -/

/-- The scalar registers after a pass. -/
def advance (s : SReg → Word) (index : SReg) : Word :=
  if index = 4 then s 4 + 1 else if index = 5 then s 4 * s 6 else
  if index = 126 ∨ index = 127 then 0xffffffff else s index

/-- What a register holds after a pass, as a node. -/
def holds (index : SReg) : Option Id → Bool
  | some id => if index = 4 then id == 28 else if index = 5 then id == 13 else
      if index = 126 ∨ index = 127 then id == 0 else graph.get id == some ⟨.sgpr index, []⟩
  | none => index != 4 && index != 5 && index != 126 && index != 127

theorem tables : (List.range 128).all (fun index => holds index (back.1.regs.sgpr.get index)) = true := by kernel_rfl

theorem item_kept : back.1.regs.vgpr.get 0 = some 3 ∧ graph.get 3 = some ⟨.vgpr 0, []⟩ := by
  constructor <;> kernel_rfl

theorem after_sgpr (env : Env) {index : SReg} (small : index < 128) :
    (back.1.after env).regs.sgpr index = advance env.regs.sgpr index := by
  obtain ⟨full, row, stride, product, -, -, -, -, one, next⟩ := nodes
  have here := List.all_eq_true.mp tables index (List.mem_range.mpr small)
  have node {id : Id} {op : Op} (found : graph.get id = some ⟨op, []⟩) :
      back.1.regs.graph.value env id = op.eval env [] := Graph.value_of_get env formed found
  simp only [SymPoint.after, SymRegs.values, advance]
  split
  · rename_i id found
    rw [found] at here
    simp only [holds] at here
    split at here
    · obtain rfl := eq_of_beq here
      rename_i same
      rw [ite_eq_left same]
      change graph.value env 28 0 = _
      rw [Graph.value_of_get env formed next]
      change graph.value env 10 0 + graph.value env 27 0 = _
      rw [Graph.value_of_get env formed row, Graph.value_of_get env formed one]
      rfl
    · rename_i other
      rw [ite_eq_right other]
      split at here
      · obtain rfl := eq_of_beq here
        rename_i same
        rw [ite_eq_left same]
        change graph.value env 13 0 = _
        rw [Graph.value_of_get env formed product]
        change graph.value env 10 0 * graph.value env 11 0 = _
        rw [Graph.value_of_get env formed row, Graph.value_of_get env formed stride]
        rfl
      · rename_i other
        rw [ite_eq_right other]
        split at here
        · obtain rfl := eq_of_beq here
          rename_i same
          rw [ite_eq_left same, node full]
          rfl
        · rename_i other
          rw [ite_eq_right other, node (eq_of_beq here)]
          rfl
  · rename_i found
    rw [found] at here
    simp only [holds, Bool.and_eq_true, bne_iff_ne] at here
    rw [ite_eq_right here.1.1.1, ite_eq_right here.1.1.2, ite_eq_right (by simp [here.1.2, here.2])]

theorem after_item (env : Env) : (back.1.after env).regs.vgpr 0 = env.regs.vgpr 0 := by
  simp only [SymPoint.after, SymRegs.values, item_kept.1]
  rw [show back.1.regs.graph.value env 3 = _ from Graph.value_of_get env formed item_kept.2]
  apply Vector.ext
  intro lane inside
  simp [Op.eval]

/-- The registers at the head after some passes. -/
theorem iterate_regs (env : Env) (pass : Nat) :
    (∀ index < 128, (back.1.iterate env pass).regs.sgpr index = (advance^[pass]) env.regs.sgpr index) ∧
    (back.1.iterate env pass).regs.vgpr 0 = env.regs.vgpr 0 := by
  induction pass with
  | zero => exact ⟨fun _ _ => rfl, rfl⟩
  | succ pass ih =>
    refine ⟨fun index small => ?_, (after_item _).trans ih.2⟩
    rw [Function.iterate_succ_apply', SymPoint.iterate, after_sgpr _ small]
    simp only [advance, ih.1 4 (by decide), ih.1 6 (by decide), ih.1 index small]

/-- The registers that the addresses depend on. -/
theorem advance_regs (s : SReg → Word) (pass : Nat) :
    (advance^[pass]) s 4 = s 4 + BitVec.ofNat 32 pass ∧
    ∀ index ∈ [0, 1, 2, 3, 6, 7, 8], (advance^[pass]) s index = s index := by
  induction pass with
  | zero => simp
  | succ pass ih =>
    rw [Function.iterate_succ_apply']
    constructor
    · simp only [advance, ite_true, ih.1]
      rw [BitVec.add_assoc]
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add]
    · intro index member
      rw [← ih.2 index member]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-! ### The whole program -/

theorem iterate_global (env : Env) (pass : Nat) : (back.1.iterate env pass).global = env.global := by
  induction pass with
  | zero => rfl
  | succ pass ih => exact ih

def site : Sites 2 := sites 128 (21, 26) place back.1

theorem sites_forms (width : Nat) (pointer : Id × Id) (place : Fin 2 → Nat → Fin 64 → Nat × List Nat) (last : SymPoint)
    (i : Fin 2) : last.regs.graph.wides ((sites width pointer place last).uniforms i) =
      (sites width pointer place last).forms i := rfl

theorem site_forms (i : Fin 2) : graph.wides (site.uniforms i) = site.forms i := sites_forms _ _ _ back.1 i

theorem back_checked : Separation.check graph site.uniforms site.forms site.fuel site.tensors back.2 site.place = true := by
  kernel_rfl

theorem leave_checked : Separation.check graph site.uniforms site.forms site.fuel site.tensors leave.2 site.place = true := by
  kernel_rfl

/-- The row that a pass writes. The run that leaves the loop writes the last. -/
def row (rows index pass : Nat) : Nat := if index = 0 then pass else rows - 1

/-- A pass of the loop, or the only one of the run that leaves it. -/
theorem takes {rows index pass : Nat} (h : Takes [rows - 1, 1] index pass) :
    index = 0 ∧ pass < rows - 1 ∨ index = 1 ∧ pass = 0 := by
  obtain ⟨count, found, less⟩ := h
  match index, found with
  | 0, found => cases found; exact .inl ⟨rfl, less⟩
  | 1, found => cases found; exact .inr ⟨rfl, Nat.lt_one_iff.mp less⟩
  | _ + 2, found => cases found

theorem layout {groups : Nat} {env : Fin groups → Fin 2 → Env} {base stride rows : Nat}
    (start : Start env base stride rows) (used : 0 < rows) (apart : 512 * groups ≤ stride)
    (bounded : rows * stride < 2 ^ 32) (g : Fin groups) {line : Nat} (inside : line < rows) (events : List Event)
    (runs : Fin 2 → Prop) :
    RunLayout runs (fun i => back.1.iterate (env g i) line) graph events site.uniforms site.tensors site.place
      (launchAtoms (advance^[line] (env g 0).regs.sgpr) (env g 0).global unnamed) (fun _ => [])
      [⟨base, 4, [⟨4, 128 * groups⟩, ⟨stride, rows⟩]⟩] := by
  have positive := Nat.zero_lt_of_lt g.isLt
  have few : rows < 2 ^ 32 := by
    have : rows * 1 ≤ rows * stride := Nat.mul_le_mul_left _ (by omega)
    omega
  have wide : stride < 2 ^ 32 := by
    have : 1 * stride ≤ rows * stride := Nat.mul_le_mul_right _ used
    omega
  have registers (i : Fin 2) : ∀ index < 128, (back.1.iterate (env g i) line).regs.sgpr index =
      (advance^[line]) (env g 0).regs.sgpr index := by
    have agree : ∀ index < 128, (advance^[line]) (env g i).regs.sgpr index = (advance^[line]) (env g 0).regs.sgpr index := by
      clear inside
      induction line with
      | zero => exact start.shared g i 0
      | succ line ih =>
        intro index small
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        simp only [advance, ih 4 (by decide), ih 6 (by decide), ih index small]
    intro index small
    rw [(iterate_regs (env g i) line).1 index small, agree index small]
  have one {index : Nat} (small : index < 128) : launchAtoms (advance^[line] (env g 0).regs.sgpr) (env g 0).global
      unnamed index = (advance^[line]) (env g 0).regs.sgpr index := by
    unfold launchAtoms
    dsimp only
    rw [ite_eq_left (Nat.lt_trans small (by decide)), ite_eq_left small]
  obtain ⟨counter, kept⟩ := advance_regs (env g 0).regs.sgpr line
  have only {n : Nat} {tensor : Tensor} (found : site.tensors[n]? = some tensor) : n = 0 := by
    have := (List.getElem?_eq_some_iff.mp found).1
    simpa [site, sites, tensors] using this
  refine ⟨fun i _ => ?_, rfl, ?_, ?_, ?_⟩
  · have := launch_uniform_expected graph (back.1.iterate (env g i) line) (64 * i.val) [] []
      (advance^[line] (env g 0).regs.sgpr) unnamed formed (by simp) (registers i) (by simp)
      (fun lane => by rw [(iterate_regs (env g i) line).2]; exact start.items g i lane)
    rw [iterate_global, start.memory g i 0] at this
    exact this
  · intro i _ n tensor region found same pointer member lane
    obtain rfl := only found
    cases found
    cases same
    obtain rfl := List.mem_singleton.mp member
    obtain ⟨-, -, -, -, low, upper, limit, high, -, -⟩ := nodes
    rw [Graph.value_of_get _ formed low, Graph.value_of_get _ formed high]
    change (pair ((back.1.iterate (env g i) line).regs.sgpr 0)
      (graph.value (back.1.iterate (env g i) line) 22 lane &&&
        graph.value (back.1.iterate (env g i) line) 25 lane)).toNat = base + 0
    rw [Graph.value_of_get _ formed upper, Graph.value_of_get _ formed limit]
    change (pair ((back.1.iterate (env g i) line).regs.sgpr 0)
      ((back.1.iterate (env g i) line).regs.sgpr 1 &&& 0xffff)).toNat = base + 0
    rw [registers i 0 (by decide), registers i 1 (by decide), kept 0 (by simp), kept 1 (by simp)]
    exact start.pointer g 0
  · intro n tensor region found same
    obtain rfl := only found
    cases found
    cases same
    constructor
    · change [(Affine.value _ ⟨4, []⟩).toNat, (Affine.value _ ⟨0, [(6, 1)]⟩).toNat] = [4, stride]
      simp only [Affine.value, List.foldr_cons, List.foldr_nil, one (show 6 < 128 by decide), kept 6 (by simp),
        start.stride g 0]
      simpa using wide
    · change (rows - 1) * stride + ((128 * groups - 1) * 4 + 4) ≤ 2 ^ 32
      have : (rows - 1) * stride + stride = rows * stride := by rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel used]
      omega
  · intro i _ n piece _ lane tensor region foundTensor same _ _
    cases foundTensor
    cases same
    change InRange [⟨4, 128 * groups⟩, ⟨stride, rows⟩]
      [64 * i.val + lane.val + 128 * (launchAtoms _ _ _ 8).toNat, 0 + 1 * (launchAtoms _ _ _ 4).toNat]
    rw [one (show 8 < 128 by decide), one (show 4 < 128 by decide), kept 8 (by simp), counter, start.first g 0,
      start.group g 0]
    have small : g.val < 2 ^ 32 := by have := g.isLt; omega
    have : (0 + BitVec.ofNat 32 line : Word).toNat = line := by
      change (0#32 + BitVec.ofNat 32 line).toNat = line
      rw [BitVec.zero_add, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_trans inside few)
    have := g.isLt
    have := i.isLt
    have := lane.isLt
    refine ⟨?_, ?_, trivial⟩
    · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]; dsimp only; omega
    · dsimp only; omega

theorem rows_expected : RowsExpected := by
  intro again exit isAgain isExit groups env base stride rows start used apart bounded program stored
  cases back_eq.symm.trans isAgain
  cases leave_eq.symm.trans isExit
  rcases Nat.eq_zero_or_pos groups with rfl | positive
  · exact ⟨fun g => g.elim0, fun w => w.1.elim0, fun w => w.1.elim0⟩
  have few (g : Fin groups) : rows < 2 ^ 32 := by
    have : rows * 1 ≤ rows * stride := Nat.mul_le_mul_left _ (by omega)
    omega
  have arrives (env : Env) {index pass : Nat} (h : Takes [rows - 1, 1] index pass) :
      envAt program [rows - 1, 1] env index pass = back.1.iterate env (row rows index pass) := by
    rcases takes h with ⟨rfl, -⟩ | ⟨rfl, rfl⟩ <;> rfl
  have below {index pass : Nat} (h : Takes [rows - 1, 1] index pass) : row rows index pass < rows := by
    rcases takes h with ⟨rfl, less⟩ | ⟨rfl, rfl⟩
    · exact Nat.lt_of_lt_of_le less (Nat.sub_le _ _)
    · exact Nat.sub_lt used Nat.one_pos
  have final := looped_global_expected (Fin groups) 2 (fun _ => program) (fun _ _ => [rows - 1, 1]) (fun _ _ => True) env
    (fun _ _ => site)
    (fun g index pass => launchAtoms (advance^[row rows index pass] (env g 0).regs.sgpr) (env g 0).global unnamed)
    (fun _ _ _ _ => []) [⟨base, 4, [⟨4, 128 * groups⟩, ⟨stride, rows⟩]⟩] ?_ ?_ (List.pairwise_singleton _ _) ?_
  · refine ⟨fun g i => ?_, final.1, fun w entry member => ?_⟩
    · rw [trips, start.rows, start.first]
      have := few g
      change (BitVec.ofNat 32 rows - 0#32 - 1#32).toNat = rows - 1
      rw [BitVec.sub_zero, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    · obtain ⟨region, listed, low, high⟩ := final.2 w entry member
      obtain rfl := List.mem_singleton.mp listed
      refine ⟨low, Nat.le_trans high ?_⟩
      change base + ((rows - 1) * stride + ((128 * groups - 1) * 4 + 4)) ≤ base + rows * stride
      have : (rows - 1) * stride + stride = rows * stride := by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel used]
      omega
  · intro g index stretch found
    have both : stretch.last.regs.graph = graph ∧
        Separation.check graph site.uniforms site.forms site.fuel site.tensors stretch.events site.place = true := by
      match index, found with
      | 0, found => rw [← Option.some.inj found]; exact ⟨rfl, back_checked⟩
      | 1, found => rw [← Option.some.inj found]; exact ⟨leave_graph, leave_checked⟩
    rw [both.1]
    refine ⟨formed, site_forms, both.2, fun pass h => ?_⟩
    obtain ⟨_, -, h⟩ := h
    have all := layout start used apart bounded g (below h) stretch.events
      (fun i => True ∧ Takes [rows - 1, 1] index pass)
    simpa only [arrives _ h] using all
  · intro region member
    obtain rfl := List.mem_singleton.mp member
    change 4 ≤ 4 ∧ (128 * groups - 1) * 4 + 4 ≤ stride ∧ True
    refine ⟨Nat.le_refl _, ?_, trivial⟩
    omega
  · intro g h index index' pass pass' stretch stretch' number tensor tensor' _ _ takesA takesB _ _ found found'
    obtain rfl := Option.some.inj (found.symm.trans found')
    obtain ⟨-, -, takesA⟩ := takesA
    obtain ⟨-, -, takesB⟩ := takesB
    have first : number = 0 := by
      have := (List.getElem?_eq_some_iff.mp found).1
      simpa [site, sites, tensors] using this
    subst first
    cases found
    refine ⟨rfl, fun same _ => ?_⟩
    have atom {g : Fin groups} {line index : Nat} (small : index < 128) :
        launchAtoms (advance^[line] (env g 0).regs.sgpr) (env g 0).global unnamed index =
          (advance^[line]) (env g 0).regs.sgpr index := by
      unfold launchAtoms
      dsimp only
      rw [ite_eq_left (Nat.lt_trans small (by decide)), ite_eq_left small]
    have groupAtom := same _ List.mem_cons_self 8 rfl
    have rowAtom := same _ (List.mem_cons_of_mem _ List.mem_cons_self) 4 rfl
    rw [atom (by decide), atom (by decide), (advance_regs _ _).2 8 (by simp), (advance_regs _ _).2 8 (by simp),
      start.group, start.group] at groupAtom
    rw [atom (by decide), atom (by decide), (advance_regs _ _).1, (advance_regs _ _).1, start.first, start.first] at rowAtom
    change 0#32 + _ = 0#32 + _ at rowAtom
    rw [BitVec.zero_add, BitVec.zero_add] at rowAtom
    have large := few g
    have small (g : Fin groups) : g.val < 2 ^ 32 := by
      have := g.isLt
      have : 1 * stride ≤ rows * stride := Nat.mul_le_mul_right _ used
      omega
    have sameGroup := congrArg BitVec.toNat groupAtom
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (small g), Nat.mod_eq_of_lt (small h)] at sameGroup
    have sameRow := congrArg BitVec.toNat rowAtom
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans (below takesA) large),
      Nat.mod_eq_of_lt (Nat.lt_trans (below takesB) large)] at sameRow
    refine ⟨Fin.ext sameGroup, ?_⟩
    rcases takes takesA with ⟨rfl, lessA⟩ | ⟨rfl, rfl⟩ <;> rcases takes takesB with ⟨rfl, lessB⟩ | ⟨rfl, rfl⟩ <;>
      simp only [row, ite_true, Nat.one_ne_zero, ite_false] at sameRow
    · exact ⟨rfl, sameRow⟩
    · omega
    · omega
    · exact ⟨rfl, rfl⟩

end AMDGPU.Timeline.Rows
