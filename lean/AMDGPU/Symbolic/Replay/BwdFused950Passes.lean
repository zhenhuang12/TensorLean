import AMDGPU.Reconstruct.LoopedLds
import AMDGPU.Symbolic.MetaTheory.Elements
import AMDGPU.Symbolic.Replay.BwdFused950Elements

/-!
Every global access of a wave lies in its tensor, in every pass through the loops of the fused backward kernel of
gfx950. `BwdFused950Elements` checks one pass from the forms of the registers at the loop heads. Here the forms hold
at the head of each pass, by induction.
-/

namespace AMDGPU.Symbolic.Replay.Loops950

open Wide

set_option maxRecDepth 1000000

/-! ### Atoms -/

/-- The number of blocks of 64 rows, as the kernel calculates it. -/
def blocksOf (length : Word) : Word :=
  (length + ((length + 63).sshiftRight 31) >>> 26 + 63).sshiftRight 6

/-- The head that the kernel serves in the workgroup with this first id. The kernel spreads workgroups over
8 compute dies. -/
def headOf (first : Word) : Word :=
  let rounded := first + (first.sshiftRight 31) >>> 29
  let die := first - (rounded &&& 4294967288)
  let share := rounded.sshiftRight 3
  (if die.slt 2 then die else share) + if die.slt 2 then share else 2

def argument (env : Env) (offset : Nat) : Word :=
  env.global.read ((pair (env.regs.sgpr 0) (env.regs.sgpr 1)).toNat + offset)

def named (head queries keys first second : Word) : Nat → Word
  | 0 => first
  | 1 => second
  | 2 => head
  | 3 => queries
  | 4 => keys
  | _ => 0

/-- The atoms of `setting` in a wave that starts with `env`, in pass `first` of the first loop and `second` of the
second. -/
def atomsOf (env : Env) (first second : Nat) : Nat → Word :=
  Separation.launchAtoms env.regs.sgpr env.global (named (headOf (env.regs.sgpr 16)) (blocksOf (argument env 204))
    (blocksOf (argument env 208)) (BitVec.ofNat 32 first) (BitVec.ofNat 32 second))

theorem atomsOf_scalar (env : Env) (first second : Nat) {atom : Nat} (small : atom < 128) :
    atomsOf env first second atom = env.regs.sgpr atom := by
  unfold atomsOf Separation.launchAtoms
  dsimp only
  rw [ite_eq_left (by omega), ite_eq_left small]

theorem atomsOf_argument (env : Env) (first second : Nat) {word : Nat} (small : word < 112) :
    atomsOf env first second (128 + word) = argument env (4 * word) := by
  unfold atomsOf Separation.launchAtoms argument
  dsimp only
  rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]

/-- The atoms that no loop counts. -/
theorem atomsOf_fixed (env : Env) (first second first' second' : Nat) {atom : Nat}
    (fixed : atom < 240 ∨ 241 < atom ∧ atom < 256) :
    atomsOf env first second atom = atomsOf env first' second' atom := by
  have word : atom < 2 ^ 16 := by omega
  unfold atomsOf Separation.launchAtoms
  dsimp only
  simp only [word, ite_true]
  by_cases base : atom < 240
  · simp only [base, ite_true]
  · obtain ⟨rest, rfl⟩ : ∃ rest, atom = 242 + rest := ⟨atom - 242, by omega⟩
    simp only [base, show ¬242 + rest < 128 by omega, ite_false, show 242 + rest - 240 = rest + 2 by omega]
    match rest with
    | 0 | 1 | 2 => rfl
    | _ + 3 => rfl

theorem atomsOf_first (env : Env) (first second : Nat) : atomsOf env first second 240 = BitVec.ofNat 32 first := rfl
theorem atomsOf_second (env : Env) (first second : Nat) : atomsOf env first second 241 = BitVec.ofNat 32 second := rfl
theorem atomsOf_head (env : Env) (first second : Nat) :
    atomsOf env first second 242 = headOf (env.regs.sgpr 16) := rfl

theorem advance_first (env : Env) (first second : Nat) :
    Advances 240 (atomsOf env first second) (atomsOf env (first + 1) second) :=
  launch_advances (slot := 0) (by decide) fun index => by
    match index with
    | 0 => exact BitVec.ofNat_add ..
    | 1 | 2 | 3 | 4 => exact (BitVec.add_zero _).symm
    | _ + 5 => exact (BitVec.add_zero _).symm

theorem advance_second (env : Env) (first second : Nat) :
    Advances 241 (atomsOf env first second) (atomsOf env first (second + 1)) :=
  launch_advances (slot := 1) (by decide) fun index => by
    match index with
    | 1 => exact BitVec.ofNat_add ..
    | 0 | 2 | 3 | 4 => exact (BitVec.add_zero _).symm
    | _ + 5 => exact (BitVec.add_zero _).symm

theorem atomsOf_product (env : Env) (first second atom : Nat) (large : 2 ^ 16 ≤ atom) :
    atomsOf env first second atom =
      atomsOf env first second (atom / 256 % 256) * atomsOf env first second (atom % 256) :=
  ((advance_first env first second).both atom large).2

/-! ### Named nodes -/

private def number (value : Nat) : Term := .app0 (.const value)
private def binary (op : BinOp) (a b : Term) : Term := .app2 (.lanes (.bin op)) a b
private def argumentTerm (offset : Nat) : Term :=
  .app3 (.readGlobal false offset) (.app0 (.sgpr 0)) (.app0 (.sgpr 1)) (number 0)

private def blocksTerm (length : Term) : Term :=
  binary .sar (binary .add (binary .add length
    (binary .shr (binary .sar (binary .add length (number 63)) (number 31)) (number 26))) (number 63)) (number 6)

private def roundedTerm : Term :=
  binary .add (.app0 (.sgpr 16)) (binary .shr (binary .sar (.app0 (.sgpr 16)) (number 31)) (number 29))
private def dieTerm : Term := binary .sub (.app0 (.sgpr 16)) (binary .and roundedTerm (number 4294967288))
private def shareTerm : Term := binary .sar roundedTerm (number 3)
private def headTerm : Term :=
  let few : Term := .app2 (.lanes (.scmp .ltI32)) dieTerm (number 2)
  binary .add (.app3 (.lanes .select) few dieTerm shareTerm) (.app3 (.lanes .select) few shareTerm (number 2))

variable {env : Env} {refs : Id → LaneWord} {lane : Fin 64}

private theorem argument_value (offset : Nat) : (argumentTerm offset).eval env refs lane = argument env offset := by
  simp only [argumentTerm, number, Term.eval, Op.eval, argument, Env.globalAt]
  rfl

private theorem blocks_value {length : Term} {value : Word} (same : length.eval env refs lane = value) :
    (blocksTerm length).eval env refs lane = blocksOf value := by
  subst same
  rfl

private theorem select_flag (b : Bool) (x y : Word) : (if flag b = 0 then y else x) = if b = true then x else y := by
  cases b <;> rfl

private theorem head_value : headTerm.eval env refs lane = headOf (env.regs.sgpr 16) := by
  simp only [headTerm, binary, Term.eval, Op.eval, List.map, LaneOp.eval, SCmp.eval, select_flag]
  rfl

theorem enter_head : enter.1.regs.graph.term 40 31 = headTerm := by kernel_rfl
theorem noQueries_head : noQueries.1.regs.graph.term 40 31 = headTerm := by kernel_rfl
theorem queriesOnly_head : queriesOnly.1.regs.graph.term 40 31 = headTerm := by kernel_rfl
theorem noKeys_head : noKeys.1.regs.graph.term 40 31 = headTerm := by kernel_rfl
theorem enter_blocks : enter.1.regs.graph.term 40 685 = blocksTerm (argumentTerm 204) := by kernel_rfl
theorem between_blocks : between.1.regs.graph.term 40 1007 = blocksTerm (.app0 (.sgpr 71)) := by kernel_rfl
theorem queriesOnly_blocks : queriesOnly.1.regs.graph.term 40 574 = blocksTerm (argumentTerm 208) := by kernel_rfl

/-! ### One run -/

/-- What the addresses of wave `wave` depend on at the entry point. -/
structure Entering (wave : Fin 4) (env : Env) : Prop where
  low : env.regs.sgpr 126 = 0xffffffff
  high : env.regs.sgpr 127 = 0xffffffff
  item : ∀ lane : Fin 64, (env.regs.vgpr 0)[lane] = BitVec.ofNat 32 (64 * wave.val + lane.val)
  short : ∀ atom ∈ setting.short, (atomsOf env 0 0 atom).toNat < 2 ^ 16

/-- All events of a run from these heads have their places, with these atoms. The first two registers still point to the
kernel arguments. -/
def Located (heads : Heads) (names : List (Id × Nat)) (atoms : Nat → Word) (env : Env)
    (run : SymPoint × List Event) : Prop :=
  let forms := heads.forms ⟨names, setting.short⟩ run.1.regs.graph
  Known? atoms env run.1.regs.graph forms ∧ (∀ event ∈ run.2, event.placed run.1.regs.graph forms
    setting.coordinates setting.tensors setting.short setting.arguments = true) ∧
      env.regs.sgpr 0 = atoms 0 ∧ env.regs.sgpr 1 = atoms 1

theorem launch_hold {wave : Fin 4} (entering : Entering wave env) :
    (atLaunch wave).Hold (atomsOf env 0 0) env where
  sgpr index x found := by
    obtain ⟨front, back, whole, -⟩ := List.lookup_eq_some_iff.mp found
    have member : (index, x) ∈ (atLaunch wave).sgprs := by rw [whole]; simp
    obtain ⟨index', inside, same⟩ := List.mem_map.mp member
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    have inside := List.mem_range.mp inside
    split_ifs with large
    · have value : env.regs.sgpr index' = (⟨0xffffffff, []⟩ : Affine).value (atomsOf env 0 0) := by
        have : index' = 126 ∨ index' = 127 := by omega
        rcases this with rfl | rfl
        · exact entering.low
        · exact entering.high
      rw [value]
      exact same_stands _
    · rw [← atomsOf_scalar env 0 0 inside, ← Heads.atom_value (atoms := atomsOf env 0 0)]
      exact same_stands _
  vgpr index x found := by
    obtain ⟨front, back, whole, -⟩ := List.lookup_eq_some_iff.mp found
    have member : (index, x) ∈ [((0 : Nat), Wide.items (64 * wave.val))] := by
      rw [show [((0 : Nat), Wide.items (64 * wave.val))] = _ from whole]; simp
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp member)
    exact (Wide.items_stands _).congr fun lane => (entering.item lane).symm
  lane index lane x found := by cases found

theorem run_located {heads : Heads} {names : List (Id × Nat)} {run : SymPoint × List Event}
    {next : List (Heads × (Wide → Option Wide))} (h : heads.leads names setting run next = true)
    (wf : run.1.regs.graph.Wf) {wave : Fin 4} {start : Env} (entering : Entering wave start) {first second : Nat}
    (global : env.global = start.global) (hold : heads.Hold (atomsOf start first second) env)
    (base : env.regs.sgpr 0 = start.regs.sgpr 0 ∧ env.regs.sgpr 1 = start.regs.sgpr 1)
    (nodes : ∀ id atom, names.lookup id = some atom →
      ∀ lane, run.1.regs.graph.value env id lane = atomsOf start first second atom) :
    Located heads names (atomsOf start first second) env run ∧
      ∀ entry ∈ next, ∀ atoms' : Nat → Word, (∀ x y value, x.packed = true → entry.2 x = some y →
        Stands (atomsOf start first second) y value → Stands atoms' x value) → entry.1.Hold atoms' (run.1.after env) := by
  have short : ∀ atom ∈ setting.short, (atomsOf start first second atom).toNat < 2 ^ 16 := fun atom member => by
    rw [atomsOf_fixed start first second 0 0 (.inl ((by decide : ∀ atom ∈ setting.short, atom < 240) atom member))]
    exact entering.short atom member
  obtain ⟨known, placed, leads⟩ := Heads.leads_sound h wf
    (by rw [global]; rfl) hold base.1 base.2 ⟨nodes, short⟩
  have registers : env.regs.sgpr 0 = atomsOf start first second 0 ∧ env.regs.sgpr 1 = atomsOf start first second 1 :=
    ⟨base.1.trans (atomsOf_scalar start first second (by decide)).symm,
      base.2.trans (atomsOf_scalar start first second (by decide)).symm⟩
  exact ⟨⟨known, placed, registers⟩, fun entry member atoms' sound => leads entry member _ rfl atoms' sound⟩

/-! ### The main way -/

/-- A property of the four waves. -/
private theorem four {P : Fin 4 → Prop} (zero : P 0) (one : P 1) (two : P 2) (three : P 3) : ∀ wave, P wave
  | 0 => zero
  | 1 => one
  | 2 => two
  | 3 => three

/-- The scalar registers in which the tables keep an atom. -/
def keeps (heads : Heads) (registers : List (Nat × Nat)) : Bool :=
  registers.all fun entry => heads.sgprs.lookup entry.1 == some (Wide.same ⟨0, [(entry.2, 1)]⟩)

theorem keeps_value {heads : Heads} {registers : List (Nat × Nat)} {atoms : Nat → Word} (h : keeps heads registers = true)
    (hold : heads.Hold atoms env) : ∀ entry ∈ registers, env.regs.sgpr entry.1 = atoms entry.2 := by
  intro entry member
  have found := beq_iff_eq.mp (List.all_eq_true.mp h entry member)
  have same := (hold.sgpr _ _ found).unique (same_stands _)
  rw [← Heads.atom_value (atoms := atoms)]
  exact congrFun same 0

/-- The registers of the first loop that other proofs use, with the atoms of their values. -/
def registers₁ : List (Nat × Nat) := [(0, 0), (1, 1), (91, 240), (9, 243)]
def registersMiddle : List (Nat × Nat) := [(0, 0), (1, 1), (70, 179), (71, 180)]
def registers₂ : List (Nat × Nat) := [(0, 0), (1, 1), (28, 241), (13, 244)]

theorem head₁_keeps : ∀ wave, keeps (head₁Table wave) registers₁ = true :=
  four (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem middle_keeps : ∀ wave, keeps (middleTable wave) registersMiddle = true :=
  four (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem head₂_keeps : ∀ wave, keeps (head₂Table wave) registers₂ = true :=
  four (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem final_keeps : ∀ wave, keeps (finalTable wave) [(0, 0), (1, 1)] = true :=
  four (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

private theorem base_of {heads : Heads} {registers : List (Nat × Nat)} {start : Env} {first second : Nat}
    (kept : keeps heads registers = true) (hold : heads.Hold (atomsOf start first second) env)
    (zero : (0, 0) ∈ registers) (one : (1, 1) ∈ registers) :
    env.regs.sgpr 0 = start.regs.sgpr 0 ∧ env.regs.sgpr 1 = start.regs.sgpr 1 :=
  ⟨(keeps_value kept hold _ zero).trans (atomsOf_scalar start first second (by decide)),
    (keeps_value kept hold _ one).trans (atomsOf_scalar start first second (by decide))⟩

private theorem iterate_global (last : SymPoint) (env : Env) : ∀ pass, (last.iterate env pass).global = env.global
  | 0 => rfl
  | pass + 1 => iterate_global last env pass

variable {wave : Fin 4}

private theorem initial_first {start : Env} {x y : Wide} {value : LaneWord} (packed : x.packed = true)
    (same : some (x.initial 240) = some y) (stands : Stands (atomsOf start 0 0) y value) :
    Stands (atomsOf start 0 0) x value := by
  cases same
  exact initial_stands rfl (atomsOf_product start 0 0) packed stands

private theorem initial_second {start : Env} {passes : Nat} {x y : Wide} {value : LaneWord} (packed : x.packed = true)
    (same : some (x.initial 241) = some y) (stands : Stands (atomsOf start passes 0) y value) :
    Stands (atomsOf start passes 0) x value := by
  cases same
  exact initial_stands rfl (atomsOf_product start passes 0) packed stands

private theorem enter_names (wf : enter.1.regs.graph.Wf) : ∀ id atom, enterNames.lookup id = some atom →
    ∀ lane, enter.1.regs.graph.value env id lane = atomsOf env 0 0 atom := by
  intro id atom found lane
  obtain ⟨front, back, whole, -⟩ := List.lookup_eq_some_iff.mp found
  have member : (id, atom) ∈ enterNames := by rw [whole]; simp
  simp only [enterNames, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at member
  rcases member with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [Graph.value_eq env wf enter_head]; exact head_value
  · rw [Graph.value_eq env wf enter_blocks]; exact blocks_value (argument_value 204)

private theorem enter_part (entering : Entering wave env) : Located (atLaunch wave) enterNames (atomsOf env 0 0) env enter ∧
    (head₁Table wave).Hold (atomsOf env 0 0) (head₁ env) := by
  have wf := (Timeline.run_formed enter_ran).1
  have leads : ∀ wave : Fin 4, Heads.leads (atLaunch wave) enterNames setting enter
      [(head₁Table wave, fun x => some (x.initial 240))] = true :=
    four enterLeads_0 enterLeads_1 enterLeads_2 enterLeads_3
  obtain ⟨located, next⟩ := run_located (leads wave) wf entering rfl (launch_hold entering) ⟨rfl, rfl⟩ (enter_names wf)
  exact ⟨located, next _ (List.mem_singleton_self _) _ fun _ _ _ packed same stands => initial_first packed same stands⟩

private theorem passes₁ (entering : Entering wave env) : ∀ pass,
    (head₁Table wave).Hold (atomsOf env pass 0) (again₁.1.iterate (head₁ env) pass) ∧
      Located (head₁Table wave) [] (atomsOf env pass 0) (again₁.1.iterate (head₁ env) pass) again₁ := by
  have leads : ∀ wave : Fin 4, Heads.leads (head₁Table wave) [] setting again₁ [(head₁Table wave, (·.advance 240))] = true :=
    four again₁Leads_0 again₁Leads_1 again₁Leads_2 again₁Leads_3
  have one pass (hold : (head₁Table wave).Hold (atomsOf env pass 0) (again₁.1.iterate (head₁ env) pass)) :=
    run_located (leads wave) (Timeline.run_formed again₁_ran).1 entering (iterate_global again₁.1 (head₁ env) pass) hold
      (base_of (head₁_keeps wave) hold (by decide) (by decide)) (fun _ _ none => nomatch none)
  have all : ∀ pass, (head₁Table wave).Hold (atomsOf env pass 0) (again₁.1.iterate (head₁ env) pass) := by
    intro pass
    induction pass with
    | zero => exact (enter_part entering).2
    | succ pass hold =>
      exact (one pass hold).2 _ (List.mem_singleton_self _) _ fun _ _ _ packed same stands =>
        advance_stands (advance_first env pass 0) packed same stands
  exact fun pass => ⟨all pass, (one pass (all pass)).1⟩

private theorem exit₁_part (entering : Entering wave env) (passes : Nat) :
    Located (head₁Table wave) [] (atomsOf env passes 0) (again₁.1.iterate (head₁ env) passes) exit₁ ∧
      (middleTable wave).Hold (atomsOf env passes 0) (exit₁.1.after (again₁.1.iterate (head₁ env) passes)) := by
  have leads : ∀ wave : Fin 4, Heads.leads (head₁Table wave) [] setting exit₁ [(middleTable wave, some)] = true :=
    four exit₁Leads_0 exit₁Leads_1 exit₁Leads_2 exit₁Leads_3
  have hold := (passes₁ entering passes).1
  obtain ⟨located, next⟩ := run_located (leads wave) (Timeline.run_formed exit₁_ran).1 entering (iterate_global again₁.1 (head₁ env) passes) hold
    (base_of (head₁_keeps wave) hold (by decide) (by decide)) (fun _ _ none => nomatch none)
  exact ⟨located, next _ (List.mem_singleton_self _) _ fun _ _ _ _ same stands => by cases same; exact stands⟩

/-- The number of passes of the first loop. -/
def passesOf₁ (env : Env) : Nat := trips (head₁ env) 91 9

private theorem middle_part (entering : Entering wave env) :
    (middleTable wave).Hold (atomsOf env (passesOf₁ env) 0) (middle env) := (exit₁_part entering _).2

private theorem middle_global (env : Env) : (middle env).global = env.global := iterate_global again₁.1 (head₁ env) _

private theorem between_part (entering : Entering wave env) :
    Located (middleTable wave) betweenNames (atomsOf env (passesOf₁ env) 0) (middle env) between ∧
      (head₂Table wave).Hold (atomsOf env (passesOf₁ env) 0) (head₂ env) := by
  have wf := (Timeline.run_formed between_ran).1
  have leads : ∀ wave : Fin 4, Heads.leads (middleTable wave) betweenNames setting between
      [(head₂Table wave, fun x => some (x.initial 241))] = true :=
    four betweenLeads_0 betweenLeads_1 betweenLeads_2 betweenLeads_3
  have hold := middle_part entering
  obtain ⟨located, next⟩ := run_located (leads wave) wf entering (middle_global env) hold
    (base_of (middle_keeps wave) hold (by decide) (by decide)) (by
      intro id atom found lane
      obtain ⟨front, back, whole, -⟩ := List.lookup_eq_some_iff.mp found
      have member : (id, atom) ∈ betweenNames := by rw [whole]; simp
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp member)
      rw [Graph.value_eq _ wf between_blocks]
      refine blocks_value ?_
      exact (keeps_value (middle_keeps wave) hold (71, 180) (by decide)).trans
        (atomsOf_argument env _ 0 (word := 52) (by decide)))
  exact ⟨located, next _ (List.mem_singleton_self _) _ fun _ _ _ packed same stands =>
    initial_second packed same stands⟩

/-- The second loop from a head whose registers have the forms of the table. -/
private theorem passes₂ (entering : Entering wave env) {passes : Nat} {head : Env} (global : head.global = env.global)
    (start : (head₂Table wave).Hold (atomsOf env passes 0) head) : ∀ pass,
    (head₂Table wave).Hold (atomsOf env passes pass) (again₂.1.iterate head pass) ∧
      Located (head₂Table wave) [] (atomsOf env passes pass) (again₂.1.iterate head pass) again₂ := by
  have leads : ∀ wave : Fin 4, Heads.leads (head₂Table wave) [] setting again₂ [(head₂Table wave, (·.advance 241))] = true :=
    four again₂Leads_0 again₂Leads_1 again₂Leads_2 again₂Leads_3
  have one pass (hold : (head₂Table wave).Hold (atomsOf env passes pass) (again₂.1.iterate head pass)) :=
    run_located (leads wave) (Timeline.run_formed again₂_ran).1 entering ((iterate_global again₂.1 head pass).trans global) hold
      (base_of (head₂_keeps wave) hold (by decide) (by decide)) (fun _ _ none => nomatch none)
  have all : ∀ pass, (head₂Table wave).Hold (atomsOf env passes pass) (again₂.1.iterate head pass) := by
    intro pass
    induction pass with
    | zero => exact start
    | succ pass hold =>
      exact (one pass hold).2 _ (List.mem_singleton_self _) _ fun _ _ _ packed same stands =>
        advance_stands (advance_second env passes pass) packed same stands
  exact fun pass => ⟨all pass, (one pass (all pass)).1⟩

private theorem finish (entering : Entering wave env) {passes : Nat} {head : Env} (global : head.global = env.global)
    (start : (head₂Table wave).Hold (atomsOf env passes 0) head) (pass : Nat) :
    Located (head₂Table wave) [] (atomsOf env passes pass) (again₂.1.iterate head pass) exit₂ ∧
      Located (finalTable wave) [] (atomsOf env passes pass) (exit₂.1.after (again₂.1.iterate head pass)) leave := by
  have leads : ∀ wave : Fin 4, Heads.leads (head₂Table wave) [] setting exit₂ [(finalTable wave, some)] = true :=
    four exit₂Leads_0 exit₂Leads_1 exit₂Leads_2 exit₂Leads_3
  have last : ∀ wave : Fin 4, Heads.leads (finalTable wave) [] setting leave [] = true :=
    four leaveLeads_0 leaveLeads_1 leaveLeads_2 leaveLeads_3
  have hold := (passes₂ entering global start pass).1
  have same := (iterate_global again₂.1 head pass).trans global
  obtain ⟨located, next⟩ := run_located (leads wave) (Timeline.run_formed exit₂_ran).1 entering same hold
    (base_of (head₂_keeps wave) hold (by decide) (by decide)) (fun _ _ none => nomatch none)
  have hold : (finalTable wave).Hold (atomsOf env passes pass) (exit₂.1.after (again₂.1.iterate head pass)) :=
    next _ (List.mem_singleton_self _) _ fun _ _ _ _ same stands => by cases same; exact stands
  exact ⟨located, (run_located (env := exit₂.1.after (again₂.1.iterate head pass)) (last wave) (Timeline.run_formed leave_ran).1 entering (show _ = env.global from same) hold
    (base_of (final_keeps wave) hold (by decide) (by decide)) (fun _ _ none => nomatch none)).1⟩

/-- Every access of a wave that has a block of queries and one of keys. -/
structure MainLocated (wave : Fin 4) (env : Env) : Prop where
  enter : Located (atLaunch wave) enterNames (atomsOf env 0 0) env enter
  again₁ : ∀ pass, Located (head₁Table wave) [] (atomsOf env pass 0) (again₁.1.iterate (head₁ env) pass) again₁
  exit₁ : Located (head₁Table wave) [] (atomsOf env (passesOf₁ env) 0) (last₁ env) exit₁
  between : Located (middleTable wave) betweenNames (atomsOf env (passesOf₁ env) 0) (middle env) between
  again₂ : ∀ pass, Located (head₂Table wave) [] (atomsOf env (passesOf₁ env) pass) (again₂.1.iterate (head₂ env) pass) again₂
  exit₂ : Located (head₂Table wave) [] (atomsOf env (passesOf₁ env) (trips (head₂ env) 28 13)) (last₂ env) exit₂
  leave : Located (finalTable wave) [] (atomsOf env (passesOf₁ env) (trips (head₂ env) 28 13)) (final env) leave

theorem main_located (entering : Entering wave env) : MainLocated wave env where
  enter := (enter_part entering).1
  again₁ pass := (passes₁ entering pass).2
  exit₁ := (exit₁_part entering _).1
  between := (between_part entering).1
  again₂ pass := (passes₂ entering (head := head₂ env) (middle_global env) (between_part entering).2 pass).2
  exit₂ := (finish entering (head := head₂ env) (middle_global env) (between_part entering).2 _).1
  leave := (finish entering (head := head₂ env) (middle_global env) (between_part entering).2 _).2

/-! ### The other ways -/

theorem keysOnly_located (entering : Entering wave env) :
    Located (middleTable wave) [] (atomsOf env (passesOf₁ env) 0) (middle env) keysOnly := by
  have leads : ∀ wave : Fin 4, Heads.leads (middleTable wave) [] setting keysOnly [] = true :=
    four keysOnlyLeads_0 keysOnlyLeads_1 keysOnlyLeads_2 keysOnlyLeads_3
  have hold := middle_part entering
  exact (run_located (leads wave) (Timeline.run_formed keysOnly_ran).1 entering (middle_global env) hold
    (base_of (middle_keeps wave) hold (by decide) (by decide)) (fun _ _ none => nomatch none)).1

private theorem head_name {run : SymPoint × List Event} (wf : run.1.regs.graph.Wf)
    (term : run.1.regs.graph.term 40 31 = headTerm) : ∀ id atom, headName.lookup id = some atom →
    ∀ lane, run.1.regs.graph.value env id lane = atomsOf env 0 0 atom := by
  intro id atom found lane
  obtain ⟨front, back, whole, -⟩ := List.lookup_eq_some_iff.mp found
  have member : (id, atom) ∈ headName := by rw [whole]; simp
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp member)
  rw [Graph.value_eq env wf term]
  exact head_value

theorem idle_located (entering : Entering wave env) : Located (atLaunch wave) [] (atomsOf env 0 0) env idle := by
  have leads : ∀ wave : Fin 4, Heads.leads (atLaunch wave) [] setting idle [] = true :=
    four idleLeads_0 idleLeads_1 idleLeads_2 idleLeads_3
  exact (run_located (leads wave) (Timeline.run_formed idle_ran).1 entering rfl (launch_hold entering) ⟨rfl, rfl⟩
    (fun _ _ none => nomatch none)).1

theorem noQueries_located (entering : Entering wave env) : Located (atLaunch wave) headName (atomsOf env 0 0) env noQueries := by
  have leads : ∀ wave : Fin 4, Heads.leads (atLaunch wave) headName setting noQueries [] = true :=
    four noQueriesLeads_0 noQueriesLeads_1 noQueriesLeads_2 noQueriesLeads_3
  have wf := (Timeline.run_formed noQueries_ran).1
  exact (run_located (leads wave) wf entering rfl (launch_hold entering) ⟨rfl, rfl⟩ (head_name wf noQueries_head)).1

theorem noKeys_located (entering : Entering wave env) : Located (atLaunch wave) headName (atomsOf env 0 0) env noKeys := by
  have leads : ∀ wave : Fin 4, Heads.leads (atLaunch wave) headName setting noKeys [] = true :=
    four noKeysLeads_0 noKeysLeads_1 noKeysLeads_2 noKeysLeads_3
  have wf := (Timeline.run_formed noKeys_ran).1
  exact (run_located (leads wave) wf entering rfl (launch_hold entering) ⟨rfl, rfl⟩ (head_name wf noKeys_head)).1

/-- Every access of a wave that has a block of queries and none of keys. -/
structure QueriesLocated (wave : Fin 4) (env : Env) : Prop where
  enter : Located (atLaunch wave) queriesNames (atomsOf env 0 0) env queriesOnly
  again₂ : ∀ pass, Located (head₂Table wave) [] (atomsOf env 0 pass) (again₂.1.iterate (queriesHead env) pass) again₂
  exit₂ : Located (head₂Table wave) [] (atomsOf env 0 (trips (queriesHead env) 28 13)) (queriesLast env) exit₂
  leave : Located (finalTable wave) [] (atomsOf env 0 (trips (queriesHead env) 28 13)) (queriesFinal env) leave

private theorem queries_part (entering : Entering wave env) :
    Located (atLaunch wave) queriesNames (atomsOf env 0 0) env queriesOnly ∧
      (head₂Table wave).Hold (atomsOf env 0 0) (queriesHead env) := by
  have wf := (Timeline.run_formed queriesOnly_ran).1
  have leads : ∀ wave : Fin 4, Heads.leads (atLaunch wave) queriesNames setting queriesOnly
      [(head₂Table wave, fun x => some (x.initial 241))] = true :=
    four queriesOnlyLeads_0 queriesOnlyLeads_1 queriesOnlyLeads_2 queriesOnlyLeads_3
  obtain ⟨located, next⟩ := run_located (leads wave) wf entering rfl (launch_hold entering) ⟨rfl, rfl⟩ (by
    intro id atom found lane
    obtain ⟨front, back, whole, -⟩ := List.lookup_eq_some_iff.mp found
    have member : (id, atom) ∈ queriesNames := by rw [whole]; simp
    simp only [queriesNames, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at member
    rcases member with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [Graph.value_eq env wf queriesOnly_head]; exact head_value
    · rw [Graph.value_eq env wf queriesOnly_blocks]; exact blocks_value (argument_value 208))
  exact ⟨located, next _ (List.mem_singleton_self _) _ fun _ _ _ packed same stands => initial_second packed same stands⟩

theorem queries_located (entering : Entering wave env) : QueriesLocated wave env := by
  obtain ⟨located, hold⟩ := queries_part entering
  exact ⟨located, fun pass => (passes₂ entering (head := queriesHead env) rfl hold pass).2, (finish entering (head := queriesHead env) rfl hold _).1,
    (finish entering (head := queriesHead env) rfl hold _).2⟩

/-! ### Registers that decide branches -/

/-- The position of the block of the workgroup, after the first loop. -/
theorem middle_first : ∀ wave, (middleTable wave).sgprs.lookup 33 = some (Wide.same ⟨0, [(17, 64)]⟩) :=
  four (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem middle_registers (entering : Entering wave env) : (middle env).regs.sgpr 33 = 64 * env.regs.sgpr 17 ∧
    (middle env).regs.sgpr 70 = argument env 204 ∧ (middle env).regs.sgpr 71 = argument env 208 := by
  have hold := middle_part entering
  refine ⟨?_, (keeps_value (middle_keeps wave) hold (70, 179) (by decide)).trans (atomsOf_argument env _ 0 (word := 51) (by decide)),
    (keeps_value (middle_keeps wave) hold (71, 180) (by decide)).trans (atomsOf_argument env _ 0 (word := 52) (by decide))⟩
  have same := (hold.sgpr _ _ (middle_first wave)).unique (same_stands _)
  rw [show (middle env).regs.sgpr 33 = _ from congrFun same 0]
  simp [Affine.value, atomsOf_scalar env (passesOf₁ env) 0 (atom := 17) (by decide)]

theorem passes_first (entering : Entering wave env) : passesOf₁ env = (blocksOf (argument env 204) - 1).toNat := by
  have hold := (enter_part entering).2
  unfold passesOf₁ trips
  rw [keeps_value (head₁_keeps wave) hold (91, 240) (by decide), keeps_value (head₁_keeps wave) hold (9, 243) (by decide),
    atomsOf_first]
  show (blocksOf (argument env 204) - 0#32 - 1).toNat = _
  rw [BitVec.sub_zero]

theorem passes_second (entering : Entering wave env) :
    trips (head₂ env) 28 13 = (blocksOf (argument env 208) - 1).toNat := by
  have hold := (between_part entering).2
  unfold trips
  rw [keeps_value (head₂_keeps wave) hold (28, 241) (by decide), keeps_value (head₂_keeps wave) hold (13, 244) (by decide),
    atomsOf_second]
  show (blocksOf (argument env 208) - 0#32 - 1).toNat = _
  rw [BitVec.sub_zero]

theorem passes_queries (entering : Entering wave env) :
    trips (queriesHead env) 28 13 = (blocksOf (argument env 208) - 1).toNat := by
  have hold := (queries_part entering).2
  unfold trips
  rw [keeps_value (head₂_keeps wave) hold (28, 241) (by decide), keeps_value (head₂_keeps wave) hold (13, 244) (by decide),
    atomsOf_second]
  show (blocksOf (argument env 208) - 0#32 - 1).toNat = _
  rw [BitVec.sub_zero]

end AMDGPU.Symbolic.Replay.Loops950
