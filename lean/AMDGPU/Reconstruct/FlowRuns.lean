import AMDGPU.Reconstruct.TwinRuns

/-!
What a program with loops stores to LDS in an interval depends on LDS only up to that interval. Each run between loop
heads is checked once, and the argument follows the runs for any number of passes.
-/

namespace AMDGPU.Symbolic

/-! ### Checks of one run -/

/-- The first node that reads LDS after `interval`, or the number of nodes. -/
def Graph.settledSize (G : Graph) (interval : Nat) : Nat :=
  ((List.range G.size).find? fun id => !(G.get id).all fun node => node.op.settledBy interval).getD G.size

/-- For every interval of a run, the number of nodes that are settled by it. -/
def boundsOf (run : SymPoint × List Event) : List Nat :=
  (List.range (run.1.interval + 1)).map run.1.regs.graph.settledSize

/-- The run uses nothing before it is loaded, and its registers at the end depend on no later interval. -/
def causal (bounds : List Nat) (run : SymPoint × List Event) : Bool :=
  timely run.1.regs.graph bounds run.2 && (run.1.regs.graph.settledBy run.1.interval run.1.regs.graph.size &&
    run.1.regs.scc.all (·.blt run.1.regs.graph.size))

/-- Registers hold nodes of the graph. -/
def SymPoint.Bound (last : SymPoint) : Prop := ∀ index id,
  last.regs.sgpr.get index = some id ∨ last.regs.vgpr.get index = some id → id < last.regs.graph.size

/-! ### Two environments -/

/-- The environment with intervals counted from its start. -/
def Env.rebase (env : Env) : Env := { env with start := 0, lds := fun k => env.lds (env.start + k) }

theorem Op.eval_rebase (env : Env) (op : Op) (args : List LaneWord) : op.eval env.rebase args = op.eval env args := by
  cases op with
  | readLds | readTransposed | readBytes =>
    rcases args with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> simp only [Op.eval, Env.rebase, Nat.zero_add]
  | _ => rcases args with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩ <;> rfl

theorem Graph.value_rebase {G : Graph} (wf : G.Wf) (env : Env) (id : Id) : G.value env.rebase id = G.value env id := by
  induction id using Nat.strongRecOn with
  | ind id ih =>
    cases found : G.get id with
    | none => rw [Graph.value, Graph.value, found]
    | some node =>
      rw [value_of_get _ wf found, value_of_get env wf found, Op.eval_rebase]
      congr 1
      exact List.map_congr_left fun arg member => ih arg (wf id node found arg member)

/-- Two waves that have run alike so far, with the same LDS up to interval `last`. -/
structure Env.Same (last : Nat) (env env' : Env) : Prop where
  start : env.start = env'.start
  regs : env.regs = env'.regs
  param : env.param = env'.param
  laneParam : env.laneParam = env'.laneParam
  global : env.global = env'.global
  lds : ∀ k ≤ last, env.lds k = env'.lds k

/-- Both waves have passed interval `last`, or they have run alike so far. -/
def Env.Close (last : Nat) (env env' : Env) : Prop :=
  (last < env.start ∧ last < env'.start) ∨ (env.start ≤ last ∧ env.Same last env')

variable {last : Nat} {env env' : Env} {run : SymPoint × List Event} {bounds : List Nat}

theorem Env.Same.value (same : env.Same last env') {G : Graph} (wf : G.Wf) {interval size : Nat}
    (within : env.start + interval ≤ last) (settled : G.settledBy interval size = true) {id : Id} (lt : id < size) :
    G.value env id = G.value env' id := by
  rw [← G.value_rebase wf env, ← G.value_rebase wf env']
  refine Graph.value_settled (interval := interval) ?_ wf settled id lt
  exact { regs := same.regs, param := same.param, laneParam := same.laneParam, global := same.global, start := ⟨rfl, rfl⟩
          lds := fun k le => by
            show env.lds (env.start + k) = env'.lds (env'.start + k)
            rw [← same.start]
            exact same.lds _ (by omega) }

theorem Env.Close.after (close : env.Close last env') (wf : run.1.regs.graph.Wf) (bound : run.1.Bound)
    (checked : causal bounds run = true) : (run.1.after env).Close last (run.1.after env') := by
  rcases close with ⟨early, early'⟩ | ⟨le, same⟩
  · exact .inl ⟨Nat.lt_of_lt_of_le early (Nat.le_add_right _ _), Nat.lt_of_lt_of_le early' (Nat.le_add_right _ _)⟩
  by_cases within : env.start + run.1.interval ≤ last
  · refine .inr ⟨within, { same with start := congrArg (· + run.1.interval) same.start, regs := ?_ }⟩
    unfold causal at checked
    rw [Bool.and_eq_true, Bool.and_eq_true] at checked
    have equal {id : Id} (lt : id < run.1.regs.graph.size) := same.value wf within checked.2.1 lt
    have scalars : (run.1.regs.values env).sgpr = (run.1.regs.values env').sgpr := by
      funext index
      simp only [SymRegs.values]
      split
      · rename_i id found
        exact congrFun (equal (bound index id (.inl found))) 0
      · rw [same.regs]
    have vectors : (run.1.regs.values env).vgpr = (run.1.regs.values env').vgpr := by
      funext index
      simp only [SymRegs.values]
      split
      · rename_i id found
        rw [equal (bound index id (.inr found))]
      · rw [same.regs]
    have flag : (run.1.regs.values env).scc = (run.1.regs.values env').scc := by
      simp only [SymRegs.values]
      split
      · rename_i id found
        have lt := checked.2.2
        rw [found] at lt
        rw [equal (Nat.blt_eq.mp lt)]
      · rw [same.regs]
    show run.1.regs.values env = run.1.regs.values env'
    rw [Regs.mk.injEq]
    exact ⟨scalars, vectors, flag⟩
  · refine .inl ⟨?_, ?_⟩
    · show last < env.start + run.1.interval
      omega
    · show last < env'.start + run.1.interval
      rw [← same.start]
      omega

/-! ### Stores of an interval -/

theorem ldsStoresIn_flatMap {α : Type} (list : List α) (ops : α → List (Nat × Pending)) (interval : Nat) :
    ldsStoresIn (list.flatMap ops) interval = list.flatMap fun x => ldsStoresIn (ops x) interval :=
  List.flatMap_assoc

private theorem flatMap_filterMap {α β γ : Type} (f : α → Option β) (g : β → List γ) (list : List α) :
    (list.filterMap f).flatMap g = list.flatMap fun x => ((f x).map g).getD [] := by
  induction list with
  | nil => rfl
  | cons x rest ih => cases found : f x <;> simp [List.filterMap_cons, found, ih]

theorem Env.Close.stores (close : env.Close last env') (wf : run.1.regs.graph.Wf) (checked : causal bounds run = true) :
    ldsStoresIn (operations env run.1.regs.graph run.2) last = ldsStoresIn (operations env' run.1.regs.graph run.2) last := by
  unfold causal at checked
  rw [Bool.and_eq_true] at checked
  have time := checked.1
  have early {env : Env} (early : last < env.start) :
      ldsStoresIn (operations env run.1.regs.graph run.2) last = [] := by
    refine List.flatMap_eq_nil_iff.mpr fun entry member => ?_
    obtain ⟨interval, op, -, rfl⟩ := (mem_operations time).mp member
    exact ite_eq_right (show ¬env.start + interval = last by omega)
  rcases close with ⟨before, before'⟩ | ⟨le, same⟩
  · rw [early before, early before']
  unfold operations ldsStoresIn
  rw [flatMap_filterMap, flatMap_filterMap]
  refine List.flatMap_congr fun event member => ?_
  have plain := timely_plain time event member
  cases event with
  | access interval op =>
    simp only [Option.map_some, Option.getD_some]
    rw [← same.start]
    split
    · rename_i now
      obtain ⟨-, size, settled, small⟩ := timely_access time member
      rw [SymOp.denote_env fun id used => same.value wf (Nat.le_of_eq now) settled (small id used)]
    · rfl
  | update => exact plain.elim
  | readback => exact plain.elim
  | unwaited | check | decided => rfl

/-! ### Loops -/

theorem Env.Close.iterate (close : env.Close last env') (wf : run.1.regs.graph.Wf) (bound : run.1.Bound)
    (checked : causal bounds run = true) : ∀ pass, (run.1.iterate env pass).Close last (run.1.iterate env' pass)
  | 0 => close
  | pass + 1 => (close.iterate wf bound checked pass).after wf bound checked

theorem iterate_start (point : SymPoint) (env : Env) : ∀ pass,
    (point.iterate env pass).start = env.start + pass * point.interval
  | 0 => by rw [Nat.zero_mul]; rfl
  | pass + 1 => by
    show (point.iterate env pass).start + point.interval = _
    rw [iterate_start point env pass, Nat.succ_mul, Nat.add_assoc]

/-- The numbers of passes may only differ when both loops start after interval `last`. -/
theorem Env.Close.loop (close : env.Close last env') (wf : run.1.regs.graph.Wf) (bound : run.1.Bound)
    (checked : causal bounds run = true) (trips : Env → Nat)
    (depends : ∀ a b : Env, a.regs = b.regs → trips a = trips b) :
    (run.1.iterate env (trips env)).Close last (run.1.iterate env' (trips env')) ∧
      ldsStoresIn ((List.range (trips env)).flatMap fun pass =>
        operations (run.1.iterate env pass) run.1.regs.graph run.2) last =
      ldsStoresIn ((List.range (trips env')).flatMap fun pass =>
        operations (run.1.iterate env' pass) run.1.regs.graph run.2) last := by
  have all := close.iterate wf bound checked
  rcases close with ⟨before, before'⟩ | ⟨le, same⟩
  · refine ⟨.inl ?_, ?_⟩
    · rw [iterate_start, iterate_start]
      omega
    · have none {env : Env} (before : last < env.start) (count : Nat) :
          ldsStoresIn ((List.range count).flatMap fun pass =>
            operations (run.1.iterate env pass) run.1.regs.graph run.2) last = [] := by
        rw [ldsStoresIn_flatMap]
        refine List.flatMap_eq_nil_iff.mpr fun pass _ => List.flatMap_eq_nil_iff.mpr fun entry member => ?_
        unfold causal at checked
        rw [Bool.and_eq_true] at checked
        obtain ⟨interval, op, -, rfl⟩ := (mem_operations checked.1).mp member
        refine ite_eq_right (show ¬(run.1.iterate env pass).start + interval = last from ?_)
        rw [iterate_start]
        omega
      rw [none before, none before']
  · rw [depends env env' same.regs, ldsStoresIn_flatMap, ldsStoresIn_flatMap]
    exact ⟨all _, List.flatMap_congr fun pass _ => (all pass).stores wf checked⟩

/-! ### Memory of the program end -/

/-- Environments that only differ in the memory of the program end. -/
def Env.Alike (env env' : Env) : Prop := ∀ last, env.Same last env'

section

variable (alike : env.Alike env') (wf : run.1.regs.graph.Wf) (bound : run.1.Bound) (checked : causal bounds run = true)

include alike wf checked

include bound in
theorem Env.Alike.after : (run.1.after env).Alike (run.1.after env') := by
  intro last
  have close := Env.Close.after (last := last + env.start + run.1.interval) (.inr ⟨by omega, alike _⟩) wf bound checked
  rcases close with ⟨early, -⟩ | ⟨-, same⟩
  · exact absurd early (by show ¬_ < env.start + run.1.interval; omega)
  · exact { same with lds := fun k le => same.lds k (by omega) }

theorem Env.Alike.operations :
    Symbolic.operations env run.1.regs.graph run.2 = Symbolic.operations env' run.1.regs.graph run.2 := by
  unfold causal at checked
  rw [Bool.and_eq_true] at checked
  refine List.filterMap_congr fun event member => ?_
  have plain := timely_plain checked.1 event member
  cases event with
  | access interval op =>
    obtain ⟨-, size, settled, small⟩ := timely_access checked.1 member
    have same := alike (env.start + interval)
    dsimp only
    rw [SymOp.denote_env fun id used => same.value wf (le_refl _) settled (small id used), same.start]
  | update => exact plain.elim
  | readback => exact plain.elim
  | unwaited | check | decided => rfl

include bound in
theorem Env.Alike.iterate : ∀ pass, (run.1.iterate env pass).Alike (run.1.iterate env' pass)
  | 0 => alike
  | pass + 1 => (Env.Alike.iterate pass).after wf bound checked

include bound in
theorem Env.Alike.loop (trips : Env → Nat) (depends : ∀ a b : Env, a.regs = b.regs → trips a = trips b) :
    (run.1.iterate env (trips env)).Alike (run.1.iterate env' (trips env')) ∧
      ((List.range (trips env)).flatMap fun pass => Symbolic.operations (run.1.iterate env pass) run.1.regs.graph run.2) =
        (List.range (trips env')).flatMap fun pass =>
          Symbolic.operations (run.1.iterate env' pass) run.1.regs.graph run.2 := by
  have all := alike.iterate wf bound checked
  rw [depends env env' (alike 0).regs]
  exact ⟨all _, List.flatMap_congr fun pass _ => (all pass).operations wf checked⟩

end

theorem close_launch (global : Memory) (regs : Regs) {lds lds' : Nat → Memory} (same : ∀ k ≤ last, lds k = lds' k) :
    (waveEnv global regs lds).Close last (waveEnv global regs lds') :=
  .inr ⟨Nat.zero_le _, ⟨rfl, rfl, rfl, rfl, rfl, same⟩⟩

end AMDGPU.Symbolic
