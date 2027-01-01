import AMDGPU.Reconstruct.BarrierPlan
import AMDGPU.Reconstruct.Certified
import AMDGPU.Reconstruct.FlowGridSpec
import AMDGPU.Reconstruct.Outcome
import AMDGPU.Reconstruct.Walk
import AMDGPU.Symbolic.MetaTheory.Wide

/-! The grid of a program with loops and branches between its runs. -/

namespace AMDGPU.Timeline

open Symbolic Footprint

variable {Group : Type} {waves nodes : Nat}

/-! ### Two contents of LDS -/

/-- The environments differ only in LDS after interval `last` and in the final memory. -/
structure Alike (last : Nat) (env env' : Env) : Prop where
  regs : env.regs = env'.regs
  param : env.param = env'.param
  laneParam : env.laneParam = env'.laneParam
  global : env.global = env'.global
  start : env.start = env'.start
  lds : ∀ interval ≤ last, env.lds interval = env'.lds interval

/-- The same environment with the intervals counted from its start. -/
def counted (env : Env) : Env := { env with start := 0, lds := fun interval => env.lds (env.start + interval) }

theorem eval_counted (env : Env) (op : Op) (args : List LaneWord) : op.eval env args = op.eval (counted env) args := by
  obtain ⟨regs, param, laneParam, global, final, memory, first⟩ := env
  dsimp only [counted]
  cases op with
  | readGlobal => rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> rfl
  | readBuffer => rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, rest⟩⟩⟩⟩⟩ <;> rfl
  | readLds | readTransposed | readBytes =>
    rcases args with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · rfl
    · simp only [Op.eval, Nat.zero_add]
    · rfl
  | lanes | mfma | matrix => rfl
  | _ => rcases args with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩ <;> simp only [Op.eval]

theorem value_counted {G : Graph} (wf : G.Wf) (env : Env) (id : Id) : G.value env id = G.value (counted env) id := by
  induction id using Nat.strong_induction_on with
  | _ id ih =>
    cases get : G.get id with
    | none => rw [Graph.value, Graph.value, get]
    | some node =>
      rw [Graph.value_of_get env wf get, Graph.value_of_get _ wf get, eval_counted]
      exact congrArg _ (List.map_congr_left fun arg member => ih arg (wf id node get arg member))

theorem Alike.counted {last : Nat} {env env' : Env} (h : Alike last env env') {count : Nat}
    (small : env.start + count ≤ last + 1) : Agree count (counted env) (counted env') where
  regs := h.regs
  param := h.param
  laneParam := h.laneParam
  global := h.global
  start := rfl
  start' := rfl
  lds interval less := by
    show env.lds (env.start + interval) = env'.lds (env'.start + interval)
    rw [← h.start]; exact h.lds _ (by omega)

theorem value_alike {G : Graph} (wf : G.Wf) {id : Id} (inside : id < G.size) {last count : Nat} {env env' : Env}
    (alike : Alike last env env') (found : value? (depends G) id = some count) (small : env.start + count ≤ last + 1) :
    G.value env id = G.value env' id := by
  rw [value_counted wf env, value_counted wf env']
  exact depends_agree wf inside found (alike.counted small)

/-- What `prompt` says of the graph. -/
structure Settled (last : SymPoint) : Prop where
  values : ∀ id < last.regs.graph.size, ∃ count, value? (depends last.regs.graph) id = some count ∧ count ≤ last.interval + 1
  scc : ∀ id, last.regs.scc = some id → id < last.regs.graph.size

/-- The operands of each operation are settled in its interval. -/
def Timely (G : Graph) (events : List Event) : Prop := ∀ entry ∈ terms events, ∀ id ∈ entry.2.ids,
  id < G.size ∧ ∃ count, value? (depends G) id = some count ∧ count ≤ entry.1 + 1

theorem any_ble {value : Option Nat} {bound : Nat} (h : value.any (·.ble bound) = true) :
    ∃ count, value = some count ∧ count ≤ bound := by
  cases value with
  | none => cases h
  | some count => exact ⟨count, rfl, Nat.le_of_ble_eq_true h⟩

theorem after_alike {last : SymPoint} (wf : last.regs.graph.Wf)
    (within : ∀ index id, last.regs.sgpr.get index = some id ∨ last.regs.vgpr.get index = some id → id < last.regs.graph.size)
    (settled : Settled last) {bound : Nat} {env env' : Env} (alike : Alike bound env env')
    (small : env.start + last.interval ≤ bound) : Alike bound (last.after env) (last.after env') := by
  have same (id : Id) (inside : id < last.regs.graph.size) : last.regs.graph.value env id = last.regs.graph.value env' id := by
    obtain ⟨count, found, le⟩ := settled.values id inside
    exact value_alike wf inside alike found (by omega)
  have sgpr : (last.regs.values env).sgpr = (last.regs.values env').sgpr := by
    funext index
    dsimp only [SymRegs.values]
    cases here : last.regs.sgpr.get index with
    | none => exact congrArg (fun regs => regs.sgpr index) alike.regs
    | some id => exact congrFun (same id (within index id (.inl here))) 0
  have vgpr : (last.regs.values env).vgpr = (last.regs.values env').vgpr := by
    funext index
    dsimp only [SymRegs.values]
    cases here : last.regs.vgpr.get index with
    | none => exact congrArg (fun regs => regs.vgpr index) alike.regs
    | some id => exact congrArg Vector.ofFn (same id (within index id (.inr here)))
  have scc : (last.regs.values env).scc = (last.regs.values env').scc := by
    dsimp only [SymRegs.values]
    cases here : last.regs.scc with
    | none => exact congrArg Regs.scc alike.regs
    | some id => exact congrArg (· != 0) (congrFun (same id (settled.scc id here)) 0)
  have regs : last.regs.values env = last.regs.values env' := by
    cases one : last.regs.values env
    cases other : last.regs.values env'
    rw [one, other] at sgpr vgpr scc
    cases sgpr; cases vgpr; cases scc; rfl
  exact { regs, param := alike.param, laneParam := alike.laneParam, global := alike.global
          start := congrArg (· + last.interval) alike.start, lds := alike.lds }

theorem eval_nil {env env' : Env} (alike : Alike 0 env env') (op : Op) : op.eval env [] = op.eval env' [] := by
  obtain ⟨regs, param, laneParam, global, start, -⟩ := alike
  obtain ⟨regs, param, laneParam, global, final, memory, first⟩ := env
  obtain ⟨regs', param', laneParam', global', final', memory', first'⟩ := env'
  dsimp only at *
  subst regs param laneParam global start
  cases op <;> first | rfl | simp only [Op.eval]

theorem facts_alike {env env' : Env} (alike : Alike 0 env env') {facts : Facts} (holds : facts.Holds env) :
    facts.Holds env' :=
  ⟨fun entry member => eval_nil alike entry.1 ▸ holds.registers entry member,
    fun entry member => alike.regs ▸ holds.lanes entry member⟩

/-! ### Operations on a path -/

/-- The operations of a path, for any list of events for each run. -/
def onPath (events : Fin nodes → List Event) (node : Fin nodes → Node waves) : List (Fin nodes) → Env → List (Nat × Pending)
  | [], _ => []
  | first :: rest, env => operations env (node first).1.last.regs.graph (events first) ++
      onPath events node rest ((node first).1.last.after env)

theorem issued_path (node : Fin nodes → Node waves) (path : List (Fin nodes)) (env : Env) :
    issuedOn node path env = onPath (fun n => (node n).1.events) node path env := by
  induction path generalizing env with
  | nil => rfl
  | cons first rest ih => exact congrArg _ (ih _)

theorem live_path (node : Fin nodes → Node waves) (path : List (Fin nodes)) (env : Env) :
    liveOn node path env = onPath (fun n => crossed (node n).1.events) node path env := by
  induction path generalizing env with
  | nil => rfl
  | cons first rest ih => exact congrArg _ (ih _)

theorem through_start (node : Fin nodes → Node waves) (path : List (Fin nodes)) (env : Env) :
    (through node path env).start = env.start + length (fun n => (node n).piece) path := by
  induction path generalizing env with
  | nil => rfl
  | cons first rest ih =>
    rw [through, ih]
    show env.start + _ + _ = env.start + ((node first).1.last.interval + _)
    exact Nat.add_assoc ..

theorem mem_path {events : Fin nodes → List Event} {node : Fin nodes → Node waves} {path : List (Fin nodes)} {env : Env}
    {entry : Nat × Pending} : entry ∈ onPath events node path env ↔
      ∃ n now, Visits node path env n now ∧ entry ∈ operations now (node n).1.last.regs.graph (events n) := by
  induction path generalizing env with
  | nil => exact ⟨nofun, fun ⟨_, _, ⟨before, after, eq, _⟩, _⟩ => by simp at eq⟩
  | cons first rest ih =>
    rw [onPath, List.mem_append, ih]
    constructor
    · rintro (here | ⟨n, now, ⟨before, after, rfl, rfl⟩, here⟩)
      · exact ⟨first, env, ⟨[], rest, rfl, rfl⟩, here⟩
      · exact ⟨n, _, ⟨first :: before, after, rfl, rfl⟩, here⟩
    · rintro ⟨n, now, ⟨before, after, eq, rfl⟩, here⟩
      cases before with
      | nil => cases eq; exact .inl here
      | cons head before => cases eq; exact .inr ⟨n, _, ⟨before, after, rfl, rfl⟩, here⟩

theorem entry_late {env : Env} {G : Graph} {events : List Event} {entry : Nat × Pending}
    (member : entry ∈ operations env G events) : env.start ≤ entry.1 := by
  rw [operations_terms] at member
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp member
  exact Nat.le_add_right ..

theorem path_late {events : Fin nodes → List Event} {node : Fin nodes → Node waves} {path : List (Fin nodes)} {env : Env}
    {entry : Nat × Pending} (member : entry ∈ onPath events node path env) : env.start ≤ entry.1 := by
  obtain ⟨n, now, ⟨before, after, rfl, rfl⟩, here⟩ := mem_path.mp member
  have := entry_late here
  rw [through_start] at this
  omega

structure Sane (node : Fin nodes → Node waves) : Prop where
  wf : ∀ n, (node n).1.last.regs.graph.Wf
  within : ∀ n index id, (node n).1.last.regs.sgpr.get index = some id ∨ (node n).1.last.regs.vgpr.get index = some id →
    id < (node n).1.last.regs.graph.size
  bounded : ∀ n, Bounded (node n).1.last.regs.graph (node n).1.events
  prompt : ∀ n, (node n).1.prompt = true

section Prompt

variable {stretch : Stretch waves} (prompt : stretch.prompt = true)

include prompt

theorem prompt_settled : Settled stretch.last := by
  simp only [Stretch.prompt, Bool.and_eq_true, List.all_eq_true, List.mem_range] at prompt
  refine ⟨fun id inside => any_ble (prompt.1.1 id inside), fun id here => ?_⟩
  have := prompt.1.2
  rw [here] at this
  exact Nat.blt_eq.mp this

theorem prompt_event {event : Event} (member : event ∈ stretch.events) :
    (∃ interval op, event = .access interval op ∧ inTime (depends stretch.last.regs.graph) interval op = true) ∨
    (∃ required, event = .check required) ∨ (∃ condition taken, event = .decided condition taken) ∨
    ∃ pc interval ops, event = .unwaited pc interval false ops ∧ ∀ op ∈ ops,
      inTime (depends stretch.last.regs.graph) interval op = true ∧ heldAt stretch.events interval op = true := by
  simp only [Stretch.prompt, Bool.and_eq_true, List.all_eq_true] at prompt
  have here := prompt.2 event member
  cases event with
  | access interval op => exact .inl ⟨interval, op, rfl, here⟩
  | check required => exact .inr (.inl ⟨required, rfl⟩)
  | decided condition taken => exact .inr (.inr (.inl ⟨condition, taken, rfl⟩))
  | unwaited pc interval older ops =>
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at here
    obtain ⟨rfl, all⟩ := here
    exact .inr (.inr (.inr ⟨pc, interval, ops, rfl, all⟩))
  | update | readback => cases here

/-- Each listed operation with the interval of its issue. -/
theorem crossed_access {event : Event} (member : event ∈ crossed stretch.events) :
    (∃ interval op, event = .access interval op ∧ op.adds = false ∧
      ∀ id ∈ op.ids, ∃ count, value? (depends stretch.last.regs.graph) id = some count ∧ count ≤ interval + 1) ∨
    (∃ required, event = .check required) ∨ ∃ condition taken, event = .decided condition taken := by
  have plain {interval later : Nat} {op : SymOp} (le : interval ≤ later)
      (h : inTime (depends stretch.last.regs.graph) interval op = true) : op.adds = false ∧
      ∀ id ∈ op.ids, ∃ count, value? (depends stretch.last.regs.graph) id = some count ∧ count ≤ later + 1 := by
    simp only [inTime, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at h
    refine ⟨h.1, fun id used => ?_⟩
    obtain ⟨count, found, small⟩ := any_ble (h.2 id used)
    exact ⟨count, found, by omega⟩
  rcases mem_crossed.mp member with ⟨here, other⟩ | ⟨pc, interval, ops, op, here, inside, rfl⟩
  · rcases prompt_event prompt here with ⟨interval, op, rfl, h⟩ | h | h | ⟨pc, interval, ops, rfl, -⟩
    · exact .inl ⟨interval, op, rfl, plain (Nat.le_refl _) h⟩
    · exact .inr (.inl h)
    · exact .inr (.inr h)
    · exact (other _ _ _ rfl).elim
  · rcases prompt_event prompt here with ⟨_, _, eq, _⟩ | ⟨_, eq⟩ | ⟨_, _, eq⟩ | ⟨_, _, _, eq, all⟩ <;> cases eq
    exact .inl ⟨_, op, rfl, plain (Nat.le_succ _) (all op inside).1⟩

theorem timely_crossed (bounded : Bounded stretch.last.regs.graph stretch.events) :
    Timely stretch.last.regs.graph (crossed stretch.events) := by
  intro entry member id used
  obtain ⟨event, here, found⟩ := List.mem_filterMap.mp member
  rcases crossed_access prompt here with ⟨interval, op, rfl, -, all⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> cases found
  exact ⟨bounded_crossed bounded _ here id used, all id used⟩

/-- An operation that is listed in an interval in which it was not issued is also listed in the interval before. -/
theorem crossed_before {interval : Nat} {op : SymOp} (member : Event.access interval op ∈ crossed stretch.events) :
    Event.access interval op ∈ stretch.events ∨
      ∃ before, interval = before + 1 ∧ Event.access before op ∈ crossed stretch.events := by
  rcases mem_crossed.mp member with ⟨here, -⟩ | ⟨pc, before, ops, op', here, inside, eq⟩
  · exact .inl here
  cases eq
  refine .inr ⟨before, rfl, ?_⟩
  rcases prompt_event prompt here with ⟨_, _, eq, _⟩ | ⟨_, eq⟩ | ⟨_, _, eq⟩ | ⟨_, _, _, eq, all⟩ <;> cases eq
  obtain ⟨event, source, held⟩ := List.any_eq_true.mp (all op inside).2
  cases event with
  | access issued other =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at held
    obtain ⟨same, rfl⟩ := held
    obtain rfl := Nat.eq_of_beq_eq_true same
    exact mem_crossed.mpr (.inl ⟨source, by simp⟩)
  | unwaited pc' earlier older ops' =>
    simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at held
    obtain ⟨same, _, inside', rfl⟩ := held
    obtain rfl := Nat.eq_of_beq_eq_true same
    rcases prompt_event prompt source with ⟨_, _, eq, _⟩ | ⟨_, eq⟩ | ⟨_, _, eq⟩ | ⟨_, _, _, eq, -⟩ <;> cases eq
    exact mem_crossed.mpr (.inr ⟨_, _, _, _, source, inside', rfl⟩)
  | _ => cases held

theorem crossed_issued : ∀ {interval : Nat} {op : SymOp}, Event.access interval op ∈ crossed stretch.events →
    ∃ issued, Event.access issued op ∈ stretch.events
  | 0, op, member => by
    rcases crossed_before prompt member with here | ⟨_, eq, _⟩
    · exact ⟨_, here⟩
    · cases eq
  | interval + 1, op, member => by
    rcases crossed_before prompt member with here | ⟨_, eq, before⟩
    · exact ⟨_, here⟩
    · cases eq; exact crossed_issued before

end Prompt

theorem operations_filter {G : Graph} (wf : G.Wf) {events : List Event} (timely : Timely G events) {interval : Nat}
    {env env' : Env} (start : env.start = env'.start) (alike : env.start ≤ interval → Alike interval env env') :
    (operations env G events).filter (fun entry => entry.1 == interval) =
      (operations env' G events).filter fun entry => entry.1 == interval := by
  rw [operations_terms, operations_terms, List.filter_map, List.filter_map, ← start]
  refine List.map_congr_left fun entry member => ?_
  obtain ⟨inside, now⟩ := List.mem_filter.mp member
  have now : env.start + entry.1 = interval := by simpa using now
  refine Prod.ext rfl (denote_env fun id used => ?_)
  obtain ⟨bound, count, found, small⟩ := timely entry inside id used
  exact value_alike wf bound (alike (by omega)) found (by omega)

theorem path_filter {events : Fin nodes → List Event} {node : Fin nodes → Node waves} (sane : Sane node)
    (timely : ∀ n, Timely (node n).1.last.regs.graph (events n)) {interval : Nat} (path : List (Fin nodes)) {env env' : Env}
    (start : env.start = env'.start) (alike : env.start ≤ interval → Alike interval env env') :
    (onPath events node path env).filter (fun entry => entry.1 == interval) =
      (onPath events node path env').filter fun entry => entry.1 == interval := by
  induction path generalizing env env' with
  | nil => rfl
  | cons first rest ih =>
    rw [onPath, onPath, List.filter_append, List.filter_append,
      operations_filter (sane.wf first) (timely first) start alike]
    refine congrArg _ (ih (congrArg (· + _) start) fun small => ?_)
    have small : env.start + (node first).1.last.interval ≤ interval := small
    exact after_alike (sane.wf first) (sane.within first) (prompt_settled (sane.prompt first)) (alike (by omega)) small

theorem through_alike {node : Fin nodes → Node waves} (sane : Sane node) (path : List (Fin nodes)) {env env' : Env}
    (alike : ∀ last, Alike last env env') : ∀ last, Alike last (through node path env) (through node path env') := by
  induction path generalizing env env' with
  | nil => exact alike
  | cons first rest ih =>
    refine ih fun last => ?_
    have := after_alike (sane.wf first) (sane.within first) (prompt_settled (sane.prompt first))
      (alike (last + (env.start + (node first).1.last.interval))) (Nat.le_add_left ..)
    exact ⟨this.regs, this.param, this.laneParam, this.global, this.start, fun interval le => this.lds interval (by omega)⟩

theorem path_member {events : Fin nodes → List Event} {node : Fin nodes → Node waves} (sane : Sane node)
    (timely : ∀ n, Timely (node n).1.last.regs.graph (events n)) {path : List (Fin nodes)} {env env' : Env}
    (alike : ∀ last, Alike last env env') {entry : Nat × Pending} (member : entry ∈ onPath events node path env) :
    entry ∈ onPath events node path env' := by
  have := path_filter sane timely (interval := entry.1) path (alike 0).start fun _ => alike _
  have kept : entry ∈ (onPath events node path env).filter fun other => other.1 == entry.1 :=
    List.mem_filter.mpr ⟨member, by simp⟩
  rw [this] at kept
  exact (List.mem_filter.mp kept).1

theorem Sane.timely {node : Fin nodes → Node waves} (sane : Sane node) (n : Fin nodes) :
    Timely (node n).1.last.regs.graph (crossed (node n).1.events) := timely_crossed (sane.prompt n) (sane.bounded n)

theorem Sane.issued {node : Fin nodes → Node waves} (sane : Sane node) (n : Fin nodes) :
    Timely (node n).1.last.regs.graph (node n).1.events := by
  intro entry member
  refine sane.timely n entry ?_
  obtain ⟨event, here, found⟩ := List.mem_filterMap.mp member
  refine List.mem_filterMap.mpr ⟨event, mem_crossed.mpr (.inl ⟨here, ?_⟩), found⟩
  rintro _ _ _ rfl
  cases found

/-! ### The contents of LDS -/

section Content

variable (start : Machine Group waves) (regs : Group → Fin waves → Regs) (node : Fin nodes → Node waves)
  (path : Group → Fin waves → List (Fin nodes))

open Classical in
noncomputable def liveIn : Issued Group waves := fun g i lds =>
  if Machine.Runs start g i then liveOn node (path g i) (waveEnv start.global (regs g i) lds) else []

theorem lds_stores (content : Group → Nat → Memory) (g : Group) (interval : Nat) :
    (pathStores start regs node path content).lds g interval = storesIn (liveIn start regs node path) g (content g) interval := by
  funext i
  dsimp only [pathStores, storesIn, liveIn]
  split <;> rfl

variable {start regs node path}

theorem live_causal (sane : Sane node) : (liveIn start regs node path).Causal := by
  intro g i lds lds' interval same
  dsimp only [liveIn]
  split
  · rw [live_path, live_path]
    exact path_filter sane sane.timely _ rfl fun _ => ⟨rfl, rfl, rfl, rfl, rfl, same⟩
  · rfl

theorem stores_causal (sane : Sane node) {g : Group} {interval : Nat} {lds lds' : Nat → Memory}
    (same : ∀ t ≤ interval, lds t = lds' t) :
    storesIn (liveIn start regs node path) g lds interval = storesIn (liveIn start regs node path) g lds' interval :=
  funext fun i => congrArg (List.flatMap _) (live_causal sane g i lds lds' interval same)

theorem content_expected : ContentExpected := by
  intro Group waves nodes start regs node path wf within bounded prompt
  have sane : Sane node := ⟨wf, within, bounded, prompt⟩
  refine ⟨content (liveIn start regs node path) start.lds, ?_, fun other fixed => ?_⟩
  · funext g t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [content_succ (live_causal sane)]
      refine congr (congrArg landed ?_) ih
      rw [lds_stores]; rfl
  · have all (g : Group) (t : Nat) : ∀ k ≤ t, other g k = content (liveIn start regs node path) start.lds g k := by
      induction t with
      | zero =>
        intro k le
        cases Nat.le_zero.mp le
        exact (congrFun (congrFun fixed g) 0).symm
      | succ t ih =>
        intro k le
        rcases Nat.lt_or_ge k (t + 1) with less | last
        · exact ih k (by omega)
        obtain rfl : k = t + 1 := by omega
        rw [content_succ (live_causal sane), ← ih t (Nat.le_refl _)]
        have step : other g (t + 1) = landed ((pathStores start regs node path other).lds g t) (other g t) :=
          (congrFun (congrFun fixed g) (t + 1)).symm.trans
            (congrArg (landed _) (congrFun (congrFun fixed g) t))
        rw [step, lds_stores]
        exact congrArg (landed · _) (stores_causal sane ih)
    exact funext fun g => funext fun t => all g t t (Nat.le_refl _)

end Content

/-! ### The runs of one wave -/

section Wave

variable {registers limit : Nat} {node : Fin nodes → Node waves} {next : Fin nodes → List (Fin nodes)}

theorem visits_facts (flow : Flow limit registers id node next) {wave : Fin waves} :
    ∀ {path : List (Fin nodes)} {env : Env}, Path next path → (∀ n ∈ path.head?, ((node n).1.facts wave).Holds env) →
      ∀ {n : Fin nodes} {now : Env}, Visits node path env n now → ((node n).1.facts wave).Holds now
  | [], _, _, _, _, _, ⟨before, after, eq, _⟩ => by simp at eq
  | first :: rest, env, chain, holds, n, now, ⟨before, after, eq, same⟩ => by
    cases before with
    | nil => cases eq; cases same; exact holds _ rfl
    | cons head before =>
      cases eq
      refine visits_facts flow (env := (node first).1.last.after env) (List.isChain_of_isChain_cons chain) (fun m member => ?_)
        ⟨before, after, rfl, same⟩
      have step : m ∈ next first := by
        revert member chain
        generalize before.append (n :: after) = others
        intro chain member
        cases others with
        | nil => cases member
        | cons second others =>
          cases member
          exact (List.isChain_cons_cons.mp chain).1
      have isHere := holds first rfl
      exact leads_holds (flow.wf first) (flow.within first) isHere (facts_correct (flow.wf first) isHere)
        (Bool.and_eq_true_iff.mp (flow.onward first m step wave)).1

attribute [local irreducible] Lanes.ones Lanes.full Lanes.ofWords in
theorem known_register {facts : Facts} {env : Env} (holds : facts.Holds env) {register : SReg} {word : Word}
    (member : (Op.sgpr register, word.toNat * Lanes.ones) ∈ facts.registers) : env.regs.sgpr register = word := by
  have packed : Lanes.ofWords (fun _ => env.regs.sgpr register) = word.toNat * Lanes.ones := holds.registers _ member
  have other : word.toNat * Lanes.ones = Lanes.ofWords fun _ => word := ofWords_uniform word.isLt fun _ => rfl
  exact congrFun (Symbolic.Wide.ofWords_inj (packed.trans other)) 0

/-- The lanes of one operation store equal bytes to one place. -/
theorem single_value (flow : Flow limit registers id node next) {wave : Fin waves} {n : Fin nodes} {now : Env}
    (holds : ((node n).1.facts wave).Holds now) {entry : Nat × Pending}
    (member : entry ∈ operations now (node n).1.last.regs.graph (crossed (node n).1.events)) :
    ∀ a ∈ entriesOf entry.2 .lds, ∀ b ∈ entriesOf entry.2 .lds, ∀ byte, At a byte → At b byte → byteOf a byte = byteOf b byte := by
  obtain ⟨lists, found, -⟩ := Option.map_eq_some_iff.mp (flow.view n wave)
  obtain ⟨matching, -, -⟩ := parts_correct (facts_correct (flow.wf n) holds) (bounded_crossed (flow.bounded n)) found
  obtain ⟨m, bound, rfl⟩ := List.mem_iff_getElem.mp member
  exact (matching.get bound (matching.length_eq ▸ bound)).single

variable {P : Plan Group waves} {program : Program} {access : Access} {g : Group} {i : Fin waves} {code : Code}
  {head : Fin nodes → Head}

theorem path_reaches (of : code.Of program) (linked : Linked code (fun n => (node n).1) next head) :
    ∀ {path : List (Fin nodes)} {env : Env}, path ≠ [] → Path next path → env.Matches P g →
      (∀ {n now}, Visits node path env n now → ∀ entry ∈ (head n).known, now.regs.sgpr entry.1 = entry.2) →
      (∀ {n now}, Visits node path env n now → ∀ event ∈ (node n).1.events,
        event.Holds P access g i now (node n).1.last.regs.graph) →
      ∃ first ∈ path.head?, ∃ last ∈ path.getLast?, ∃ env', Reaches P program access g i (head first).point env
        (issuedOn node path env) (node last).1.last env' ∧
        env'.start + (node last).1.last.interval = env.start + length (fun n => (node n).piece) path
  | [], _, filled, _, _, _, _ => (filled rfl).elim
  | [n], env, _, _, memory, _, events => by
    obtain ⟨_, _, _, _, ran⟩ := linked.ran n
    refine ⟨n, rfl, n, rfl, env, ?_, rfl⟩
    rw [issuedOn, issuedOn, List.append_nil]
    exact Reaches.of_run of memory ran (linked.active n) (events ⟨[], [], rfl, rfl⟩)
  | n :: m :: rest, env, _, chain, memory, known, events => by
    obtain ⟨_, _, _, _, ran⟩ := linked.ran n
    have later {k now} (visits : Visits node (m :: rest) ((node n).1.last.after env) k now) :
        Visits node (n :: m :: rest) env k now := by
      obtain ⟨before, after, eq, same⟩ := visits
      exact ⟨n :: before, after, by rw [eq]; rfl, same⟩
    obtain ⟨first, isFirst, last, isLast, env', reaches, ends⟩ := path_reaches of linked (env := (node n).1.last.after env)
      (List.cons_ne_nil _ _) (List.isChain_of_isChain_cons chain) (memory.after _) (fun v => known (later v))
      fun v => events (later v)
    cases isFirst
    refine ⟨n, rfl, last, by simpa using isLast, env', ?_, ?_⟩
    · refine (Reaches.segment of memory ran (linked.active n) (events ⟨[], m :: rest, rfl, rfl⟩)
        (linked.onward n m (List.isChain_cons_cons.mp chain).1) ?_).trans reaches
      rw [linked.registers m]
      exact launch_describes (env := (node n).1.last.after env) _ (known ⟨[n], rest, rfl, rfl⟩)
    · rw [ends]
      show env.start + _ + _ = env.start + ((node n).1.last.interval + _)
      exact Nat.add_assoc ..

end Wave

/-! ### The grid -/

theorem plain_late {env : Env} {G : Graph} {op : SymOp} (plain : op.adds = false) : (op.denote env G).isLate = false := by
  cases op <;> first | rfl | cases plain

theorem written_plain (env : Env) (G : Graph) {op : SymOp} (plain : op.adds = false) (space : Space) :
    (op.denote env G).written space = (op.denote env G).stores space := by
  cases op <;> first | rfl | cases plain

theorem reads_silent (env : Env) (G : Graph) {op : SymOp} (plain : op.adds = false) (space : Space) :
    (op.denote env G).reads = [] ∨ (op.denote env G).stores space = [] := by
  cases op with
  | store | nstore => exact .inl rfl
  | rmw => cases plain
  | _ => exact .inr rfl

theorem operation_mem {env : Env} {G : Graph} {events : List Event} {entry : Nat × Pending} :
    entry ∈ operations env G events ↔ ∃ term ∈ terms events, entry = (env.start + term.1, term.2.denote env G) := by
  rw [operations_terms]
  constructor
  · intro member
    obtain ⟨term, inside, eq⟩ := List.mem_map.mp member
    exact ⟨term, inside, eq.symm⟩
  · rintro ⟨term, inside, rfl⟩
    exact List.mem_map.mpr ⟨term, inside, rfl⟩

theorem check_congr {env env' : Env} {G : Graph} {required : Check}
    (same : ∀ id ∈ required.ids, G.value env id = G.value env' id) (holds : required.Holds env G) : required.Holds env' G := by
  cases required <;> simp only [Check.ids, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at same
  · simpa only [Check.Holds, same.1, same.2] using holds
  · simpa only [Check.Holds, laneMask, same.1, same.2] using holds
  · simpa only [Check.Holds, laneMask, same.1, same.2.1, same.2.2] using holds

theorem access_term {stretch : Stretch waves} (prompt : stretch.prompt = true) {term : Nat × SymOp}
    (member : term ∈ terms (crossed stretch.events)) :
    Event.access term.1 term.2 ∈ crossed stretch.events ∧ term.2.adds = false := by
  obtain ⟨event, here, found⟩ := List.mem_filterMap.mp member
  rcases crossed_access prompt here with ⟨interval, op, rfl, plain, -⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> cases found
  exact ⟨here, plain⟩

theorem term_access {events : List Event} {interval : Nat} {op : SymOp} (member : Event.access interval op ∈ events) :
    (interval, op) ∈ terms events := List.mem_filterMap.mpr ⟨_, member, rfl⟩

/-- What a wave has listed in an interval was issued then, or was also listed in the interval before. -/
theorem live_before {node : Fin nodes → Node waves} (sane : Sane node) {path : List (Fin nodes)} {env : Env}
    {entry : Nat × Pending} (member : entry ∈ liveOn node path env) : entry ∈ issuedOn node path env ∨
      ∃ before, entry.1 = before + 1 ∧ (before, entry.2) ∈ liveOn node path env := by
  rw [live_path] at member ⊢
  rw [issued_path]
  obtain ⟨n, now, visits, here⟩ := mem_path.mp member
  obtain ⟨term, inside, rfl⟩ := operation_mem.mp here
  rcases crossed_before (sane.prompt n) (access_term (sane.prompt n) inside).1 with issued | ⟨before, eq, earlier⟩
  · exact .inl (mem_path.mpr ⟨n, now, visits, operation_mem.mpr ⟨term, term_access issued, rfl⟩⟩)
  · refine .inr ⟨now.start + before, by dsimp only; rw [eq, Nat.add_assoc], ?_⟩
    exact mem_path.mpr ⟨n, now, visits, operation_mem.mpr ⟨(before, term.2), term_access earlier, rfl⟩⟩

theorem entry_touch {op : Pending} {space : Space} {entry : Stored} {byte : Nat} (member : entry ∈ entriesOf op space)
    (covers : At entry byte) : op.StoresAt space byte := storesAt_of_entry ⟨entry, member, covers⟩

section Listed

variable {start : Machine Group waves} {regs : Group → Fin waves → Regs} {node : Fin nodes → Node waves}
  {path : Group → Fin waves → List (Fin nodes)} {content : Group → Nat → Memory} {g : Group}

theorem lds_listed {i : Fin waves} {interval : Nat} {entry : Stored}
    (member : entry ∈ (pathStores start regs node path content).lds g interval i) : Machine.Runs start g i ∧
      ∃ op, (interval, op) ∈ liveOn node (path g i) (waveEnv start.global (regs g i) (content g)) ∧ entry ∈ entriesOf op .lds := by
  dsimp only [pathStores] at member
  split at member
  · rename_i runs
    obtain ⟨⟨t, op⟩, inside, stored⟩ := List.mem_flatMap.mp member
    obtain ⟨live, now⟩ := List.mem_filter.mp inside
    obtain rfl : t = interval := by simpa using now
    exact ⟨runs, op, live, stored⟩
  · cases member

theorem lds_lists {i : Fin waves} {interval : Nat} {op : Pending} {entry : Stored} (runs : Machine.Runs start g i)
    (member : (interval, op) ∈ liveOn node (path g i) (waveEnv start.global (regs g i) (content g)))
    (stored : entry ∈ entriesOf op .lds) : entry ∈ (pathStores start regs node path content).lds g interval i := by
  dsimp only [pathStores]
  rw [ite_eq_left runs]
  exact List.mem_flatMap.mpr ⟨_, List.mem_filter.mpr ⟨member, by simp⟩, stored⟩

/-- Two different operations of an interval do not meet. -/
theorem Clean.apart {limit : Nat} {runs : Fin waves → Prop} {live : Fin waves → List (Nat × Pending)}
    (clean : Clean limit runs live) {i j : Fin waves} (runsA : runs i) (runsB : runs j) {interval : Nat} {a b : Pending}
    (inA : (interval, a) ∈ live i) (inB : (interval, b) ∈ live j) (meets : Meet a b) : i = j ∧ a = b := by
  by_cases same : i = j
  · subst same
    refine ⟨rfl, by_contra fun other => ?_⟩
    have : Std.Symm fun x y : Nat × Pending => x.1 = y.1 → ¬Meet x.2 y.2 :=
      ⟨fun x y h eq ⟨byte, meets⟩ => h eq.symm ⟨byte, by
        rcases meets with ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩
        · exact .inl ⟨q, p⟩
        · exact .inr (.inr ⟨q, p⟩)
        · exact .inr (.inl ⟨q, p⟩)⟩⟩
    exact (clean.own i runsA).forall inA inB (fun eq => other (Prod.ext_iff.mp eq).2) rfl meets
  · exact (clean.others i j runsA runsB same _ inA _ inB rfl meets).elim

theorem lds_one {limit : Nat} (clean : Clean limit (Machine.Runs start g) fun i =>
    liveOn node (path g i) (waveEnv start.global (regs g i) (content g))) (interval : Nat) :
    OneWriter ((pathStores start regs node path content).lds g interval) := by
  intro i j a inA b inB byte atA atB
  obtain ⟨runsA, op, liveA, storedA⟩ := lds_listed inA
  obtain ⟨runsB, op', liveB, storedB⟩ := lds_listed inB
  obtain ⟨rfl, rfl⟩ := clean.apart runsA runsB liveA liveB ⟨byte, .inl ⟨entry_touch storedA atA, entry_touch storedB atB⟩⟩
  exact ⟨rfl, clean.single i runsA _ liveA a storedA b storedB byte atA atB⟩

end Listed

theorem flow_clean_expected : FlowCleanExpected := by
  intro waves nodes limit registers reach steps node next path env runs flow positive short walked chain starts facts
  obtain ⟨-, meet, own, allowed⟩ := flow_expected waves nodes limit registers reach steps id node next env path (fun _ => rfl) flow
    positive short walked chain starts fun n member i =>
      ⟨facts n member i, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  refine ⟨fun i j _ _ other a inA b inB same meets => other (meet i j other a inA b inB same meets).2.1, fun i _ => own i,
    fun i _ entry member => ?_, fun i _ entry member => (allowed i entry member).1, fun i _ entry member => (allowed i entry member).2⟩
  rw [live_path] at member
  obtain ⟨n, now, visits, here⟩ := mem_path.mp member
  exact single_value flow (visits_facts flow chain (fun m member => facts m member i) visits) here

theorem paths_grid_expected : PathsGridExpected := by
  intro Group _ _ waves nodes program access start code node next head regs path pc content stretch stores P env of linked wf within
    bounded begins fixed clean one conditions
  have rest (g i runs n now visits) := (conditions g i runs n now visits).2
  have sane : Sane node := ⟨wf, within, bounded, linked.prompt⟩
  have launched {g i} (runs : Machine.Runs start g i) : start.wave g i = { regs := regs g i, pc } := by
    refine (begins.wave g i).resolve_left fun absent => ?_
    rw [Machine.Runs, absent] at runs
    cases runs
  have alike {g i} (runs : Machine.Runs start g i) (last : Nat) : Alike last (env g i) (launchEnv P start g i) := by
    refine ⟨?_, rfl, rfl, rfl, rfl, fun interval _ => ?_⟩
    · show regs g i = (start.wave g i).regs
      rw [launched runs]
    · show content g interval = P.ldsAt g interval
      rw [fixed]
  have listed {g i interval entry} (member : entry ∈ stores.lds g interval i) := lds_listed member
  have lists {g i interval op entry} (runs : Machine.Runs start g i) (member : (interval, op) ∈ liveOn node (path g i) (env g i))
      (stored : entry ∈ entriesOf op .lds) : entry ∈ stores.lds g interval i := lds_lists runs member stored
  have oneLds (g interval) : OneWriter (stores.lds g interval) := lds_one (clean g) interval
  have valid {g i} (runs : Machine.Runs start g i) {n now} (visits : Visits node (path g i) (env g i) n now) {interval op}
      (member : Event.access interval op ∈ crossed (node n).1.events) :
      P.OpValid access g i (now.start + interval) (op.denote now (node n).1.last.regs.graph) := by
    have inside : (now.start + interval, op.denote now (node n).1.last.regs.graph) ∈ liveOn node (path g i) (env g i) := by
      rw [live_path]
      exact mem_path.mpr ⟨n, now, visits, operation_mem.mpr ⟨(interval, op), term_access member, rfl⟩⟩
    obtain ⟨-, plain⟩ := access_term (sane.prompt n) (term_access member)
    obtain ⟨issued, before⟩ := crossed_issued (sane.prompt n) member
    obtain ⟨reads, writes⟩ := rest g i runs n now visits _ before
    have readsLds := (clean g).reads i runs _ inside
    have writesLds := (clean g).stores i runs _ inside
    refine Stores.opValid one oneLds ⟨?_, ?_, ?_⟩ ?_ (fun entry stored => ?_) (fun entry stored => lists runs inside stored)
      (plain_late plain)
    · rintro ⟨space, address⟩ read
      cases space with
      | global => exact ⟨(reads _ read rfl).1, fun k small => ((reads _ read rfl).2 k small).1⟩
      | lds => exact readsLds _ read rfl
    · rw [written_plain _ _ plain]; exact writes
    · rw [written_plain _ _ plain]; exact writesLds
    · rintro ⟨space, address⟩ read
      cases space with
      | global => exact fun w entry stored k small => ((reads _ read rfl).2 k small).2 w entry stored
      | lds =>
        intro j entry stored k small covers
        obtain ⟨runs', other, live, into⟩ := listed stored
        obtain ⟨rfl, rfl⟩ := (clean g).apart runs runs' inside live ⟨_, .inr (.inr ⟨⟨_, read, rfl, Nat.le_add_right .., by dsimp only; omega⟩,
          entry_touch into covers⟩)⟩
        rcases reads_silent now (node n).1.last.regs.graph plain .lds with none | none
        · rw [none] at read; cases read
        · rw [entriesOf, none] at into; cases into
    · show entry ∈ (pathStores start regs node path content).global (g, i)
      dsimp only [pathStores]
      rw [ite_eq_left runs, issued_path]
      refine List.mem_flatMap.mpr ⟨(now.start + issued, _), mem_path.mpr ⟨n, now, visits,
        operation_mem.mpr ⟨(issued, op), term_access before, rfl⟩⟩, stored⟩
  -- the same in the environment of the plan
  let final (g : Group) (i : Fin waves) := launchEnv P start g i
  have moved {g i} (runs : Machine.Runs start g i) {n now'} (visits : Visits node (path g i) (final g i) n now') :
      ∃ now, Visits node (path g i) (env g i) n now ∧ ∀ last, Alike last now now' := by
    obtain ⟨before, after, eq, rfl⟩ := visits
    exact ⟨_, ⟨before, after, eq, rfl⟩, through_alike sane before (alike runs)⟩
  have holds {g i} (runs : Machine.Runs start g i) {n now'} (visits : Visits node (path g i) (final g i) n now') :
      ∀ event ∈ (node n).1.events, event.Holds P access g i now' (node n).1.last.regs.graph := by
    obtain ⟨now, visits, same⟩ := moved runs visits
    have value (id : Id) (inside : id < (node n).1.last.regs.graph.size) :
        (node n).1.last.regs.graph.value now id = (node n).1.last.regs.graph.value now' id := by
      obtain ⟨count, found, -⟩ := (prompt_settled (sane.prompt n)).values id inside
      exact value_alike (sane.wf n) inside (same (now.start + count)) found (Nat.le_succ _)
    refine events_expected Group waves P access g i now' _ _ fun event member => ?_
    have bound := bounded_crossed (sane.bounded n) event member
    rcases crossed_access (sane.prompt n) member with ⟨interval, op, rfl, -, -⟩ | ⟨required, rfl⟩ | ⟨condition, taken, rfl⟩
    · have := valid runs visits member
      rw [(same 0).start, denote_env fun id used => value id (bound id used)] at this
      exact this
    · rcases mem_crossed.mp member with ⟨member, -⟩ | ⟨_, _, _, _, _, _, eq⟩
      swap
      · cases eq
      have here : required.Holds now _ := rest g i runs n now visits _ member
      exact check_congr (fun id used => value id (bound id used)) here
    · rcases mem_crossed.mp member with ⟨member, -⟩ | ⟨_, _, _, _, _, _, eq⟩
      swap
      · cases eq
      have here : ((node n).1.last.regs.graph.value now condition 0 != 0) = taken := rest g i runs n now visits _ member
      show ((node n).1.last.regs.graph.value now' condition 0 != 0) = taken
      rw [← value condition (bound condition List.mem_cons_self)]; exact here
  have filled {g i} (runs : Machine.Runs start g i) : path g i ≠ [] := by
    obtain ⟨first, isFirst, -⟩ := begins.first g i runs
    rintro none
    rw [none] at isFirst; cases isFirst
  have known {g i} (runs : Machine.Runs start g i) {n now'} (visits : Visits node (path g i) (final g i) n now') :
      ∀ entry ∈ (head n).known, now'.regs.sgpr entry.1 = entry.2 := by
    obtain ⟨now, visits, same⟩ := moved runs visits
    rw [← (same 0).regs]
    exact (conditions g i runs n now visits).1
  let ops (g : Group) (i : Fin waves) := open Classical in
    if Machine.Runs start g i then issuedOn node (path g i) (final g i) else []
  have issued {g i entry} (runs : Machine.Runs start g i) (member : entry ∈ issuedOn node (path g i) (env g i)) : entry ∈ ops g i := by
    dsimp only [ops]
    rw [ite_eq_left runs]
    rw [issued_path] at member ⊢
    exact path_member sane sane.issued (alike runs) member
  refine grid_sound (P := P) (ops := ops) (barriers := fun g => Finset.univ.sup fun i => length (fun n => (node n).piece) (path g i))
    { global_start := rfl, lds_start := fun _ => rfl, stale_start := begins.stale, run := fun g i => ?_ } ?_
  · rcases begins.wave g i with absent | here
    · refine .inl ⟨absent, ite_eq_right fun runs => ?_⟩
      rw [Machine.Runs, absent] at runs
      cases runs
    have runs : Machine.Runs start g i := by rw [Machine.Runs, here]
    obtain ⟨first, isFirst, last, isLast, env', reaches, ends⟩ := path_reaches (P := P) (access := access) (g := g) (i := i)
      (env := final g i) of linked (filled runs) (begins.chain g i runs) ⟨rfl, rfl, rfl⟩ (known runs) (holds runs)
    obtain ⟨first', isFirst', olderVm, olderLgkm, headIs⟩ := begins.first g i runs
    cases isFirst.symm.trans isFirst'
    have visits : Visits node (path g i) (final g i) first (final g i) := by
      obtain ⟨rest, eq⟩ := List.head?_eq_some_iff.mp isFirst
      exact ⟨[], rest, eq, rfl⟩
    have registers := launch_describes (env := final g i) (head first).known (known runs visits)
    refine .inr ⟨by rw [here], (head first).point, (node last).1.last, final g i, env', ?_, ?_,
      begins.finished g i runs last isLast, ?_⟩
    · rw [headIs]
      exact { regs := registers, pc := by rw [here], interval := rfl
              vm := ⟨[], [], rfl, .nil, fun _ => rfl, nofun⟩
              lgkm := ⟨[], [], rfl, .nil, fun _ => rfl, nofun⟩, vm_global := fun op member => absurd member List.not_mem_nil
              finished := rfl, stores := fun entry member => absurd member List.not_mem_nil }
    · dsimp only [ops]; rw [ite_eq_left runs]; exact reaches
    · rw [ends]
      exact (Nat.zero_add _).le.trans (Finset.le_sup (f := fun i => length (fun n => (node n).piece) (path g i)) (Finset.mem_univ i))
  · refine { global := fun byte _ => ?_, lds := fun g interval _ byte => ?_ }
    · refine (landed_cases (stores := stores.global) start.global byte).imp id ?_
      rintro ⟨⟨g, i⟩, store, member, covers⟩
      dsimp only [stores, pathStores] at member
      split at member
      · rename_i runs
        obtain ⟨entry, inside, stored⟩ := List.mem_flatMap.mp member
        exact ⟨g, i, entry, issued runs inside, entry_touch stored covers⟩
      · cases member
    · rcases landed_cases (stores := stores.lds g interval) (P.ldsAt g interval) byte with same | ⟨i, store, member, covers⟩
      · exact .inl same
      obtain ⟨runs, op, live, stored⟩ := listed member
      rcases live_before sane live with now | ⟨before, eq, earlier⟩
      · exact .inr ⟨i, _, issued runs now, rfl, entry_touch stored covers⟩
      -- a store that crosses the barrier leaves the same byte in both intervals
      · left
        dsimp only at eq earlier
        subst eq
        exact (landed_written (oneLds g _) _ member covers).trans
          (landed_written (oneLds g _) _ (lists runs earlier stored) covers).symm

theorem flow_grid_expected : FlowGridExpected := by
  intro Group _ _ waves nodes registers reach steps program access start code node next head regs path pc content stretch stores P
    of linked constants flow positive short walked begins fixed one rest
  have facts (g : Group) : ∀ n ∈ (path g).head?, ∀ i, ((node n).1.facts i).Holds (waveEnv start.global (regs g i) (content g)) := by
    obtain ⟨first, isFirst, -, holds⟩ := begins.first g
    intro n member i
    cases isFirst.symm.trans member
    exact holds i _
  refine paths_grid_expected Group waves nodes program access start code node next head regs (fun g _ => path g) pc content of linked
    flow.wf flow.within flow.bounded ?_ fixed (fun g => ?_) one fun g i runs n now visits => ⟨fun entry member => ?_, rest g i runs n now visits⟩
  · exact { wave := begins.wave, stale := begins.stale, chain := fun g _ _ => begins.chain g
            first := fun g _ _ => let ⟨n, isFirst, point, _⟩ := begins.first g; ⟨n, isFirst, point⟩
            finished := fun g _ _ => begins.finished g }
  · exact flow_clean_expected waves nodes access.ldsBytes registers reach steps node next (path g) _ _ flow positive short walked
      (begins.chain g) (fun _ => rfl) (facts g)
  · exact known_register (visits_facts flow (begins.chain g) (fun m member => facts g m member i) visits) (constants n i entry member)

/-! ### The final memory -/

theorem path_stores_expected : PathStoresExpected := by
  intro Group waves nodes start regs node path content w entry
  dsimp only [pathStores]
  split
  · rename_i runs
    rw [issued_path]
    constructor
    · intro member
      obtain ⟨issued, inside, stored⟩ := List.mem_flatMap.mp member
      obtain ⟨n, now, visits, here⟩ := mem_path.mp inside
      exact ⟨runs, n, now, visits, issued, here, stored⟩
    · rintro ⟨-, n, now, visits, issued, here, stored⟩
      exact List.mem_flatMap.mpr ⟨issued, mem_path.mpr ⟨n, now, visits, here⟩, stored⟩
  · rename_i absent
    exact ⟨nofun, fun h => (absent h.1).elim⟩

theorem landed_leaves {ι : Type} {stores : ι → List Stored} (first : Memory) (one : OneWriter stores) :
    Leaves stores first (landed stores first) := by
  refine ⟨fun i entry member k small => ?_, fun byte free => landed_frame _ fun i entry member covers => ?_⟩
  · have := landed_written one first member (byte := entry.address + k) ⟨Nat.le_add_right .., by omega⟩
    rwa [byteOf, Nat.add_sub_cancel_left] at this
  · obtain ⟨low, high⟩ := covers
    have := free i entry member
    omega

theorem leaves_unique {ι : Type} {stores : ι → List Stored} {first memory other : Memory} (one : Leaves stores first memory)
    (two : Leaves stores first other) : memory = other := by
  funext byte
  by_cases some : ∃ i, ∃ entry ∈ stores i, At entry byte
  · obtain ⟨i, entry, member, low, high⟩ := some
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le low
    rw [one.written i entry member k (by omega), two.written i entry member k (by omega)]
  · have free (i) (entry) (member : entry ∈ stores i) : byte < entry.address ∨ entry.address + entry.size ≤ byte := by
      by_contra other
      exact some ⟨i, entry, member, by omega, by omega⟩
    rw [one.unwritten byte free, two.unwritten byte free]

theorem leaves_expected : LeavesExpected := by
  intro Group waves stores first lds memory one
  exact ⟨fun leaves => leaves_unique leaves (landed_leaves first one), fun eq => eq ▸ landed_leaves first one⟩

theorem lds_leaves_expected : LdsLeavesExpected := by
  intro Group waves nodes limit start node regs path content g interval stores clean fixed
  have one := lds_one clean interval
  refine ⟨one, ?_⟩
  have step : content g (interval + 1) = landed (stores.lds g interval) (content g interval) :=
    (congrFun (congrFun fixed g) (interval + 1)).symm.trans (congrArg (landed _) (congrFun (congrFun fixed g) interval))
  rw [step]
  exact landed_leaves _ one

theorem paths_meets_expected : PathsMeetsExpected := by
  intro Group _ _ waves nodes target program length access start code node next head regs path pc post stretch of outside spaced
    linked wf within bounded begins conditions
  obtain ⟨content, fixed, -⟩ := content_expected Group waves nodes start regs node path wf within bounded linked.prompt
  obtain ⟨clean, one, rest, follows⟩ := conditions content fixed
  obtain ⟨bound, correct⟩ := paths_grid_expected Group waves nodes program access start code node next head regs path pc content
    of linked wf within bounded begins fixed clean one rest
  exact Machine.meets_correct_expected Group waves target program length access start post outside spaced
    ⟨_, bound, correct, follows _ ((leaves_expected Group waves _ start.global start.lds _ one).mpr rfl)⟩

theorem flow_meets_expected : FlowMeetsExpected := by
  intro Group _ _ waves nodes registers reach steps target program length access start code node next head regs path pc post
    stretch of outside spaced linked constants flow positive short walked begins conditions
  obtain ⟨content, fixed, -⟩ := content_expected Group waves nodes start regs node (fun g _ => path g) flow.wf flow.within flow.bounded linked.prompt
  obtain ⟨one, rest, follows⟩ := conditions content fixed
  obtain ⟨bound, correct⟩ := flow_grid_expected Group waves nodes registers reach steps program access start code node next
    head regs path pc content of linked constants flow positive short walked begins fixed one rest
  exact Machine.meets_correct_expected Group waves target program length access start post outside spaced
    ⟨_, bound, correct, follows _ ((leaves_expected Group waves _ start.global start.lds _ one).mpr rfl)⟩

end AMDGPU.Timeline
