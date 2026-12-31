import AMDGPU.Symbolic.Meaning.StoredRuns
import AMDGPU.Symbolic.MetaTheory.GridSoundVal

/-! A symbolic run whose addresses are allowed and whose stores do not overlap is correct for the grid. -/

namespace AMDGPU.Symbolic

variable {Group : Type} {waves : Nat}

/-- Two environments that agree except on LDS after an interval and on the memory at the end. -/
structure Env.SameUntil (interval : Nat) (env env' : Env) : Prop where
  regs : env.regs = env'.regs
  param : env.param = env'.param
  laneParam : env.laneParam = env'.laneParam
  global : env.global = env'.global
  start : env.start = 0 ∧ env'.start = 0
  lds : ∀ k ≤ interval, env.lds k = env'.lds k

theorem Op.eval_settled {interval : Nat} {env env' : Env} (same : env.SameUntil interval env') {op : Op}
    (settled : op.settledBy interval = true) (args : List LaneWord) : op.eval env args = op.eval env' args := by
  obtain ⟨regs, param, laneParam, global, ⟨start, start'⟩, lds⟩ := same
  cases op with
  | readLds read delta =>
    have eq := lds read (Nat.ble_eq.mp settled)
    rcases args with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;> simp [Op.eval, start, start', eq]
  | readTransposed target read delta upper =>
    have eq := lds read (Nat.ble_eq.mp settled)
    rcases args with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;> simp [Op.eval, start, start', eq]
  | readGlobal final delta =>
    cases final with
    | true => cases settled
    | false =>
      rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, rest⟩⟩⟩⟩⟩ <;>
        simp [Op.eval, Env.globalAt, global]
  | readBuffer final delta =>
    cases final with
    | true => cases settled
    | false =>
      rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, rest⟩⟩⟩⟩⟩ <;>
        simp [Op.eval, Env.globalAt, global]
  | _ =>
    rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, rest⟩⟩⟩⟩⟩ <;>
      simp [Op.eval, regs, param, laneParam]

theorem Graph.value_settled {interval size : Nat} {env env' : Env} (same : env.SameUntil interval env')
    {G : Graph} (wf : G.Wf) (settled : G.settledBy interval size = true) (id : Id) (lt : id < size) :
    G.value env id = G.value env' id := by
  induction id using Nat.strongRecOn with
  | ind id ih =>
    cases found : G.get id with
    | none => rw [Graph.value, Graph.value, found]
    | some node =>
      have now := List.all_eq_true.mp settled id (List.mem_range.mpr lt)
      rw [found] at now
      rw [value_of_get env wf found, value_of_get env' wf found, Op.eval_settled same now]
      congr 1
      exact List.map_congr_left fun arg member =>
        ih arg (wf id node found arg member) ((wf id node found arg member).trans lt)

theorem Address.byte?_env {G : Graph} {env env' : Env} {address : Address}
    (same : ∀ id ∈ address.ids, G.value env id = G.value env' id) (delta : Nat) (lane : Fin 64) :
    address.byte? env G delta lane = address.byte? env' G delta lane := by
  cases address <;>
    simp only [Address.ids, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at same <;>
    simp only [Address.byte?, same]

theorem laneWords_env {G : Graph} {env env' : Env} {low high data : Id} {address : Address}
    {delta : Nat} (first : G.value env low = G.value env' low)
    (second : G.value env high = G.value env' high) (stored : G.value env data = G.value env' data)
    (same : ∀ id ∈ address.ids, G.value env id = G.value env' id) :
    laneWords env G low high address delta data = laneWords env' G low high address delta data := by
  have mask : laneMask env G low high = laneMask env' G low high := by
    unfold laneMask; rw [first, second]
  unfold laneWords
  rw [mask, stored]
  exact List.filterMap_congr fun lane _ => by rw [Address.byte?_env same]

/-- An operation only depends on the environment through its operands. -/
theorem SymOp.denote_env {G : Graph} {env env' : Env} {op : SymOp}
    (same : ∀ id ∈ op.ids, G.value env id = G.value env' id) : op.denote env G = op.denote env' G := by
  cases op with
  | nload | nstore | rmw =>
    simp only [SymOp.ids, List.mem_cons, forall_eq_or_imp] at same
    simp only [SymOp.denote, laneWords_env same.1 same.2.1 same.2.2.1 same.2.2.2, laneMask, same.1, same.2.1, same.2.2.1,
      Address.byte?_env same.2.2.2]
  | sload | tload =>
    simp only [SymOp.ids, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at same
    simp only [SymOp.denote, same]
  | vload dst low high address deltas =>
    simp only [SymOp.ids, List.mem_cons, forall_eq_or_imp] at same
    simp only [SymOp.denote, laneMask, same.1, same.2.1, Address.byte?_env same.2.2]
  | deliver dst low high values =>
    simp only [SymOp.ids, List.mem_cons, forall_eq_or_imp] at same
    simp only [SymOp.denote, laneMask, same.1, same.2.1]
    exact congrArg (Pending.deliver _ _) (List.map_congr_left fun id member => by
      rw [same.2.2 id member])
  | store low high address data =>
    simp only [SymOp.ids, List.mem_cons, List.mem_append, forall_eq_or_imp] at same
    have words (lane : Fin 64) : (data.filterMap fun entry =>
          (address.byte? env G entry.1 lane).map (·, G.value env entry.2 lane)) =
        data.filterMap fun entry =>
          (address.byte? env' G entry.1 lane).map (·, G.value env' entry.2 lane) := by
      apply List.filterMap_congr
      intro entry member
      have used : entry.2 ∈ data.map Prod.snd := List.mem_map_of_mem (f := Prod.snd) member
      rw [same.2.2 entry.2 (.inr used), Address.byte?_env fun id m => same.2.2 id (.inl m)]
    have mask : laneMask env G low high = laneMask env' G low high := by
      unfold laneMask; rw [same.1, same.2.1]
    simp only [SymOp.denote]
    rw [mask]
    exact congrArg (Pending.store _) (List.flatMap_congr fun lane _ => by rw [words])

section

variable {G : Graph} {bounds : List Nat} {events : List Event}

theorem timely_access (h : timely G bounds events = true) {interval : Nat} {op : SymOp}
    (member : Event.access interval op ∈ events) :
    op.adds = false ∧ ∃ bound, G.settledBy interval bound = true ∧ ∀ id ∈ op.ids, id < bound := by
  rw [timely, Bool.and_eq_true, Bool.and_eq_true] at h
  have listed := List.all_eq_true.mp h.2.2 _ member
  simp only [Bool.and_eq_true, Bool.not_eq_true', Option.any_eq_true] at listed
  obtain ⟨plain, bound, at_, small⟩ := listed
  refine ⟨plain, ?_⟩
  have entry := List.all_eq_true.mp h.1 (bound, interval)
    (List.mem_zipIdx_iff_getElem?.mpr at_)
  rw [Bool.and_eq_true] at entry
  exact ⟨bound, entry.2, fun id member => blt_iff.mp (List.all_eq_true.mp small id member)⟩

theorem timely_plain (h : timely G bounds events = true) :
    ∀ event ∈ events, match event with | .update .. | .readback .. => False | _ => True := by
  intro event member
  rw [timely, Bool.and_eq_true, Bool.and_eq_true] at h
  have := List.all_eq_true.mp h.2.2 _ member
  cases event <;> simp_all

theorem timely_unwaited (h : timely G bounds events = true) {pc interval : Nat} {older : Bool}
    {ops : List SymOp} (member : Event.unwaited pc interval older ops ∈ events) :
    older = false ∧ ∀ op ∈ ops, op.isLoad = true ∧
      ∃ bound, G.settledBy interval bound = true ∧ ∀ id ∈ op.ids, id < bound := by
  rw [timely, Bool.and_eq_true, Bool.and_eq_true] at h
  have listed := List.all_eq_true.mp h.2.2 _ member
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, Option.any_eq_true] at listed
  refine ⟨listed.1, fun op inside => ?_⟩
  obtain ⟨load, bound, at_, small⟩ := listed.2 op inside
  have entry := List.all_eq_true.mp h.1 (bound, interval) (List.mem_zipIdx_iff_getElem?.mpr at_)
  rw [Bool.and_eq_true] at entry
  exact ⟨load, bound, entry.2, fun id member => blt_iff.mp (small id member)⟩

/-- An operation that uses nodes settled by an interval denotes the same in both environments. -/
theorem denote_settled {env env' : Env} (wf : G.Wf) {interval : Nat} (same : env.SameUntil interval env')
    {op : SymOp} (h : ∃ bound, G.settledBy interval bound = true ∧ ∀ id ∈ op.ids, id < bound) :
    op.denote env G = op.denote env' G :=
  SymOp.denote_env fun id used => Graph.value_settled same wf h.choose_spec.1 id (h.choose_spec.2 id used)

theorem SymOp.denote_stores {env : Env} {op : SymOp} (load : op.isLoad = true) :
    (op.denote env G).stores .lds = [] := by
  cases op <;> first | rfl | cases load

/-- Every plain access denotes the same operation in both environments. -/
theorem access_env {env env' : Env} (wf : G.Wf) (h : timely G bounds events = true) {interval : Nat}
    (same : env.SameUntil interval env') {op : SymOp} (member : .access interval op ∈ events) :
    op.denote env G = op.denote env' G := by
  exact denote_settled wf same (timely_access h member).2

/-- No symbolic operation loads from global memory into LDS. -/
theorem SymOp.denote_puts (op : SymOp) (env : Env) (G : Graph) (global : Memory) :
    (op.denote env G).puts global .lds = (op.denote env G).stores .lds := by
  cases op <;> rfl

/-- A symbolic operation covers the bytes that its stores cover. -/
theorem storesAt_denote {op : SymOp} {env : Env} {G : Graph} {space : Space} {byte : Nat} :
    (op.denote env G).StoresAt space byte ↔ ∃ entry ∈ entriesOf (op.denote env G) space, At entry byte := by
  have same : (op.denote env G).placed space = (op.denote env G).stores space := by cases op <;> rfl
  rw [Pending.StoresAt, same]
  simp [entriesOf, At]

theorem SymOp.denote_plain {env : Env} {op : SymOp} (plain : op.adds = false) :
    (op.denote env G).isLate = false := by
  cases op <;> first | rfl | cases plain

/-- No node depends on LDS after the listed intervals or on the memory of the program end. -/
theorem value_env {env env' : Env} (wf : G.Wf) (h : timely G bounds events = true)
    (same : env.SameUntil bounds.length env') (id : Id) : G.value env id = G.value env' id := by
  rw [timely, Bool.and_eq_true, Bool.and_eq_true] at h
  by_cases lt : id < G.size
  · exact Graph.value_settled same wf h.2.1 id lt
  · have none : G.get id = none := by
      rw [Graph.get, force_eq, Bool.eq_false_iff.mpr fun small => lt (blt_iff.mp small)]
      rfl
    rw [Graph.value, Graph.value, none]

theorem checked_env {env env' : Env} (wf : G.Wf) (h : timely G bounds events = true)
    (same : env.SameUntil bounds.length env') (check : Check) :
    check.Holds env G ↔ check.Holds env' G := by
  cases check <;> simp only [Check.Holds, laneMask, value_env wf h same]

theorem mem_operations {env : Env} (h : timely G bounds events = true) {entry : Nat × Pending} :
    entry ∈ operations env G events ↔
      ∃ interval op, .access interval op ∈ events ∧ (env.start + interval, op.denote env G) = entry := by
  rw [operations, List.mem_filterMap]
  constructor
  · rintro ⟨event, member, eq⟩
    have plain := timely_plain h event member
    cases event with
    | access interval op => exact ⟨interval, op, member, Option.some.inj eq⟩
    | update => exact plain.elim
    | readback => exact plain.elim
    | unwaited => cases eq
    | check => cases eq
    | decided => cases eq
  · rintro ⟨interval, op, member, eq⟩
    exact ⟨_, member, congrArg some eq⟩

theorem ldsStoresIn_cons (entry : Nat × Pending) (rest : List (Nat × Pending)) (interval : Nat) :
    ldsStoresIn (entry :: rest) interval =
      (if entry.1 = interval then entriesOf entry.2 .lds else []) ++ ldsStoresIn rest interval := rfl

theorem operations_cons (env : Env) (event : Event) (rest : List Event) :
    operations env G (event :: rest) = operations env G [event] ++ operations env G rest :=
  operations_append env G [event] rest

theorem ldsStoresIn_append (first rest : List (Nat × Pending)) (interval : Nat) :
    ldsStoresIn (first ++ rest) interval = ldsStoresIn first interval ++ ldsStoresIn rest interval :=
  List.flatMap_append ..

theorem ldsStoresIn_congr {env env' : Env} (wf : G.Wf) (h : timely G bounds events = true)
    {interval : Nat} (same : env.SameUntil interval env') :
    ldsStoresIn (operations env G events) interval = ldsStoresIn (operations env' G events) interval := by
  have each : ∀ rest ⊆ events, ldsStoresIn (operations env G rest) interval =
      ldsStoresIn (operations env' G rest) interval := by
    intro rest
    induction rest with
    | nil => intro _; rfl
    | cons event rest ih =>
      intro sub
      have here := sub List.mem_cons_self
      rw [operations_cons, operations_cons env', ldsStoresIn_append, ldsStoresIn_append,
        ih fun x hx => sub (List.mem_cons_of_mem _ hx)]
      refine congrArg (· ++ _) ?_
      have plain := timely_plain h _ here
      cases event with
      | access k op =>
        change ldsStoresIn [(env.start + k, op.denote env G)] interval =
          ldsStoresIn [(env'.start + k, op.denote env' G)] interval
        rw [same.start.1, same.start.2, ldsStoresIn_cons, ldsStoresIn_cons]
        by_cases now : k = interval
        · subst now
          rw [access_env wf h same here]
        · rw [ite_eq_right (by dsimp only; omega), ite_eq_right (by dsimp only; omega)]
      | update => exact plain.elim
      | readback => exact plain.elim
      | unwaited => rfl
      | check => rfl
      | decided => rfl
  exact each events (List.Subset.refl _)

theorem ldsHistory_stable (global : Memory) (regs : Fin waves → Regs) (first : Memory) (n : Nat) :
    ∀ k ≤ n, ldsHistory global G events regs first n k = ldsAt global G events regs first k := by
  induction n with
  | zero => intro k le; rw [Nat.le_zero.mp le]; rfl
  | succ n ih =>
    intro k le
    by_cases last : k = n + 1
    · subst last; rfl
    · rw [← ih k (by omega)]
      exact ite_eq_left (by omega)

theorem waveEnv_same {global : Memory} {regs : Regs} {lds lds' : Nat → Memory} {interval : Nat}
    (same : ∀ k ≤ interval, lds k = lds' k) :
    (waveEnv global regs lds).SameUntil interval (waveEnv global regs lds') :=
  ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, same⟩

theorem ldsAt_succ (wf : G.Wf) (h : timely G bounds events = true) (global : Memory)
    (regs : Fin waves → Regs) (first : Memory) (n : Nat) :
    ldsAt global G events regs first (n + 1) =
      landed (fun i => ldsStoresIn (operations
        (waveEnv global (regs i) (ldsAt global G events regs first)) G events) n)
        (ldsAt global G events regs first n) := by
  have step : ldsAt global G events regs first (n + 1) = landed (fun i => ldsStoresIn (operations
      (waveEnv global (regs i) (ldsHistory global G events regs first n)) G events) n)
      (ldsHistory global G events regs first n n) := ite_eq_right (by omega)
  have stores : (fun i => ldsStoresIn (operations
        (waveEnv global (regs i) (ldsHistory global G events regs first n)) G events) n) =
      fun i => ldsStoresIn (operations
        (waveEnv global (regs i) (ldsAt global G events regs first)) G events) n :=
    funext fun i => ldsStoresIn_congr wf h (waveEnv_same (ldsHistory_stable global regs first n))
  rw [step, stores]
  rfl

theorem runStores_lds (wf : G.Wf) (h : timely G bounds events = true) (launch : Launch Group waves)
    (g : Group) (n : Nat) : (runPlan launch G events).ldsAt g n =
      ldsAt launch.global G events (launch.regs g) (launch.lds g) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ldsAt_succ wf h, ← ih]
    rfl

/-- What a workgroup's symbolic run to the program end has to satisfy, apart from its accesses. -/
structure Ends (code : Code) (known : List (SReg × Word)) (pc : Nat) (last : SymPoint) (events : List Event) :
    Prop where
  ran : ∃ steps decisions, run code [] steps decisions { regs := .launch known, pc := pc } = .ok (last, events)
  finished : last.finished = true
  wf : last.regs.graph.Wf
  time : ∃ bounds, timely last.regs.graph bounds events = true

/-- Symbolic runs to the program end, one for each workgroup, are correct for the grid if their accesses are
allowed, nobody reads what is written in the same interval, and no byte is written twice. The final memory
is what the listed stores leave. -/
theorem grid_of_runs [Fintype Group] [DecidableEq Group] {program : Program} {access : Access}
    {start : Machine Group waves} {code : Code} (of : code.Of program) {known : List (SReg × Word)}
    {pc : Nat} {last : Group → SymPoint} {events : Group → List Event} {launch : Launch Group waves}
    (ends : ∀ g, Ends code known pc (last g) (events g))
    (enter : Entered (groupPlan launch (fun g => (last g).regs.graph) events) program access start launch pc known)
    (oneGlobal : OneWriter (groupStores launch (fun g => (last g).regs.graph) events).global)
    (oneLds : ∀ g interval, OneWriter ((runStores launch (last g).regs.graph (events g)).lds g interval))
    (safe : ∀ g i, ∀ event ∈ events g, event.Safe (groupStores launch (fun g => (last g).regs.graph) events)
      access g (storedEnv launch (last g).regs.graph (events g) g i) (last g).regs.graph) :
    ∃ bound, start.Correct program access
      (landed (groupStores launch (fun g => (last g).regs.graph) events).global launch.global) bound := by
  let P := groupPlan launch (fun g => (last g).regs.graph) events
  choose steps decisions ran using fun g => (ends g).ran
  choose bounds time using fun g => (ends g).time
  have wf (g) := (ends g).wf
  let env (g : Group) (i : Fin waves) : Env := { launchEnv P start g i with regs := launch.regs g i }
  have same (g : Group) (i : Fin waves) (interval : Nat) :
      (env g i).SameUntil interval (storedEnv launch (last g).regs.graph (events g) g i) :=
    ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, fun k _ => runStores_lds (wf g) (time g) launch g k⟩
  have issued (g : Group) (i : Fin waves) (entry : Nat × Pending)
      (listed : entry ∈ operations (storedEnv launch (last g).regs.graph (events g) g i) (last g).regs.graph
        (events g)) : entry ∈ operations (env g i) (last g).regs.graph (events g) := by
    rw [mem_operations (time g)] at listed ⊢
    obtain ⟨interval, op, member, eq⟩ := listed
    refine ⟨interval, op, member, ?_⟩
    rw [access_env (wf g) (time g) (same g i interval) member]
    exact eq
  have holds (g : Group) (i : Fin waves) : ∀ event ∈ events g,
      event.Holds P access g i (env g i) (last g).regs.graph := by
    intro event member
    have ok := safe g i event member
    cases event with
    | access interval op =>
      have listed : (interval, op.denote (storedEnv launch (last g).regs.graph (events g) g i)
          (last g).regs.graph) ∈
          operations (storedEnv launch (last g).regs.graph (events g) g i) (last g).regs.graph (events g) :=
        (mem_operations (time g)).mpr ⟨interval, op, member, by
          rw [show (storedEnv launch (last g).regs.graph (events g) g i).start = 0 from rfl, Nat.zero_add]⟩
      change Plan.OpValid _ access g i (0 + interval) _
      rw [Nat.zero_add, access_env (wf g) (time g) (same g i interval) member]
      refine Stores.opValid oneGlobal oneLds ok.1 ok.2 ?_ ?_ ?_
      · exact fun entry stored => List.mem_flatMap.mpr ⟨_, listed, stored⟩
      · exact fun entry stored => List.mem_flatMap.mpr ⟨_, listed, by rw [ite_eq_left rfl]; exact stored⟩
      · exact SymOp.denote_plain (timely_access (time g) member).1
    | check required => exact (checked_env (wf g) (time g) (same g i _) required).mpr ok
    | decided condition taken =>
      change (_ != _) = _
      rw [value_env (wf g) (time g) (same g i _)]
      exact ok
    | update => exact ok.elim
    | unwaited pc interval older ops =>
      obtain ⟨fresh, loads⟩ := timely_unwaited (time g) member
      refine ⟨fresh, fun op listed => ?_⟩
      obtain ⟨load, at_⟩ := loads op listed
      rw [show (env g i).start + interval = interval from Nat.zero_add _,
        denote_settled (wf g) (same g i interval) at_]
      exact Stores.carries (ok op listed) (SymOp.denote_stores load) (by cases op <;> first | rfl | cases load)
    | readback => exact ok.elim
  choose before silent reaches using enter.reaches
  refine grid_sound (P := P)
    (ops := fun g i => before g i ++ operations (env g i) (last g).regs.graph (events g))
    (barriers := fun g => (last g).interval) ⟨enter.global.symm, fun g => congrFun enter.lds.symm g, enter.stale,
      fun g i => .inr ⟨enter.wave g i, { regs := .launch [], pc := (start.wave g i).pc }, last g,
        launchEnv P start g i, env g i, ?_, ?_, (ends g).finished, (Nat.zero_add _).le⟩⟩ ?_
  · exact { regs := launch_describes [] (by simp), pc := rfl, interval := rfl, vm := .nil
            lgkm := .nil, vm_global := fun op member => absurd member List.not_mem_nil
            finished := rfl, stores := fun entry member => absurd member List.not_mem_nil }
  · exact (reaches g i).trans (Reaches.of_run of ⟨rfl, rfl, rfl⟩ (ran g) rfl (holds g i))
  · refine Stores.covered ?_ ?_
    · intro g i store member
      obtain ⟨entry, listed, stored⟩ := List.mem_flatMap.mp member
      exact ⟨entry, List.mem_append_right _ (issued g i entry listed), stored⟩
    · intro g interval i _ store member
      obtain ⟨entry, listed, stored⟩ := List.mem_flatMap.mp member
      split at stored
      · exact ⟨entry, List.mem_append_right _ (issued g i entry listed), ‹_›, stored⟩
      · cases stored

/-- One symbolic run to the program end is correct for the grid if its accesses are allowed, nobody reads
what is written in the same interval, and no byte is written twice. The final memory is what the listed
stores leave. -/
theorem grid_of_stores [Fintype Group] [DecidableEq Group] {program : Program} {access : Access}
    {start : Machine Group waves} {code : Code} (of : code.Of program) {known : List (SReg × Word)}
    {pc steps : Nat} {decisions : List Bool} {last : SymPoint} {launch : Launch Group waves}
    (ran : run code [] steps decisions { regs := .launch known, pc := pc } = .ok (last, events))
    (finished : last.finished = true) (wf : last.regs.graph.Wf)
    (time : timely last.regs.graph bounds events = true)
    (enter : Entered (runPlan launch last.regs.graph events) program access start launch pc known)
    (oneGlobal : OneWriter (runStores launch last.regs.graph events).global)
    (oneLds : ∀ g interval, OneWriter ((runStores launch last.regs.graph events).lds g interval))
    (safe : ∀ g i, ∀ event ∈ events, event.Safe (runStores launch last.regs.graph events) access g
      (storedEnv launch last.regs.graph events g i) last.regs.graph) :
    ∃ bound, start.Correct program access
      (landed (runStores launch last.regs.graph events).global launch.global) bound :=
  grid_of_runs (last := fun _ => last) (events := fun _ => events) of
    (fun _ => ⟨⟨_, _, ran⟩, finished, wf, _, time⟩) enter oneGlobal oneLds safe

/-- A machine whose waves start the run at once. -/
theorem Entered.at_once {program : Program} {access : Access} {start : Machine Group waves}
    {P : Plan Group waves} {pc : Nat} {known : List (SReg × Word)}
    (stale : ∀ cache g byte value, ¬start.stale cache g byte value)
    (wave : ∀ g i, start.wave g i = { regs := (start.wave g i).regs, pc := pc })
    (holds : ∀ g i, ∀ entry ∈ known, (start.wave g i).regs.sgpr entry.1 = entry.2) :
    Entered P program access start ⟨start.global, start.lds, fun g i => (start.wave g i).regs⟩ pc known where
  global := rfl
  lds := rfl
  stale := stale
  wave g i := by rw [show (start.wave g i).pc = pc by rw [wave g i]]; exact wave g i
  holds := holds
  reaches g i := by
    refine ⟨[], by simp, fun x h => ⟨0, x, .nil, ?_⟩⟩
    have eq : (start.wave g i).pc = pc := by rw [wave g i]
    refine ⟨?_, h.pc.trans eq, h.interval, h.vm.continues rfl, h.lgkm.continues rfl, h.vm_global, h.finished,
      fun entry member => absurd member List.not_mem_nil⟩
    rw [h.regs.eq_values]
    exact launch_describes (env := launchEnv P start g i) known (holds g i)

end

end AMDGPU.Symbolic
