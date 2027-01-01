import AMDGPU.Reconstruct.FootprintRanges

/-! Values that `depends` accepts do not change with LDS of later intervals or with the final
memory. -/

namespace AMDGPU.Footprint

open Symbolic

/-- The environments differ only in LDS from interval `count` on and in the final memory. -/
structure Agree (count : Nat) (env env' : Env) : Prop where
  regs : env.regs = env'.regs
  param : env.param = env'.param
  laneParam : env.laneParam = env'.laneParam
  global : env.global = env'.global
  start : env.start = 0
  start' : env'.start = 0
  lds : ∀ interval < count, env.lds interval = env'.lds interval

theorem Agree.mono {count smaller : Nat} {env env' : Env} (h : Agree count env env')
    (le : smaller ≤ count) : Agree smaller env env' :=
  { h with lds := fun interval less => h.lds interval (less.trans_le le) }

theorem all_some {α : Type} : ∀ {list : List (Option α)} {values : List α},
    all? list = some values → list = values.map some
  | [], _, found => by cases found; rfl
  | none :: _, _, found => by cases found
  | some value :: rest, _, found => by
    obtain ⟨values, rest', rfl⟩ := Option.map_eq_some_iff.mp found
    rw [all_some rest']; rfl

theorem le_foldr (first : Nat) : ∀ list : List Nat, first ≤ list.foldr Nat.max first ∧
    ∀ value ∈ list, value ≤ list.foldr Nat.max first
  | [] => ⟨Nat.le_refl _, by simp⟩
  | value :: rest => by
    obtain ⟨base, all⟩ := le_foldr first rest
    refine ⟨base.trans (Nat.le_max_right _ _), fun other member => ?_⟩
    rcases List.mem_cons.mp member with rfl | member
    · exact Nat.le_max_left _ _
    · exact (all other member).trans (Nat.le_max_right _ _)

/-- An operation reads neither the final memory nor LDS from interval `count` on. -/
def Within (count : Nat) : Op → Prop
  | .readGlobal true _ | .readBuffer true _ => False
  | .readLds interval _ | .readTransposed _ interval _ _ | .readBytes _ interval _ _ => interval < count
  | _ => True

theorem eval_agree {count : Nat} {env env' : Env} (h : Agree count env env') {op : Op}
    (within : Within count op) (args : List LaneWord) : op.eval env args = op.eval env' args := by
  obtain ⟨regs, param, laneParam, global, start, start', lds⟩ := h
  obtain ⟨regs, param, laneParam, global, final, memory, first⟩ := env
  obtain ⟨regs', param', laneParam', global', final', memory', first'⟩ := env'
  dsimp only at *
  subst regs param laneParam global start start'
  cases op with
  | readGlobal last delta =>
    cases last with
    | true => cases within
    | false =>
      rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> rfl
  | readBuffer last delta =>
    cases last with
    | true => cases within
    | false =>
      rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, rest⟩⟩⟩⟩⟩ <;> rfl
  | readLds interval delta =>
    rcases args with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · rfl
    · simp only [Op.eval, Nat.zero_add, lds interval within]
    · rfl
  | readTransposed target interval delta upper | readBytes target interval delta upper =>
    rcases args with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · rfl
    · simp only [Op.eval, Nat.zero_add, lds interval within]
    · rfl
  | lanes | mfma | matrix => rfl
  | _ => rcases args with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩ <;> simp only [Op.eval]

theorem depth_within {node : Node} {args : List (Option Nat)} {count : Nat}
    (found : depth? node args = some count) :
    Within count node.op ∧ ∃ counts, all? args = some counts ∧ ∀ value ∈ counts, value ≤ count := by
  obtain ⟨counts, all, eq⟩ := Option.bind_eq_some_iff.mp found
  suffices Within count node.op ∧ ∀ value ∈ counts, value ≤ count from
    ⟨this.1, counts, all, this.2⟩
  split at eq
  · cases eq
  · cases eq
  · rename_i op; cases eq; rw [op]; exact le_foldr _ counts
  · rename_i op; cases eq; rw [op]; exact le_foldr _ counts
  · rename_i op; cases eq; rw [op]; exact le_foldr _ counts
  · rename_i a b c d e
    cases eq
    refine ⟨?_, (le_foldr 0 counts).2⟩
    unfold Within
    split
    · exact a _ ‹_›
    · exact b _ ‹_›
    · exact absurd ‹_› (c _ _)
    · exact absurd ‹_› (d _ _ _ _)
    · exact absurd ‹_› (e _ _ _ _)
    · trivial

theorem depends_agree {G : Graph} (wf : G.Wf) {id : Id} (inside : id < G.size) {count : Nat}
    (found : value? (depends G) id = some count) {env env' : Env} (h : Agree count env env') :
    G.value env id = G.value env' id := by
  refine scan_spec wf depth? (fun id value => ∀ count, value = some count → ∀ env env',
    Agree count env env' → G.value env id = G.value env' id) (fun _ _ found => by cases found)
    (fun id node args get below count found env env' h => ?_) inside count found env env' h
  obtain ⟨within, counts, all, le⟩ := depth_within found
  rw [Graph.value_of_get env wf get, Graph.value_of_get env' wf get, eval_agree h within]
  congr 1
  cases all_some all
  rw [List.forall₂_map_right_iff] at below
  have same : List.Forall₂ (fun arg value => G.value env arg = G.value env' arg) node.args counts
      := by
    refine (List.forall₂_iff_zip.mpr ⟨below.length_eq, fun {arg value} member => ?_⟩)
    exact (List.forall₂_iff_zip.mp below).2 member value rfl env env'
      (h.mono (le value (List.of_mem_zip member).2))
  clear below le all found
  generalize node.args = args at same
  induction same with
  | nil => rfl
  | cons first _ ih => rw [List.map_cons, List.map_cons, first, ih]

/-! ### Operations in two environments -/

theorem denote_env {env env' : Env} {G : Graph} {op : SymOp}
    (h : ∀ id ∈ op.ids, G.value env id = G.value env' id) : op.denote env G = op.denote env' G := by
  have bytes {address : Symbolic.Address} (h : ∀ id ∈ address.ids, G.value env id = G.value env' id)
      (delta : Nat) (lane : Fin 64) :
      address.byte? env G delta lane = address.byte? env' G delta lane := by
    cases address <;> simp only [Address.ids, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at h <;> simp only [Address.byte?, h]
  have mask {low high : Id} (first : G.value env low = G.value env' low)
      (second : G.value env high = G.value env' high) :
      laneMask env G low high = laneMask env' G low high := by unfold laneMask; rw [first, second]
  have written {low high data : Id} {address : Symbolic.Address} {delta : Nat}
      (h : ∀ id ∈ low :: high :: data :: address.ids, G.value env id = G.value env' id) :
      laneWords env G low high address delta data = laneWords env' G low high address delta data :=
          by
    simp only [List.mem_cons, forall_eq_or_imp] at h
    unfold laneWords
    rw [mask h.1 h.2.1, h.2.2.1]
    exact List.filterMap_congr fun lane _ => by rw [bytes h.2.2.2]
  cases op with
  | nstore short low high address delta data => exact congrArg (Pending.nstore _ short) (written h)
  | rmw kind low high address delta data => exact congrArg (Pending.rmw _ kind) (written h)
  | nload form dst low high address delta old =>
    simp only [SymOp.ids, List.mem_cons, forall_eq_or_imp] at h
    simp only [SymOp.denote, mask h.1 h.2.1, h.2.2.1, bytes h.2.2.2]
  | sload | tload | bload =>
    simp only [SymOp.ids, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at h
    simp only [SymOp.denote, h]
  | vload dst low high address deltas =>
    simp only [SymOp.ids, List.mem_cons, forall_eq_or_imp] at h
    simp only [SymOp.denote, mask h.1 h.2.1, bytes h.2.2]
  | deliver dst low high values =>
    simp only [SymOp.ids, List.mem_cons, forall_eq_or_imp] at h
    simp only [SymOp.denote, mask h.1 h.2.1]
    exact congrArg (Pending.deliver _ _) (List.map_congr_left fun id member => by
      rw [h.2.2 id member])
  | store low high address data =>
    simp only [SymOp.ids, List.mem_cons, List.mem_append, forall_eq_or_imp] at h
    have words (lane : Fin 64) : (data.filterMap fun entry =>
          (address.byte? env G entry.1 lane).map (·, G.value env entry.2 lane)) =
        data.filterMap fun entry =>
          (address.byte? env' G entry.1 lane).map (·, G.value env' entry.2 lane) :=
      List.filterMap_congr fun entry member => by
        rw [h.2.2 entry.2 (.inr (List.mem_map_of_mem (f := Prod.snd) member)),
          bytes fun id m => h.2.2 id (.inl m)]
    simp only [SymOp.denote]
    rw [mask h.1 h.2.1]
    refine congrArg (fun writes => Pending.store _ writes _) (List.flatMap_congr fun lane _ => ?_)
    rw [words]

/-- What `early` establishes for an event with an operation. -/
theorem early_ids {G : Graph} (wf : G.Wf) {intervals interval : Nat} {op : SymOp}
    (inside : ∀ id ∈ op.ids, id < G.size)
    (h : (interval.ble intervals && op.ids.all fun id => match value? (depends G) id with
      | some count => count.ble (interval + 1)
      | none => false) = true) :
    interval ≤ intervals ∧ ∀ env env', Agree (interval + 1) env env' →
      op.denote env G = op.denote env' G := by
  rw [Bool.and_eq_true, Nat.ble_eq] at h
  refine ⟨h.1, fun env env' agree => denote_env fun id member => ?_⟩
  have := List.all_eq_true.mp h.2 id member
  split at this
  · rename_i count found
    exact depends_agree wf (inside id member) found (agree.mono (Nat.le_of_ble_eq_true this))
  · cases this

/-- The operation of an event with its interval. -/
def operation (env : Env) (G : Graph) : Event → Option (Nat × Pending)
  | .access interval op | .update interval op | .readback interval op _ =>
    some (env.start + interval, op.denote env G)
  | _ => none

theorem operations_eq (env : Env) (G : Graph) (events : List Event) :
    operations env G events = events.filterMap (operation env G) := by
  unfold operations operation
  exact List.filterMap_congr fun event _ => by cases event <;> rfl

theorem operation_agree {G : Graph} (wf : G.Wf) {intervals : Nat} {event : Event}
    (inside : ∀ id ∈ event.ids, id < G.size) (ok : early (depends G) intervals event = true)
    {count : Nat} {env env' : Env} (agree : Agree count env env')
    (covers : ∀ entry, operation env G event = some entry → entry.1 < count) :
    operation env G event = operation env' G event := by
  cases event with
  | check | decided | unwaited => rfl
  | access interval op | update interval op =>
    have less := covers _ rfl
    dsimp only at less
    rw [agree.start, Nat.zero_add] at less
    simp only [operation, agree.start, agree.start',
      (early_ids wf inside ok).2 env env' (agree.mono less)]
  | readback interval op stores =>
    have less := covers _ rfl
    dsimp only at less
    rw [agree.start, Nat.zero_add] at less
    simp only [operation, agree.start, agree.start',
      (early_ids wf (fun id member => inside id (List.mem_append_left _ member)) ok).2 env env'
        (agree.mono less)]

/-- The operations of one interval do not depend on LDS of later intervals. -/
theorem filter_agree {G : Graph} (wf : G.Wf) {intervals : Nat} {events : List Event}
    (inside : Bounded G events) (ok : events.all (early (depends G) intervals) = true)
    {interval : Nat} {env env' : Env} (agree : Agree (interval + 1) env env') :
    (operations env G events).filter (fun entry => entry.1 == interval) =
      (operations env' G events).filter fun entry => entry.1 == interval := by
  rw [operations_eq, operations_eq]
  induction events with
  | nil => rfl
  | cons event rest ih =>
    rw [List.all_cons, Bool.and_eq_true] at ok
    have rest := ih (fun event member => inside event (List.mem_cons_of_mem _ member)) ok.2
    have mine := inside event (List.mem_cons_self ..)
    have intervals_eq : (operation env G event).map Prod.fst =
        (operation env' G event).map Prod.fst := by
      cases event <;> simp [operation, agree.start, agree.start']
    by_cases now : ∀ entry, operation env G event = some entry → entry.1 = interval
    · rw [List.filterMap_cons, List.filterMap_cons, ← operation_agree wf mine ok.1 agree
        fun entry found => by rw [now entry found]; exact Nat.lt_succ_self _]
      split
      · exact rest
      · rw [List.filter_cons, List.filter_cons, rest]
    · push Not at now
      obtain ⟨entry, found, other⟩ := now
      rw [found] at intervals_eq
      obtain ⟨entry', found', same⟩ := Option.map_eq_some_iff.mp intervals_eq.symm
      rw [List.filterMap_cons_some found, List.filterMap_cons_some found', List.filter_cons,
        List.filter_cons, same, ite_eq_right (by simpa using other), ite_eq_right
            (by simpa using other),
        rest]

/-- The whole list, for environments with the same LDS. -/
theorem operations_agree {G : Graph} (wf : G.Wf) {intervals : Nat} {events : List Event}
    (inside : Bounded G events) (ok : events.all (early (depends G) intervals) = true)
    {env env' : Env} (agree : ∀ count, Agree count env env') :
    operations env G events = operations env' G events := by
  rw [operations_eq, operations_eq]
  refine List.filterMap_congr fun event member => ?_
  cases found : operation env G event with
  | none => cases event <;> first | rfl | cases found
  | some entry =>
    rw [← found]
    exact operation_agree wf (inside event member) (List.all_eq_true.mp ok event member)
      (agree (entry.1 + 1)) fun other eq => by
        rw [found] at eq; cases eq; exact Nat.lt_succ_self _

end AMDGPU.Footprint
