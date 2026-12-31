import AMDGPU.Symbolic.MetaTheory.EffectSound
import AMDGPU.Symbolic.Run
import AMDGPU.Reconstruct.Plan

/-!
One symbolic step is one step of `Plan.Next`. The symbolic registers after the step describe the
concrete registers after it, with loads read from the memory of the plan. The events of the step are
the only thing that is left to prove about it.
-/

namespace AMDGPU.Symbolic

section Writes

variable {env : Env} {r : Regs}

theorem writeS_describes {S : SymRegs} (h : S.Describes env r) {id : Id} {dst : SReg} {value : Word}
    (new : Denotes env S.graph id fun _ => value) :
    ({ S with sgpr := S.sgpr.insert dst id }).Describes env (r.set (.s dst value)) := by
  refine { h with sgpr := ?_ }
  intro index
  dsimp only [Regs.set]
  rw [Table.get_insert]
  by_cases same : index = dst
  · subst same; simpa using new
  · simpa [same, Function.update_of_ne same] using h.sgpr index

theorem writeV_describes {S : SymRegs} (h : S.Describes env r) {id : Id} {dst : VReg}
    {mask : Lanes Bool} {value : Lanes Word}
    (new : Denotes env S.graph id fun lane => (mergeLanes mask value (r.vgpr dst))[lane]) :
    ({ S with vgpr := S.vgpr.insert dst id }).Describes env (r.set (.v dst mask value)) := by
  refine { h with vgpr := ?_ }
  intro index
  dsimp only [Regs.set]
  rw [Table.get_insert]
  by_cases same : index = dst
  · subst same; simpa using new
  · simpa [same, Function.update_of_ne same] using h.vgpr index

theorem merge_get (mask : Lanes Bool) (value old : Lanes Word) (lane : Fin 64) :
    (mergeLanes mask value old)[lane] = if mask[lane] then value[lane] else old[lane] := by
  simp [mergeLanes]

/-- A symbolic write does the register write it describes. -/
theorem Write.apply_sound {S : SymRegs} (h : S.Describes env r) {write : Write}
    {concrete : RegWrite} (is : WriteIs env S.graph write concrete) :
    (write.apply S).1.Describes env (r.set concrete) ∧ S.graph.Le (write.apply S).1.graph := by
  cases is with
  | s new => simp only [Write.apply, force_eq]; exact ⟨writeS_describes h new, .refl _⟩
  | scc new => exact ⟨{ h with scc := new }, .refl _⟩
  | @v dst condition id mask value enabled new =>
    simp only [Write.apply, force_eq]
    split
    · rename_i one
      refine ⟨writeV_describes h (new.congr fun lane => ?_), .refl _⟩
      have on : flag mask[lane] = 1 := by
        rw [← congrFun enabled.eq lane, (h.wf.consistent env).const one]
        rfl
      rw [merge_get]
      cases bit : mask[lane]
      · rw [bit] at on; exact absurd on (by decide)
      · rfl
    · have old := readV_runs (env := env) (r := r) (G := S.graph) dst S h (.refl _)
      have merged := node3_runs (op := .lanes .select) (enabled.mono old.le) (new.mono old.le)
        old.post _ old.describes (.refl _)
      refine ⟨writeV_describes merged.describes (merged.post.congr fun lane => ?_),
        old.le.trans merged.le⟩
      rw [merge_get]
      exact select_flag _ _ _

theorem applyAll_sound {writes : List Write} {concrete : List RegWrite} :
    ∀ {S : SymRegs} {r : Regs}, S.Describes env r →
      List.Forall₂ (WriteIs env S.graph) writes concrete →
      (applyAll writes S).1.Describes env (r.setAll concrete) ∧
        S.graph.Le (applyAll writes S).1.graph := by
  induction writes generalizing concrete with
  | nil => intro S r h is; cases is; exact ⟨h, .refl _⟩
  | cons write rest ih =>
    intro S r h is
    cases is with
    | cons first others =>
      have one := Write.apply_sound h first
      have all := ih one.1 (others.imp fun _ _ w => w.mono one.2)
      exact ⟨all.1, one.2.trans all.2⟩

end Writes

section Loads

attribute [local irreducible] node Memory.read

variable {env : Env}

/-- The memory of the environment that a view reads. Intervals count from the start of the run. -/
def Env.memory (env : Env) (view : View) : Space → Memory
  | .global => env.globalAt view.final
  | .lds => env.lds (env.start + view.lds)

theorem Address.load_runs {r : Regs} {G : Graph} {address : Address}
    (bound : ∀ id ∈ address.ids, id < G.size) (view : View) (delta : Nat) :
    Runs env r G (address.load view delta) fun G' id => Denotes env G' id fun lane =>
      ((address.byte? env G delta lane).map (env.memory view address.space).read).getD 0 := by
  have here : ∀ id ∈ address.ids, Denotes env G id (G.value env id) :=
    fun id member => ⟨bound id member, rfl⟩
  cases address with
  | lds offset =>
    exact node1_runs (op := .readLds view.lds delta) (here offset (by simp [Address.ids]))
  | global low high offset =>
    exact node3_runs (op := .readGlobal view.final delta) (here low (by simp [Address.ids]))
      (here high (by simp [Address.ids])) (here offset (by simp [Address.ids]))
  | buffer low high offset records =>
    refine (node4_runs (op := .readBuffer view.final delta) (here low (by simp [Address.ids]))
      (here high (by simp [Address.ids])) (here offset (by simp [Address.ids]))
      (here records (by simp [Address.ids]))).weaken fun _ _ h => h.congr fun lane => ?_
    simp only [Op.eval, Address.byte?]
    split <;> rfl

/-- The registers after the loads of a list of words into consecutive registers. -/
theorem loadFrom_sound {address : Address} {condition : Id} {mask : Lanes Bool} (view : View)
    (dst : VReg) {G : Graph} (bound : ∀ id ∈ address.ids, id < G.size)
    (enabled : Denotes env G condition fun lane => flag mask[lane]) :
    ∀ (deltas : List Nat) (k : Nat) {S : SymRegs} {r : Regs}, S.Describes env r → G.Le S.graph →
      let S' := (SymOp.loadFrom view condition address deltas (dst + k) S).1
      S'.Describes env (r.setAll ((deltas.zipIdx k).map fun entry => .v (dst + entry.2) mask
        (Vector.ofFn fun lane => ((address.byte? env G entry.1 lane).map
          (env.memory view address.space).read).getD 0))) ∧
      S.graph.Le S'.graph
  | [], _, _, _, h, _ => ⟨h, .refl _⟩
  | delta :: rest, k, S, r, h, le => by
    have value := Address.load_runs (r := r) bound view delta S h le
    have written := Write.apply_sound (write := .v (dst + k) condition _) value.describes
      (.v (value := Vector.ofFn fun lane => ((address.byte? env G delta lane).map
          (env.memory view address.space).read).getD 0)
        (enabled.mono (le.trans value.le)) (value.post.congr fun lane => by simp))
    have others := loadFrom_sound view dst bound enabled rest (k + 1) written.1
      ((le.trans value.le).trans written.2)
    exact ⟨others.1, (value.le.trans written.2).trans others.2⟩

theorem sloadFrom_sound {low high offset : Id} {base : Nat} (view : View) (delta : Nat) (dst : SReg)
    {G : Graph} {x y : LaneWord} (hx : Denotes env G low x) (hy : Denotes env G high y)
    (same : ∀ lane, (pair (x lane) (y lane)).toNat = base)
    (zero : Denotes env G offset fun _ => 0) (count : Nat) :
    ∀ (k : Nat) {S : SymRegs} {r : Regs}, S.Describes env r → G.Le S.graph →
      (SymOp.sloadFrom view offset dst low high delta k count S).1.Describes env
        (r.setAll ((List.range' k count).map fun k =>
          .s (dst + k) ((env.globalAt view.final).read (base + (delta + 4 * k))))) ∧
      S.graph.Le (SymOp.sloadFrom view offset dst low high delta k count S).1.graph := by
  induction count with
  | zero => intro k S r h _; exact ⟨h, .refl _⟩
  | succ count ih =>
    intro k S r h le
    have value := node3_runs (r := r) (op := .readGlobal view.final (delta + 4 * k)) hx hy zero S h le
    have word : Denotes env
        (node (.readGlobal view.final (delta + 4 * k)) [low, high, offset] S).1.graph
        (node (.readGlobal view.final (delta + 4 * k)) [low, high, offset] S).2
        fun _ => (env.globalAt view.final).read (base + (delta + 4 * k)) :=
      value.post.congr fun lane => by
        simp only [Op.eval, same, BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat, Nat.zero_mod,
          Nat.add_zero]
    have written := Write.apply_sound value.describes (.s (dst := dst + k) word)
    have rest := ih (k + 1) written.1 ((le.trans value.le).trans written.2)
    rw [List.range'_succ, List.map_cons]
    exact ⟨rest.1, (value.le.trans written.2).trans rest.2⟩

theorem deliverTo_sound {condition : Id} {mask : Lanes Bool} (dst : VReg) {G : Graph}
    (enabled : Denotes env G condition fun lane => flag mask[lane]) :
    ∀ (values : List Id) (k : Nat) {S : SymRegs} {r : Regs}, (∀ id ∈ values, id < G.size) →
      S.Describes env r → G.Le S.graph →
      let S' := (SymOp.deliverTo condition values (dst + k) S).1
      S'.Describes env (r.setAll ((values.zipIdx k).map fun entry => .v (dst + entry.2) mask
        (Vector.ofFn (G.value env entry.1)))) ∧ S.graph.Le S'.graph
  | [], _, _, _, _, h, _ => ⟨h, .refl _⟩
  | id :: rest, k, S, r, bound, h, le => by
    have here : Denotes env G id (G.value env id) := ⟨bound id (by simp), rfl⟩
    have written := Write.apply_sound (write := .v (dst + k) condition id) h
      (.v (value := Vector.ofFn (G.value env id)) (enabled.mono le)
        ((here.mono le).congr fun lane => by simp))
    have others := deliverTo_sound dst enabled rest (k + 1)
      (fun id member => bound id (List.mem_cons_of_mem _ member)) written.1 (le.trans written.2)
    exact ⟨others.1, written.2.trans others.2⟩

theorem zipIdx_range {α β : Type} (f : Nat → α) (g : α × Nat → β) (count : Nat) :
    (((List.range count).map f).zipIdx.map g) = (List.range' 0 count).map fun k => g (f k, k) := by
  rw [← List.range_eq_range']
  apply List.ext_getElem
  · simp
  · intro n _ _; simp

/-- The condition that a mask of an operation enables the lane. -/
theorem laneBit_runs {r : Regs} {G : Graph} {low high : Id} (bound : ∀ id ∈ [low, high], id < G.size)
    (uniform : ∀ id ∈ [low, high], ∀ lane, G.value env id lane = G.value env id 0) :
    Runs env r G (node .laneBit [low, high]) fun G' id =>
      Denotes env G' id fun lane => flag (laneMask env G low high)[lane] :=
  (node2_runs ⟨bound low (by simp), rfl⟩ ⟨bound high (by simp), rfl⟩).weaken fun _ _ h =>
    h.congr fun lane => by
      simp only [Op.eval, uniform low (by simp) lane, uniform high (by simp) lane, laneMask]

theorem bload_complete {S : SymRegs} {r : Regs} (h : S.Describes env r) {target : AMDGPU.Target} {dst : VReg}
    {offset : Id} {delta : Nat} (bound : offset < S.graph.size) (view : View) :
    ((SymOp.bload target dst offset delta).complete view S).1.Describes env (r.setAll
      (((SymOp.bload target dst offset delta).denote env S.graph).writes (env.memory view))) ∧
        S.graph.Le ((SymOp.bload target dst offset delta).complete view S).1.graph := by
  have used : Denotes env S.graph offset (S.graph.value env offset) :=
    ⟨bound, rfl⟩
  have loaded : Runs env r S.graph (do
      let all ← lit 1
      let lower ← node (.readBytes target view.lds delta false) [offset]
      let upper ← node (.readBytes target view.lds delta true) [offset]
      pure [Write.v dst all lower, Write.v (dst + 1) all upper]) fun G' writes =>
        List.Forall₂ (WriteIs env G') writes (((SymOp.bload target dst offset delta).denote env
          S.graph).writes (env.memory view)) :=
    .bind (lit_runs _) fun _ _ _ one => .bind (node1_runs (by known)) fun _ _ _ lower =>
      .bind (node1_runs (by known)) fun _ _ _ upper => .pure fun G' _ => by
        have all : Denotes env G' _ fun lane => flag Pending.allLanes[lane] :=
          (one.mono (by extends)).congr fun lane => by simp [Pending.allLanes, flag]
        exact .cons (.v all ((lower.mono (by extends)).congr fun _ => rfl))
          (.cons (.v all ((upper.mono (by extends)).congr fun _ => rfl)) .nil)
  have outcome := loaded S h (.refl _)
  have written := applyAll_sound outcome.describes outcome.post
  exact ⟨written.1, outcome.le.trans written.2⟩

/-- Completing a symbolic operation does the register writes of the operation. -/
theorem SymOp.complete_sound {S : SymRegs} {r : Regs} (h : S.Describes env r) {op : SymOp}
    {pending : Pending} (is : OpIs env S.graph op pending) (view : View) :
    (op.complete view S).1.Describes env (r.setAll (pending.writes (env.memory view))) ∧
      S.graph.Le (op.complete view S).1.graph := by
  obtain ⟨bound, uniform, rfl⟩ := is
  cases op with
  | sload dst low high delta count =>
    have zero := lit_runs (env := env) (r := r) (G := S.graph) 0 S h (.refl _)
    have denotes : ∀ id ∈ [low, high], Denotes env S.graph id (S.graph.value env id) :=
      fun id member => ⟨bound id member, rfl⟩
    have all := sloadFrom_sound (base := (pair (S.graph.value env low 0)
      (S.graph.value env high 0)).toNat) view delta dst ((denotes low (by simp)).mono zero.le)
      ((denotes high (by simp)).mono zero.le) (fun lane => by
        rw [uniform low (by simp [SymOp.scalars]), uniform high (by simp [SymOp.scalars])])
      zero.post count 0 zero.describes (.refl _)
    refine ⟨?_, zero.le.trans all.2⟩
    simp only [SymOp.denote, Pending.writes, Pending.spills, Pending.regWrites, List.nil_append,
      zipIdx_range]
    exact all.1
  | vload dst low high address deltas =>
    simp only [SymOp.ids, List.mem_cons, forall_eq_or_imp] at bound
    have condition := laneBit_runs (r := r) (by simp [bound.1, bound.2.1]) uniform S h (.refl _)
    have unfolded : (SymOp.vload dst low high address deltas).complete view S =
        SymOp.loadFrom view (node .laneBit [low, high] S).2 address deltas dst
          (node .laneBit [low, high] S).1 := rfl
    rw [unfolded]
    generalize node .laneBit [low, high] S = result at condition
    obtain ⟨S', id⟩ := result
    have same (delta : Nat) (lane : Fin 64) :
        address.byte? env S'.graph delta lane = address.byte? env S.graph delta lane :=
      Address.byte?_congr (fun id member => condition.le.value env id (bound.2.2 id member)) delta lane
    have all := loadFrom_sound (address := address) view dst
      (fun id member => lt_of_lt_of_le (bound.2.2 id member) condition.le.size) condition.post
      deltas 0 condition.describes (.refl _)
    refine ⟨?_, condition.le.trans all.2⟩
    have writes : ((SymOp.vload dst low high address deltas).denote env S.graph).writes
        (env.memory view) = deltas.zipIdx.map fun entry => .v (dst + entry.2)
          (laneMask env S.graph low high) (Vector.ofFn fun lane => ((address.byte? env S'.graph
            entry.1 lane).map (env.memory view address.space).read).getD 0) := by
      simp only [SymOp.denote, Pending.writes, Pending.spills, Pending.regWrites, List.nil_append,
        List.zipIdx_map, List.map_map, same]
      refine List.map_congr_left fun entry _ => ?_
      refine congrArg (RegWrite.v _ _) (Vector.ext fun n lt => ?_)
      simp only [Vector.getElem_map, Vector.getElem_ofFn, Prod.map]
    rw [writes]
    exact all.1
  | deliver dst low high values =>
    simp only [SymOp.ids, List.mem_cons, forall_eq_or_imp] at bound
    have condition := laneBit_runs (r := r) (by simp [bound.1, bound.2.1]) uniform S h (.refl _)
    have unfolded : (SymOp.deliver dst low high values).complete view S =
        SymOp.deliverTo (node .laneBit [low, high] S).2 values dst
          (node .laneBit [low, high] S).1 := rfl
    rw [unfolded]
    generalize node .laneBit [low, high] S = result at condition
    obtain ⟨S', id⟩ := result
    have all := deliverTo_sound dst condition.post values 0
      (fun id member => lt_of_lt_of_le (bound.2.2 id member) condition.le.size) condition.describes
      (.refl _)
    refine ⟨?_, condition.le.trans all.2⟩
    have writes : ((SymOp.deliver dst low high values).denote env S.graph).writes
        (env.memory view) = values.zipIdx.map fun entry => .v (dst + entry.2)
          (laneMask env S.graph low high) (Vector.ofFn (S'.graph.value env entry.1)) := by
      simp only [SymOp.denote, Pending.writes_deliver, List.zipIdx_map, List.map_map]
      refine List.map_congr_left fun entry member => ?_
      have used := bound.2.2 entry.1 (List.fst_mem_of_mem_zipIdx member)
      simp only [Function.comp_apply, Prod.map, condition.le.value env entry.1 used]
      rfl
    rw [writes]
    exact all.1
  | tload target dst offset delta =>
    have used : Denotes env S.graph offset (S.graph.value env offset) :=
      ⟨bound offset (by simp [SymOp.ids]), rfl⟩
    have loaded : Runs env r S.graph (do
        let all ← lit 1
        let lower ← node (.readTransposed target view.lds delta false) [offset]
        let upper ← node (.readTransposed target view.lds delta true) [offset]
        pure [Write.v dst all lower, Write.v (dst + 1) all upper]) fun G' writes =>
          List.Forall₂ (WriteIs env G') writes (((SymOp.tload target dst offset delta).denote env
            S.graph).writes (env.memory view)) :=
      .bind (lit_runs _) fun _ _ _ one => .bind (node1_runs (by known)) fun _ _ _ lower =>
        .bind (node1_runs (by known)) fun _ _ _ upper => .pure fun G' _ => by
          have all : Denotes env G' _ fun lane => flag Pending.allLanes[lane] :=
            (one.mono (by extends)).congr fun lane => by simp [Pending.allLanes, flag]
          exact .cons (.v all ((lower.mono (by extends)).congr fun _ => rfl))
            (.cons (.v all ((upper.mono (by extends)).congr fun _ => rfl)) .nil)
    have outcome := loaded S h (.refl _)
    have written := applyAll_sound outcome.describes outcome.post
    exact ⟨written.1, outcome.le.trans written.2⟩
  | bload target dst offset delta => exact bload_complete h (bound offset (by simp [SymOp.ids])) view
  | store => exact ⟨h, .refl _⟩
  | nstore => exact ⟨h, .refl _⟩
  | rmw => exact ⟨h, .refl _⟩
  | nload form dst low high address delta old =>
    simp only [SymOp.ids, List.mem_cons, forall_eq_or_imp] at bound
    have hold : Denotes env S.graph old (S.graph.value env old) := ⟨bound.2.2.1, rfl⟩
    have loaded : Runs env r S.graph (do
        let mask ← node .laneBit [low, high]
        let bits ← address.load view delta
        let value ← node (.lanes (.narrow form)) [bits, old]
        pure [Write.v dst mask value]) fun G' writes =>
          List.Forall₂ (WriteIs env G') writes (((SymOp.nload form dst low high address delta
            old).denote env S.graph).writes (env.memory view)) :=
      .bind (laneBit_runs (by simp [bound.1, bound.2.1]) uniform) fun G1 _ le enabled =>
        .bind (Address.load_runs (fun id member => lt_of_lt_of_le (bound.2.2.2 id member) le.size) view
          delta) fun _ _ _ bits => .bind (node2_runs bits (by known)) fun _ _ _ value =>
        .pure fun G' _ => .cons (.v (by known) ((value.mono (by extends)).congr fun lane => by
          simp only [Op.eval, List.map, LaneOp.eval, Fin.getElem_fin, Vector.getElem_ofFn,
            Address.byte?_congr fun id member => le.value env id (bound.2.2.2 id member)])) .nil
    have outcome := loaded S h (.refl _)
    have written := applyAll_sound outcome.describes outcome.post
    exact ⟨written.1, outcome.le.trans written.2⟩

end Loads

theorem OpIs.space {env : Env} {G : Graph} {op : SymOp} {pending : Pending}
    (h : OpIs env G op pending) (global : op.isGlobal = true) : pending.usesLds = false := by
  obtain ⟨_, _, rfl⟩ := h
  cases op with
  | vload _ _ _ address => cases address <;> first | rfl | cases global
  | store _ _ address => cases address <;> first | rfl | cases global
  | nload _ _ _ _ address => cases address <;> first | rfl | cases global
  | nstore _ _ _ address => cases address <;> first | rfl | cases global
  | rmw _ _ _ address => cases address <;> first | rfl | cases global
  | tload | bload => cases global
  | _ => rfl

/-- No operation of a symbolic run loads into LDS, so its stores are known when it is issued. -/
theorem SymOp.puts_eq (env : Env) (G : Graph) (op : SymOp) (global : Memory) (space : Space) :
    (op.denote env G).puts global space = (op.denote env G).stores space := by
  cases op <;> rfl

theorem SymOp.placed_eq (env : Env) (G : Graph) (op : SymOp) (space : Space) :
    (op.denote env G).placed space = (op.denote env G).stores space := by
  cases op <;> rfl

/-- An atomic operation stores nothing that a plan has to know. -/
theorem SymOp.late_stores {env : Env} {G : Graph} {op : SymOp} (late : (op.denote env G).isLate = true)
    {space : Space} {byte : Nat} : ¬(op.denote env G).StoresAt space byte := by
  rintro ⟨entry, member, -⟩
  cases op <;> first | (cases late; done) | exact absurd member List.not_mem_nil

theorem OpIs.dest {env : Env} {G : Graph} {op : SymOp} {pending : Pending}
    (h : OpIs env G op pending) : DestIs env G op.dest pending := by
  have lds : op.dest.lds = bif op.isGlobal then .none else .known op := by cases op <;> rfl
  constructor
  case lds =>
    rw [lds]
    cases global : op.isGlobal
    · exact ⟨h.bound, h.eq⟩
    · exact h.space global
  case scratch =>
    obtain ⟨_, _, rfl⟩ := h
    cases op with
    | deliver => exact fun _ => ⟨_, _, _, rfl⟩
    | _ => exact nofun
  all_goals
    obtain ⟨_, _, rfl⟩ := h
    cases op <;>
      simp [SymOp.dest, SymOp.denote, Pending.vregs, Pending.sregs, Dest.registers, Pending.cache,
        List.range_succ]
    try split <;> rfl

theorem DestIs.mono {env : Env} {G G' : Graph} (le : G.Le G') {dest : Dest} {op : Pending}
    (h : DestIs env G dest op) : DestIs env G' dest op where
  vregs := h.vregs
  sregs := h.sregs
  scalar := h.scalar
  lds := by
    have known := h.lds
    split at known
    · exact known
    · exact ⟨fun id used => lt_of_lt_of_le (known.1 id used) le.size,
        (SymOp.denote_congr fun id used => le.value env id (known.1 id used)).trans known.2⟩
    · trivial
  scratch := h.scratch

theorem OpIs.load {env : Env} {G : Graph} {op : SymOp} {pending : Pending}
    (h : OpIs env G op pending) (load : op.isLoad = true) (space : Space) :
    pending.written space = [] ∧ pending.isLate = false := by
  obtain ⟨_, _, rfl⟩ := h
  cases op <;> first | exact ⟨rfl, rfl⟩ | cases load

/-- An operation that stores writes no register. -/
theorem Pending.registers_of_writes {op : Pending} {space : Space} {byte : Nat}
    (h : op.StoresAt space byte) : op.vregs = [] ∧ op.sregs = [] := by
  obtain ⟨entry, member, _⟩ := h
  cases op <;> first | exact ⟨rfl, rfl⟩ | cases member

theorem Dest.hazard_eq (dest : Dest) (instr : Instr) : dest.hazard instr =
    dest.registers.any ((bif dest.vector then instr.vregs else instr.sregs).contains ·) := by
  unfold Dest.hazard
  rw [force_eq]
  generalize (bif dest.vector then instr.vregs else instr.sregs) = accessed
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true, Nat.ble_eq, blt_iff,
    Dest.registers, List.mem_map, List.mem_range, List.contains_iff_mem]
  constructor
  · rintro ⟨-, reg, member, low, high⟩
    exact ⟨reg, ⟨reg - dest.first, by omega, by omega⟩, member⟩
  · rintro ⟨reg, ⟨k, lt, rfl⟩, member⟩
    exact ⟨by rw [Bool.eq_false_iff, ne_eq, beq_iff]; omega, _, member, by omega, by omega⟩

namespace Outstanding

variable {env : Env} {G : Graph}

theorem mono {G' : Graph} {older : Bool} {dests : List Dest} {ops : List Pending} (le : G.Le G')
    (h : Outstanding env G older dests ops) : Outstanding env G' older dests ops := by
  obtain ⟨before, after, eq, all, old, free⟩ := h
  exact ⟨before, after, eq, all.imp fun _ _ is => is.mono le, old, free⟩

theorem nil : Outstanding env G false [] [] := ⟨[], [], rfl, .nil, fun _ => rfl, by simp⟩

theorem empty {ops : List Pending} (h : Outstanding env G false [] ops) : ops = [] := by
  obtain ⟨before, after, rfl, dests, old, _⟩ := h
  cases dests
  simp [old rfl]

theorem push {older : Bool} {dests : List Dest} {ops : List Pending}
    (h : Outstanding env G older dests ops) {dest : Dest} {op : Pending} (is : DestIs env G dest op) :
    Outstanding env G older (dests ++ [dest]) (ops ++ [op]) := by
  obtain ⟨before, after, rfl, all, old, free⟩ := h
  exact ⟨before, after ++ [op], by simp, List.rel_append all (.cons is .nil), old, free⟩

theorem clear {older : Bool} {dests : List Dest} {ops : List Pending}
    (h : Outstanding env G older dests ops) {instr : Instr} (none : dests.any (·.hazard instr) = false) :
    ∀ op ∈ ops, op.hazard instr = false := by
  obtain ⟨before, after, rfl, all, _, free⟩ := h
  intro op member
  rcases List.mem_append.mp member with member | member
  · simp [Pending.hazard, free op member]
  · induction all with
    | nil => cases member
    | @cons dest op' dests after is _ ih =>
      simp only [List.any_cons, Bool.or_eq_false_iff] at none
      rcases List.mem_cons.mp member with rfl | member
      · have := none.1
        rw [Dest.hazard_eq] at this
        unfold Pending.hazard
        rw [is.vregs, is.sregs]
        cases kind : dest.vector <;> simpa [kind] using this
      · exact ih none.2 (List.mem_append_right _ member) member

theorem forall₂_left {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β} (h : List.Forall₂ R l l') {b : β}
    (member : b ∈ l') : ∃ a ∈ l, R a b := by
  induction h with
  | nil => cases member
  | cons first _ ih =>
    rcases List.mem_cons.mp member with rfl | member
    · exact ⟨_, List.mem_cons_self, first⟩
    · obtain ⟨a, listed, related⟩ := ih member
      exact ⟨a, List.mem_cons_of_mem _ listed, related⟩

/-- If the run issues a scratch load, no outstanding operation of the vector queue keeps the machine from it. -/
theorem unblocked {older : Bool} {dests : List Dest} {ops : List Pending} (h : Outstanding env G older dests ops)
    {count dst slot : Nat} (none : dests.any (·.blocks (.scratchLoad count dst slot)) = false) :
    ∀ op ∈ ops, op.blocks (.scratchLoad count dst slot) = false := by
  have weaker {op : Pending} {instr : Instr} (none : op.hazard instr = false) : op.blocks instr = false := by
    unfold Pending.blocks
    split
    · rw [Pending.hazard, Bool.or_eq_false_iff] at none
      rw [List.any_eq_false] at none ⊢
      exact fun reg member reads => none.1 reg member (by
        simp only [Instr.vregs, List.contains_iff_mem, List.mem_append] at reads ⊢
        exact .inr reads)
    · exact none
  obtain ⟨before, after, rfl, all, _, free⟩ := h
  intro op member
  rcases List.mem_append.mp member with member | member
  · exact weaker (by simp [Pending.hazard, free op member])
  · obtain ⟨dest, listed, is⟩ := forall₂_left all member
    have none := List.any_eq_false.mp none dest listed
    rw [Bool.not_eq_true, Dest.blocks] at none
    cases kind : dest.scratch && (dst + count).ble scratchReg
    · rw [kind, Bool.cond_false] at none
      refine weaker ?_
      rw [Dest.hazard_eq] at none
      unfold Pending.hazard
      rw [is.vregs, is.sregs]
      cases vector : dest.vector <;> simpa [vector] using none
    · rw [kind, Bool.cond_true] at none
      rw [Bool.and_eq_true] at kind
      obtain ⟨first, mask, values, rfl⟩ := is.scratch kind.1
      have vector : dest.vector = true := by
        cases vector : dest.vector
        · exact absurd (is.scalar.mpr vector) (by simp [Pending.cache])
        · rfl
      have same : (Instr.scratchLoad count dst slot).loadKind? = some .scratch :=
        ite_eq_left (Nat.le_of_ble_eq_true kind.2)
      rw [Pending.blocks, same, ite_eq_left ⟨rfl, rfl⟩, is.vregs, vector]
      exact none

theorem forall₂_drop {α β : Type} {R : α → β → Prop} : ∀ (n : Nat) {l : List α} {l' : List β},
    List.Forall₂ R l l' → List.Forall₂ R (l.drop n) (l'.drop n)
  | 0, _, _, h => h
  | _ + 1, _, _, .nil => .nil
  | n + 1, _, _, .cons _ h => forall₂_drop n h

theorem kept {older : Bool} {dests : List Dest} {ops : List Pending}
    (h : Outstanding env G older dests ops) (limit : Option Nat) :
    Outstanding env G (keptDests limit older dests).2 (keptDests limit older dests).1
      (Plan.kept limit ops) := by
  cases limit with
  | none => exact h
  | some count =>
    obtain ⟨before, after, rfl, all, old, free⟩ := h
    have length := all.length_eq
    simp only [keptDests, Plan.kept]
    cases few : count.ble dests.length
    · have few : dests.length < count := by
        rw [Bool.eq_false_iff, ne_eq, Nat.ble_eq] at few; omega
      rw [Bool.cond_false]
      refine ⟨before.drop ((before ++ after).length - count), after, ?_, all, ?_, ?_⟩
      · rw [List.drop_append_of_le_length]
        rw [List.length_append]; omega
      · intro none; simp [old none]
      · exact fun op member => free op (List.mem_of_mem_drop member)
    · have few : count ≤ dests.length := Nat.ble_eq.mp few
      rw [Bool.cond_true]
      refine ⟨[], after.drop (dests.length - count), ?_, forall₂_drop _ all, fun _ => rfl, by simp⟩
      rw [List.length_append, show before.length + after.length - count =
        before.length + (dests.length - count) by omega, List.drop_length_add_append]
      rfl

theorem ordered_length {dests : List Dest} {ops : List Pending} (h : List.Forall₂ (DestIs env G) dests ops) :
    (ordered ops).length = (dests.filter (·.vector)).length := by
  induction h with
  | nil => rfl
  | @cons dest op dests ops is _ ih =>
    unfold ordered at ih ⊢
    cases kind : dest.vector
    · have : op.cache = .scalar := is.scalar.mpr kind
      simp [kind, this, ih]
    · have : op.cache ≠ .scalar := fun scalar => by simp [is.scalar.mp scalar] at kind
      simp [kind, this, ih]

theorem atMost_is (count : Nat) {dests : List Dest} {ops : List Pending}
    (h : List.Forall₂ (DestIs env G) dests ops) :
    List.Forall₂ (DestIs env G) (atMost count dests) (keptAtMost count ops) := by
  induction h with
  | nil => exact .nil
  | @cons dest op dests ops is others ih =>
    have same : behind op ops = bif dest.vector then (dests.filter (·.vector)).length else 0 := by
      unfold behind
      cases kind : dest.vector
      · rw [ite_eq_left (is.scalar.mpr kind)]; rfl
      · rw [ite_eq_right fun scalar => by simp [is.scalar.mp scalar] at kind, ordered_length others]
        rfl
    simp only [atMost, keptAtMost, same]
    generalize (bif dest.vector then (dests.filter (·.vector)).length else 0) = later
    by_cases few : later < count
    · rw [ite_eq_left few, blt_iff.mpr few]
      exact .cons is ih
    · rw [ite_eq_right few, blt_eq_false.mpr (Nat.not_lt.mp few)]
      exact ih

theorem keptAtMost_append (count : Nat) (after : List Pending) : ∀ before : List Pending,
    ∃ left, keptAtMost count (before ++ after) = left ++ keptAtMost count after ∧
      (∀ op ∈ left, op ∈ before) ∧ (count = 0 → left = [])
  | [] => ⟨[], rfl, by simp, fun _ => rfl⟩
  | op :: rest => by
    obtain ⟨left, eq, subset, none⟩ := keptAtMost_append count after rest
    simp only [List.cons_append, keptAtMost]
    split
    · rename_i few
      refine ⟨op :: left, by rw [eq]; rfl, ?_, fun zero => by omega⟩
      intro op' member
      rcases List.mem_cons.mp member with rfl | member
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (subset op' member)
    · exact ⟨left, eq, fun op' member => List.mem_cons_of_mem _ (subset op' member), none⟩

theorem keptLgkm {older : Bool} {dests : List Dest} {ops : List Pending}
    (h : Outstanding env G older dests ops) (limit : Option Nat) :
    Outstanding env G (keptLgkmDests limit older dests).2 (keptLgkmDests limit older dests).1
      (Plan.keptLgkm limit ops) := by
  cases limit with
  | none => exact h
  | some count =>
    obtain ⟨before, after, rfl, all, old, free⟩ := h
    obtain ⟨left, eq, subset, none⟩ := keptAtMost_append count after before
    refine ⟨left, _, eq, atMost_is count all, fun fresh => ?_, fun op member => free op (subset op member)⟩
    simp only [keptLgkmDests, Bool.cond_eq_ite, beq_iff] at fresh
    split at fresh
    · rename_i zero; exact none zero
    · have empty := old fresh
      subst empty
      exact List.eq_nil_iff_forall_not_mem.mpr fun op member => absurd (subset op member)
        List.not_mem_nil

/-- With every store covered by a wait, an outstanding operation writes registers. -/
theorem no_store {dests : List Dest} {ops : List Pending} (h : Outstanding env G false dests ops)
    (loads : dests.all (fun dest => !dest.count.beq 0) = true) {op : Pending} (member : op ∈ ops) :
    ¬(op.vregs = [] ∧ op.sregs = []) := by
  obtain ⟨before, after, rfl, all, old, _⟩ := h
  obtain rfl := old rfl
  rw [List.nil_append] at member
  clear old
  induction all with
  | nil => cases member
  | @cons dest op' dests after is _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at loads
    rcases List.mem_cons.mp member with rfl | member
    · have some : dest.registers ≠ [] := by
        have := loads.1
        simp only [Bool.not_eq_true', ← Bool.not_eq_true, beq_iff] at this
        simpa [Dest.registers] using this
      rintro ⟨v, s⟩
      rw [is.vregs] at v
      rw [is.sregs] at s
      cases kind : dest.vector <;> simp [kind, some] at v s
    · exact ih loads.2 member

/-- An outstanding LDS operation is one of those that the list keeps, if no older one remains. -/
theorem lds_known {dests : List Dest} {ops : List Pending} (h : Outstanding env G false dests ops)
    (fresh : dests.any (·.isForgotten) = false)
    {op : Pending} (member : op ∈ ops) (lds : op.usesLds = true) :
    ∃ known ∈ dests.filterMap (·.known), (∀ id ∈ known.ids, id < G.size) ∧ known.denote env G = op := by
  obtain ⟨before, after, rfl, all, old, _⟩ := h
  obtain rfl := old rfl
  rw [List.nil_append] at member
  clear old
  induction all with
  | nil => cases member
  | @cons dest op' dests after is _ ih =>
    rcases List.mem_cons.mp member with rfl | member
    · have known := is.lds
      split at known <;> rename_i eq
      · rw [lds] at known; cases known
      · exact ⟨_, List.mem_filterMap.mpr ⟨dest, List.mem_cons_self, by rw [Dest.known, eq]⟩, known⟩
      · simp [Dest.isForgotten, eq] at fresh
    · obtain ⟨known, listed, rest⟩ := ih (by simp_all) member
      obtain ⟨dest', inside, eq⟩ := List.mem_filterMap.mp listed
      exact ⟨known, List.mem_filterMap.mpr ⟨dest', List.mem_cons_of_mem _ inside, eq⟩, rest⟩

/-- The kept LDS operations use nodes of the graph. -/
theorem lds_bounded {older : Bool} {dests : List Dest} {ops : List Pending}
    (h : Outstanding env G older dests ops) :
    ∀ known ∈ dests.filterMap (·.known), ∀ id ∈ known.ids, id < G.size := by
  obtain ⟨_, _, rfl, all, _, _⟩ := h
  induction all with
  | nil => simp
  | @cons dest op dests after is _ ih =>
    intro known listed
    obtain ⟨dest', inside, eq⟩ := List.mem_filterMap.mp listed
    rcases List.mem_cons.mp inside with rfl | inside
    · have found := is.lds
      unfold Dest.known at eq
      split at eq <;> cases eq
      rename_i same
      rw [same] at found
      exact found.1
    · exact ih known (List.mem_filterMap.mpr ⟨dest', inside, eq⟩)

end Outstanding

variable {Group : Type} {waves : Nat}

theorem Env.Matches.view {env : Env} {P : Plan Group waves} {g : Group} (h : env.Matches P g)
    (interval : Nat) : env.memory ⟨interval, false⟩ = P.view g (env.start + interval) := by
  funext space
  cases space
  · exact h.global
  · exact congrFun h.lds _

theorem Env.Matches.target {env : Env} {P : Plan Group waves} {g : Group} (h : env.Matches P g)
    (interval : Nat) : env.memory ⟨interval, true⟩ = P.target g (env.start + interval) := by
  funext space
  cases space
  · exact h.final
  · exact congrFun h.lds _

theorem Bounded.mono {G G' : Graph} {events : List Event} (h : Bounded G events) (le : G.Le G') :
    Bounded G' events :=
  fun event member id used => lt_of_lt_of_le (h event member id used) le.size

theorem Bounded.append {G : Graph} {first rest : List Event} (h : Bounded G first)
    (h' : Bounded G rest) : Bounded G (first ++ rest) :=
  fun event member => (List.mem_append.mp member).elim (h event) (h' event)

theorem Event.holds_congr {P : Plan Group waves} {access : Access} {g : Group} {i : Fin waves}
    {env : Env} {G G' : Graph} (le : G.Le G') {event : Event} (bound : ∀ id ∈ event.ids, id < G.size) :
    event.Holds P access g i env G' ↔ event.Holds P access g i env G := by
  cases event with
  | access interval op =>
    simp only [Event.Holds, SymOp.denote_congr fun id member => le.value env id (bound id member)]
  | update interval op =>
    simp only [Event.Holds, SymOp.denote_congr fun id member => le.value env id (bound id member)]
  | readback interval op stores =>
    have same : op.denote env G' = op.denote env G := SymOp.denote_congr fun id member =>
      le.value env id (bound id (List.mem_append_left _ member))
    have stored : ∀ entry ∈ stores, entry.2.denote env G' = entry.2.denote env G :=
      fun entry listed => SymOp.denote_congr fun id member => le.value env id
        (bound id (List.mem_append_right _ (List.mem_flatMap.mpr ⟨entry, listed, member⟩)))
    have written : ∀ interval space byte,
        (∃ entry ∈ stores, (space = .lds → entry.1 = interval) ∧
          (entry.2.denote env G').StoresAt space byte) ↔
        ∃ entry ∈ stores, (space = .lds → entry.1 = interval) ∧
          (entry.2.denote env G).StoresAt space byte := fun interval space byte =>
      exists_congr fun entry => and_congr_right fun listed => by rw [stored entry listed]
    simp only [Event.Holds, ReadableFrom, same, written]
  | check required => exact Check.holds_congr le bound
  | decided condition taken =>
    simp only [Event.Holds, le.value env condition (bound _ (by simp [Event.ids]))]
  | unwaited pc interval older ops =>
    refine and_congr_right fun _ => forall₂_congr fun op listed => ?_
    rw [SymOp.denote_congr fun id member => le.value env id
      (bound id (List.mem_flatMap.mpr ⟨op, listed, member⟩))]

theorem operations_congr {env : Env} {G G' : Graph} (le : G.Le G') {events : List Event}
    (bound : Bounded G events) : operations env G' events = operations env G events := by
  refine List.filterMap_congr fun event member => ?_
  cases event with
  | access interval op =>
    simp only [SymOp.denote_congr fun id used => le.value env id (bound _ member id used)]
  | update interval op =>
    simp only [SymOp.denote_congr fun id used => le.value env id (bound _ member id used)]
  | readback interval op stores =>
    simp only [SymOp.denote_congr fun id used => le.value env id
      (bound _ member id (List.mem_append_left _ used))]
  | _ => rfl

theorem operations_append (env : Env) (G : Graph) (first rest : List Event) :
    operations env G (first ++ rest) = operations env G first ++ operations env G rest :=
  List.filterMap_append ..

/-- What evaluation decides about a check is correct. -/
theorem Check.decided_sound {env : Env} {G : Graph} (wf : G.Wf) {check : Check}
    (bound : ∀ id ∈ check.ids, id < G.size) (ok : check.decided G = true) : check.Holds env G := by
  have consistent := wf.consistent env
  cases check with
  | raw word1 word3 =>
    change rawBuffer G word1 word3 = true at ok
    unfold rawBuffer at ok
    split at ok
    · rename_i value eq
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff, Nat.ble_eq] at ok
      have small : (G.value env word1 0).toNat < 2 ^ 30 :=
        (Simplify.width_sound consistent 0 Simplify.analysisDepth word1).trans_le
          (Nat.pow_le_pow_right (by omega) ok.2)
      constructor
      · apply BitVec.eq_of_toNat_eq
        rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt small]
        rfl
      · rw [consistent.const eq]
        exact ok.1
    · cases ok
  | full low high =>
    change Simplify.allLanes G low high = true at ok
    unfold Simplify.allLanes at ok
    split at ok
    · rename_i a b ha hb
      simp only [Bool.and_eq_true, beq_iff] at ok
      simp only [Check.Holds, consistent.const ha, consistent.const hb, ok.1, ok.2]
      decide
    · cases ok
  | aligned low high offset delta align =>
    simp only [Check.decided, Bool.and_eq_true, beq_iff] at ok
    intro lane _
    have zeros := (Simplify.lowZeros_sound consistent lane Simplify.analysisDepth offset).2
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add ((Nat.dvd_of_mod_eq_zero ok.2).trans zeros)
      (Nat.dvd_of_mod_eq_zero ok.1))

theorem openChecks_bounded {G : Graph} : ∀ {checks : List Check}, ChecksIn G checks →
    Bounded G (openChecks G checks)
  | [], _ => by simp [openChecks, Bounded]
  | check :: rest, bound => by
    have others := openChecks_bounded fun check member => bound check (List.mem_cons_of_mem _ member)
    unfold openChecks
    cases check.decided G
    · intro event member id used
      rcases List.mem_cons.mp member with rfl | member
      · exact bound check (by simp) id used
      · exact others event member id used
    · exact others

theorem openChecks_operations (env : Env) (G : Graph) : ∀ checks,
    operations env G (openChecks G checks) = []
  | [] => rfl
  | check :: rest => by
    unfold openChecks
    cases check.decided G <;> exact openChecks_operations env G rest

/-- The checks hold if the ones left open do. -/
theorem openChecks_sound {P : Plan Group waves} {access : Access} {g : Group} {i : Fin waves}
    {env : Env} {G : Graph} (wf : G.Wf) : ∀ {checks : List Check}, ChecksIn G checks →
      (∀ event ∈ openChecks G checks, event.Holds P access g i env G) →
      ∀ check ∈ checks, check.Holds env G
  | [], _, _ => by simp
  | first :: rest, bound, holds => by
    have inside : ChecksIn G rest := fun check member => bound check (List.mem_cons_of_mem _ member)
    unfold openChecks at holds
    intro check member
    cases known : first.decided G
    · rw [known, Bool.cond_false] at holds
      rcases List.mem_cons.mp member with rfl | member
      · exact holds (.check check) (by simp)
      · exact openChecks_sound wf inside (fun event used => holds event
          (List.mem_cons_of_mem _ used)) check member
    · rw [known, Bool.cond_true] at holds
      rcases List.mem_cons.mp member with rfl | member
      · exact Check.decided_sound wf (bound check (by simp)) known
      · exact openChecks_sound wf inside holds check member

theorem Jump.resolve_sound {P : Plan Group waves} {access : Access} {g : Group} {i : Fin waves}
    {env : Env} {G : Graph} (wf : G.Wf) {target : Jump} {pc pc' : Nat} {decisions rest : List Bool}
    {events : List Event} (is : JumpIs env G target pc)
    (found : target.resolve G decisions = some (pc', rest, events)) : Bounded G events ∧
      operations env G events = [] ∧ ((∀ event ∈ events, event.Holds P access g i env G) → pc' = pc) := by
  cases is with
  | pc =>
    simp only [Jump.resolve, Option.some.injEq, Prod.mk.injEq] at found
    obtain ⟨rfl, rfl, rfl⟩ := found
    exact ⟨by simp [Bounded], rfl, fun _ => rfl⟩
  | @branch condition yes no _ value h jump =>
    simp only [Jump.resolve] at found
    split at found
    · rename_i c eq
      simp only [Option.some.injEq, Prod.mk.injEq] at found
      obtain ⟨rfl, rfl, rfl⟩ := found
      refine ⟨by simp [Bounded], rfl, fun _ => ?_⟩
      have same : flag value = BitVec.ofNat 32 c := by
        have := congrFun ((wf.consistent env).const eq) 0
        rwa [h.eq] at this
      have nat := congrArg BitVec.toNat same
      rw [BitVec.toNat_ofNat] at nat
      rw [← nat, jump]
      cases value <;> rfl
    · split at found
      · cases found
      · rename_i taken others
        simp only [Option.some.injEq, Prod.mk.injEq] at found
        obtain ⟨rfl, rfl, rfl⟩ := found
        refine ⟨by simpa [Bounded, Event.ids] using h.bound, rfl, fun holds => ?_⟩
        have := holds _ (List.mem_singleton_self _)
        simp only [Event.Holds, h.eq, Simplify.flag_ne_zero] at this
        subst this
        rw [jump]
        cases value <;> rfl

variable {P : Plan Group waves} {program : Program} {access : Access} {g : Group} {i : Fin waves}

theorem kept_subset (limit : Option Nat) (ops : List Pending) :
    ∀ op ∈ Plan.kept limit ops, op ∈ ops := by
  intro op member
  cases limit with
  | none => exact member
  | some count => exact List.mem_of_mem_drop member

/-- The stores of a point, seen from a graph that extends its graph. -/
theorem SymPoint.Describes.stores_mono {env : Env} {p : SymPoint} {x : Point}
    (h : p.Describes env x) {G : Graph} (le : p.regs.graph.Le G) :
    ∀ entry ∈ p.stores, (∀ id ∈ entry.2.ids, id < G.size) ∧ entry.1 ≤ p.interval ∧
      entry.2.denote env G ∈ x.issued ∧
      (entry.1 = p.interval → entry.2.denote env G ∈ x.recent) := by
  intro entry member
  have old := h.stores entry member
  rw [SymOp.denote_congr fun id used => le.value env id (old.1 id used)]
  exact ⟨fun id used => lt_of_lt_of_le (old.1 id used) le.size, old.2⟩

/-- `Plan.push` for a load that reads the start of the interval, as in `Plan.Next.vm`. -/
def issued (view : Space → Memory) (x : Point) (queue : Queue) (op : Pending) (next : Nat) : Point :=
  let y := { x with
    regs := x.regs.setAll (op.writes view), pc := next
    issued := op :: x.issued, recent := op :: x.recent }
  match queue with
  | .vm => { y with vm := x.vm ++ [op] }
  | .lgkm => { y with lgkm := x.lgkm ++ [op] }
  | .flat => { y with lgkm := x.lgkm ++ [op], flat := op :: x.flat }

/-- Why the plan has a rule for issuing an operation. -/
inductive MayIssue (P : Plan Group waves) (access : Access) (g : Group) (i : Fin waves) (x : Point) :
    (readback : Bool) → Pending → Prop where
  | access {op} (valid : P.OpValid access g i x.interval op) : MayIssue P access g i x false op
  | readback {op} (allowed : op.Allowed access) (load : ∀ space, op.written space = [])
      (reads : ∀ entry ∈ op.reads, ∀ k < op.size, P.Readable g i x op entry.1 (entry.2 + k))
      (plain : op.isLate = false) : MayIssue P access g i x true op
  | update {readback kind writes} (allowed : (Pending.rmw .global kind writes).Allowed access)
      (sums : ∀ entry ∈ writes, P.globalSum entry.1 = some kind) :
      MayIssue P access g i x readback (.rmw .global kind writes)

/-- The symbolic run rejects flat operations. -/
theorem issue_counted {p p' : SymPoint} {track readback : Bool} {S : SymRegs} {queue : Queue}
    {op : SymOp} {next : Nat} {event : Event}
    (ok : p.issue track readback S queue op next = .ok (p', event)) : queue ≠ .flat := by
  rintro rfl
  unfold SymPoint.issue at ok
  simp only [Bool.cond_eq_ite] at ok
  split at ok
  · cases ok
  · split at ok <;> cases ok

/-- A scratch load delivers registers of the private memory. -/
theorem scratch_effect (count dst slot : Nat) (r : Regs) (next : Nat) :
    (Instr.scratchLoad count dst slot).effect r next =
      .memory .vm (.deliver dst r.exec ((List.range count).map (r.block (scratchReg + slot) count))) := rfl

theorem issue_sound {env : Env} (memory : env.Matches P g) {p p' : SymPoint} {x : Point}
    (h : p.Describes env x) {track readback : Bool} {S : SymRegs} (describes : S.Describes env x.regs)
    (le : p.regs.graph.Le S.graph) {queue : Queue} {op : SymOp} {pending : Pending}
    (is : OpIs env S.graph op pending) {next : Nat} {event : Event}
    (ok : p.issue track readback S queue op next = .ok (p', event)) :
    S.graph.Le p'.regs.graph ∧ Bounded S.graph [event] ∧
      operations env S.graph [event] = [(x.interval, pending)] ∧
      p'.Describes env (issued (if readback then P.target g x.interval else P.view g x.interval) x
        queue pending next) ∧
      (event.Holds P access g i env S.graph → MayIssue P access g i x readback pending) := by
  unfold SymPoint.issue at ok
  simp only [Bool.cond_eq_ite] at ok
  split at ok
  · cases ok
  rename_i fits
  split at ok
  · cases ok
  have done := SymOp.complete_sound describes is ⟨p.interval, readback⟩
  have view : env.memory ⟨p.interval, readback⟩ =
      if readback then P.target g x.interval else P.view g x.interval := by
    cases readback
    · simpa [h.interval] using memory.view p.interval
    · simpa [h.interval] using memory.target p.interval
  rw [view] at done
  have stores : ∀ entry ∈ (if (track && !op.isLoad) = true then (p.interval, op) :: p.stores
      else p.stores), (∀ id ∈ entry.2.ids, id < (op.complete ⟨p.interval, readback⟩ S).1.graph.size) ∧
      entry.1 ≤ p.interval ∧
      entry.2.denote env (op.complete ⟨p.interval, readback⟩ S).1.graph ∈ pending :: x.issued ∧
      (entry.1 = p.interval → entry.2.denote env (op.complete ⟨p.interval, readback⟩ S).1.graph ∈
        pending :: x.recent) := by
    have old := h.stores_mono (le.trans done.2)
    have old : ∀ entry ∈ p.stores, _ := fun entry member =>
      And.intro (old entry member).1 (And.intro (old entry member).2.1
        (And.intro (List.mem_cons_of_mem pending (old entry member).2.2.1)
          fun same => List.mem_cons_of_mem pending ((old entry member).2.2.2 same)))
    split
    · intro entry member
      rcases List.mem_cons.mp member with rfl | member
      · have same := (is.mono done.2).eq
        exact ⟨(is.mono done.2).bound, Nat.le_refl _, by simp [same], fun _ => by simp [same]⟩
      · exact old entry member
    · exact old
  have described : p'.Describes env (issued (if readback then P.target g x.interval
      else P.view g x.interval) x queue pending next) ∧
      p'.regs = (op.complete ⟨p.interval, readback⟩ S).1 ∧
      event = if readback then .readback p.interval op p.stores
        else if op.isUpdate then .update p.interval op else .access p.interval op := by
    cases queue
    · dsimp only at ok
      split at ok
      · rename_i global
        cases ok
        refine ⟨{ h with
          regs := done.1, pc := rfl, stores := stores
          vm := (h.vm.mono (le.trans done.2)).push (is.dest.mono done.2)
          lgkm := h.lgkm.mono (le.trans done.2)
          vm_global := fun op' member => ?_ }, rfl, rfl⟩
        rcases List.mem_append.mp member with member | member
        · exact h.vm_global op' member
        · obtain rfl := List.mem_singleton.mp member
          exact is.space global
      · cases ok
    · cases ok
      exact ⟨{ h with
        regs := done.1, pc := rfl, stores := stores
        vm := h.vm.mono (le.trans done.2)
        lgkm := (h.lgkm.mono (le.trans done.2)).push (is.dest.mono done.2) }, rfl, rfl⟩
    · cases ok
  obtain ⟨described, regs, rfl⟩ := described
  refine ⟨regs ▸ done.2, ?_, ?_, described, ?_⟩
  · intro event member id used
    obtain rfl := List.mem_singleton.mp member
    cases readback
    · cases kind : op.isUpdate <;> rw [kind] at used <;> exact is.bound id used
    · rcases List.mem_append.mp used with used | used
      · exact is.bound id used
      · obtain ⟨entry, listed, used⟩ := List.mem_flatMap.mp used
        exact (h.stores_mono le entry listed).1 id used
  · cases readback
    · cases kind : op.isUpdate <;> simp [operations, h.interval, is.eq]
    · simp [operations, h.interval, is.eq]
  · cases readback
    · intro holds
      cases kind : op.isUpdate
      · rw [kind] at holds
        exact .access (by
          simpa only [Bool.false_eq_true, ite_false, Event.Holds, is.eq, ← h.interval] using holds)
      · rw [kind] at holds
        simp only [Bool.false_eq_true, ite_false, ite_true, Event.Holds, is.eq] at holds
        obtain ⟨allowed, kind, writes, rfl, sums⟩ := holds
        exact .update allowed sums
    · intro holds
      simp only [Bool.true_and, Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at fits
      obtain ⟨settled, load⟩ := fits
      simp only [SymPoint.settled, Bool.and_eq_true, Bool.not_eq_true'] at settled
      obtain ⟨⟨⟨olderVm, olderLgkm⟩, vm⟩, lgkm⟩ := settled
      simp only [ite_true, Event.Holds, is.eq] at holds
      refine .readback holds.1 (fun space => (is.load load space).1) (fun entry member k lt => ?_)
        (is.load load .global).2
      rcases holds.2 entry member k lt with free | ⟨vector, owned, store, listed, same, writes⟩
      · exact .inl (by rw [h.interval]; exact free)
      · refine .inr ⟨vector, by rw [h.interval]; exact owned, store.2.denote env S.graph, ?_, ?_,
          writes⟩
        · have old := (h.stores_mono le store listed).2.2
          cases space : entry.1
          · exact old.1
          · exact old.2 (same space)
        · intro outstanding
          have none := Pending.registers_of_writes writes
          rcases List.mem_append.mp outstanding with member | member
          · exact (olderVm ▸ h.vm).no_store vm member none
          · exact (olderLgkm ▸ h.lgkm).no_store lgkm member none

theorem step_sound {env : Env} {code : Code} (of : code.Of program) (memory : env.Matches P g)
    {readbacks : List Nat} {p p' : SymPoint} {x : Point} {decisions rest : List Bool}
    {events : List Event} (h : p.Describes env x) (active : p.finished = false)
    (ok : step code readbacks decisions p = .ok (p', rest, events)) :
    Stepped P program access g i env p x p' events := by
  unfold step at ok
  rw [force_eq] at ok
  split at ok
  · cases ok
  · cases ok
  rename_i instr size fetched
  have fetch : program x.pc = some (instr, size) := by rw [h.pc]; exact of _ _ fetched
  have active : x.finished = false := h.finished.trans active
  cases hazard : p.vm.any (·.blocks instr) || p.lgkm.any (·.hazard instr)
  case true => rw [hazard] at ok; cases ok
  rw [hazard, Bool.cond_false] at ok
  rw [Bool.or_eq_false_iff] at hazard
  have issues : (∀ op ∈ x.vm ++ x.lgkm, op.hazard instr = false) ∨ ∃ count dst slot,
      instr = .scratchLoad count dst slot ∧ ∀ op ∈ x.vm, op.blocks instr = false := by
    have other (none : p.vm.any (·.hazard instr) = false) : ∀ op ∈ x.vm ++ x.lgkm, op.hazard instr = false :=
      fun op member => (List.mem_append.mp member).elim (h.vm.clear none op) (h.lgkm.clear hazard.2 op)
    cases instr with
    | scratchLoad count dst slot => exact .inr ⟨count, dst, slot, rfl, h.vm.unblocked hazard.1⟩
    | _ => exact .inl (other hazard.1)
  have outcome := effect_sound (env := env) (r := x.regs) (G := p.regs.graph) instr (p.pc + size)
    p.regs h.regs (.refl _)
  have here := h.pc
  rw [← here] at outcome
  generalize next : p.pc + size = after at ok
  rw [show x.pc + size = after by rw [here, next]] at outcome
  have next : x.pc + size = after := by rw [here, next]
  generalize effect instr after p.regs = result at outcome ok
  obtain ⟨S, symbolic⟩ := result
  obtain ⟨describes, le, is⟩ := outcome
  dsimp only at describes le is ok
  generalize concrete : instr.effect x.regs after = effect at is
  rw [← next] at concrete
  have stores := h.stores_mono le
  have clear (other : ∀ op, effect ≠ .memory .vm op) : ∀ op ∈ x.vm ++ x.lgkm, op.hazard instr = false :=
    issues.resolve_right fun ⟨_, _, _, scratch, _⟩ => by
      subst scratch
      exact other _ (concrete.symm.trans (scratch_effect ..))
  cases is with
  | @regs writes list target pc checks effect writesAre jump inside eq =>
    dsimp only at ok
    split at ok
    · cases ok
    rename_i pc' decisions' assumed found
    cases ok
    have applied := applyAll_sound describes writesAre
    have resolved := Jump.resolve_sound (P := P) (access := access) (g := g) (i := i)
      describes.wf jump found
    have bound : Bounded S.graph (openChecks S.graph checks ++ assumed) :=
      (openChecks_bounded inside).append resolved.1
    have described (pc : Nat) (same : pc = pc') : SymPoint.Describes
        { p with regs := (applyAll writes S).1, pc := pc' } env
        { x with regs := x.regs.setAll list, pc := pc } :=
      { h with
        regs := applied.1, pc := same, stores := h.stores_mono (le.trans applied.2)
        vm := h.vm.mono (le.trans applied.2), lgkm := h.lgkm.mono (le.trans applied.2) }
    refine ⟨le.trans applied.2, bound.mono applied.2, ⟨_, described pc' rfl⟩, fun holds => ?_⟩
    have holds : ∀ event ∈ openChecks S.graph checks ++ assumed,
        event.Holds P access g i env S.graph := fun event member =>
      (Event.holds_congr applied.2 (bound event member)).mp (holds event member)
    have target := resolved.2.2 fun event member => holds event (List.mem_append_right _ member)
    have effect_eq := eq (openChecks_sound describes.wf inside fun event member =>
      holds event (List.mem_append_left _ member))
    refine ⟨_, .regs active fetch (clear (by rw [effect_eq]; exact nofun))
      (concrete.trans effect_eq), ?_, described _ target.symm⟩
    rw [operations_congr applied.2 bound, operations_append, openChecks_operations, resolved.2.1]
    exact .none rfl rfl rfl
  | @memory queue op pending checks effect isOp inside eq =>
    dsimp only at ok
    split at ok
    · cases ok
    rename_i p'' event issue
    cases ok
    generalize readbacks.any (·.beq p.pc) = readback at issue
    have counted := issue_counted issue
    have done := issue_sound (P := P) (access := access) (g := g) (i := i) memory h describes le isOp
      issue
    have bound : Bounded S.graph (openChecks S.graph checks ++ [event]) :=
      (openChecks_bounded inside).append done.2.1
    refine ⟨le.trans done.1, bound.mono done.1, ⟨_, done.2.2.2.1⟩, fun holds => ?_⟩
    have holds : ∀ event' ∈ openChecks S.graph checks ++ [event],
        event'.Holds P access g i env S.graph := fun event member =>
      (Event.holds_congr done.1 (bound event member)).mp (holds event member)
    have effect_eq := concrete.trans (eq (openChecks_sound describes.wf inside fun event member =>
      holds event (List.mem_append_left _ member)))
    have valid := done.2.2.2.2 (holds event (by simp))
    refine ⟨_, ?_, ?_, done.2.2.2.1⟩
    · rw [← next]
      rcases issues with clear | ⟨count, dst, slot, rfl, older⟩
      swap
      · have found := (scratch_effect ..).symm.trans effect_eq
        cases found
        exact .reload active fetch older (h.lgkm.clear hazard.2) effect_eq
      cases valid with
      | access valid =>
        cases queue
        · exact .vm active fetch clear effect_eq valid
        · exact .lgkm active fetch clear effect_eq valid
        · exact absurd rfl counted
      | readback allowed load reads plain =>
        have all := Plan.Next.readback (P := P) active fetch clear effect_eq allowed load reads plain
          counted
        cases queue <;> exact all
      | update allowed sums =>
        have all := Plan.Next.update (P := P) (g := g) (i := i) active fetch clear effect_eq allowed sums
          counted
        cases queue <;> exact all
    · rw [operations_congr done.1 bound, operations_append, openChecks_operations, done.2.2.1]
      cases queue <;> exact .one rfl rfl rfl
  | @wait vm lgkm =>
    cases ok
    have described : SymPoint.Describes { p with
          regs := S, pc := after, vm := (keptDests vm p.olderVm p.vm).1
          olderVm := (keptDests vm p.olderVm p.vm).2
          lgkm := (keptLgkmDests lgkm p.olderLgkm p.lgkm).1
          olderLgkm := (keptLgkmDests lgkm p.olderLgkm p.lgkm).2 } env
        { x with pc := x.pc + size, vm := Plan.kept vm x.vm, lgkm := Plan.keptLgkm lgkm x.lgkm } :=
      { regs := describes, pc := next, interval := h.interval, vm := (h.vm.mono le).kept vm
        lgkm := (h.lgkm.mono le).keptLgkm lgkm
        vm_global := fun op member => h.vm_global op (kept_subset vm _ op member)
        finished := h.finished, stores := stores }
    exact ⟨le, by simp [Bounded], ⟨_, described⟩, fun _ =>
      ⟨_, .wait active fetch (clear nofun) concrete, .none rfl rfl rfl, described⟩⟩
  | barrier =>
    cases ok
    have later : ∀ entry ∈ p.stores, (∀ id ∈ entry.2.ids, id < S.graph.size) ∧
        entry.1 ≤ p.interval + 1 ∧ entry.2.denote env S.graph ∈ x.issued ∧
        (entry.1 = p.interval + 1 → entry.2.denote env S.graph ∈ x.carried) := by
      intro entry member
      obtain ⟨inside, early, listed, _⟩ := stores entry member
      exact ⟨inside, Nat.le_succ_of_le early, listed, fun same => by omega⟩
    have described : SymPoint.Describes { p with
          regs := S, pc := after, interval := p.interval + 1 } env
        { x with pc := x.pc + size, interval := x.interval + 1, recent := x.carried } :=
      { regs := describes, pc := next, interval := by simp only [h.interval]; omega, vm := h.vm.mono le
        lgkm := h.lgkm.mono le, vm_global := h.vm_global, finished := h.finished, stores := later }
    generalize kept : p.lgkm.filterMap (·.known) = ops
    generalize unknown : (p.olderLgkm || p.lgkm.any (·.isForgotten)) = older
    have inside : ∀ op ∈ ops, ∀ id ∈ op.ids, id < S.graph.size := kept ▸ (h.lgkm.mono le).lds_bounded
    refine ⟨le, ?_, ⟨_, described⟩, fun holds => ?_⟩
    · cases ops.isEmpty && !older
      · intro event member id used
        obtain rfl := List.mem_singleton.mp member
        obtain ⟨op, listed, used⟩ := List.mem_flatMap.mp used
        exact inside op listed id used
      · simp [Bounded]
    have valid : older = false ∧ ∀ op ∈ ops,
        P.Carries .none g i (env.start + p.interval) [] (op.denote env S.graph) := by
      cases free : ops.isEmpty && !older
      · rw [free] at holds
        exact holds _ (List.mem_singleton.mpr rfl)
      · simp only [Bool.and_eq_true, List.isEmpty_iff, Bool.not_eq_true'] at free
        exact ⟨free.2, by simp [free.1]⟩
    have carried : ∀ op ∈ x.carried, P.Carries .none g i x.interval (x.vm ++ x.lgkm) op := by
      intro op member
      obtain ⟨member, lds⟩ := List.mem_filter.mp member
      rcases List.mem_append.mp member with member | member
      · rw [h.vm_global op member] at lds; cases lds
      · obtain ⟨early, addressed⟩ := Bool.or_eq_false_iff.mp (unknown.trans valid.1)
        obtain ⟨known, listed, _, rfl⟩ := (early ▸ h.lgkm.mono le).lds_known addressed member lds
        have found := valid.2 known (kept ▸ listed)
        rw [← h.interval] at found
        exact ⟨found.stores, fun entry read inside k lt =>
          (found.reads entry read inside k lt).imp id fun handed => handed.2.1.elim, found.filled⟩
    refine ⟨_, .carry active fetch concrete carried, ?_, described⟩
    have silent : operations env S.graph (bif ops.isEmpty && !older then []
        else [.unwaited p.pc p.interval older ops]) = [] := by
      cases ops.isEmpty && !older <;> rfl
    rw [show operations env _ _ = [] from silent]
    exact .barrier rfl rfl rfl
  | exit =>
    cases ok
    have described : SymPoint.Describes { p with
          regs := S, vm := [], lgkm := [], olderVm := false, olderLgkm := false, finished := true } env
        { x with vm := [], lgkm := [], finished := true } :=
      { regs := describes, pc := here, interval := h.interval, vm := .nil, lgkm := .nil
        vm_global := fun op member => absurd member List.not_mem_nil
        finished := rfl, stores := stores }
    exact ⟨le, by simp [Bounded], ⟨_, described⟩, fun _ =>
      ⟨_, .exit active fetch (clear nofun) concrete, .none rfl rfl rfl, described⟩⟩
  | unsupported => cases ok

end AMDGPU.Symbolic
