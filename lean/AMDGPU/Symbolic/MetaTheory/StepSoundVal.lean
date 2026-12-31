import AMDGPU.Symbolic.MetaTheory.StepSound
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
  | s new => exact ⟨writeS_describes h new, .refl _⟩
  | scc new => exact ⟨{ h with scc := new }, .refl _⟩
  | @v dst condition id mask value enabled new =>
    simp only [Write.apply]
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

/-- The memory of the environment in a barrier interval, counted from the start of the run. -/
def Env.memory (env : Env) (interval : Nat) : Space → Memory
  | .global => env.global
  | .lds => env.lds (env.start + interval)

theorem Address.load_runs {r : Regs} {G : Graph} {address : Address}
    (bound : ∀ id ∈ address.ids, id < G.size) (interval k : Nat) :
    Runs env r G (address.load interval k) fun G' id => Denotes env G' id fun lane =>
      ((address.byte? env G k lane).map (env.memory interval address.space).read).getD 0 := by
  have here : ∀ id ∈ address.ids, Denotes env G id (G.value env id) :=
    fun id member => ⟨bound id member, rfl⟩
  cases address with
  | lds offset delta =>
    exact node1_runs (op := .readLds interval (delta + 4 * k)) (here offset (by simp [Address.ids]))
  | global low high offset delta =>
    exact node3_runs (op := .readGlobal (delta + 4 * k)) (here low (by simp [Address.ids])) (here high (by simp [Address.ids]))
      (here offset (by simp [Address.ids]))
  | buffer low high offset records delta =>
    refine (node_runs (op := .readBuffer (delta + 4 * k)) (.cons (here low (by simp [Address.ids])) (.cons (here high (by simp [Address.ids]))
      (.cons (here offset (by simp [Address.ids])) (.cons (here records (by simp [Address.ids]))
        .nil))))).weaken fun _ _ h => h.congr fun lane => ?_
    simp only [Op.eval, Address.byte?]
    split <;> rfl

/-- The registers after the loads of words `k` to `k + count - 1`. -/
theorem loadFrom_sound {address : Address} {condition : Id} {mask : Lanes Bool} (interval : Nat)
    (dst : VReg) : ∀ (count k : Nat) {S : SymRegs} {r : Regs} {G : Graph}, S.Describes env r →
      G.Le S.graph → (∀ id ∈ address.ids, id < G.size) →
      (Denotes env G condition fun lane => flag mask[lane]) →
      let S' := (SymOp.loadFrom interval condition dst address k count S).1
      S'.Describes env (r.setAll ((List.range' k count).map fun k => .v (dst + k) mask
        (Vector.ofFn fun lane =>
          ((address.byte? env G k lane).map (env.memory interval address.space).read).getD 0))) ∧
      S.graph.Le S'.graph
  | 0, _, _, _, _, h, _, _, _ => ⟨h, .refl _⟩
  | count + 1, k, S, r, G, h, le, bound, enabled => by
    have value := Address.load_runs (r := r) bound interval k S h le
    have written := Write.apply_sound (write := .v (dst + k) condition _) value.describes
      (.v (value := Vector.ofFn fun lane =>
          ((address.byte? env G k lane).map (env.memory interval address.space).read).getD 0)
        (enabled.mono (le.trans value.le)) (value.post.congr fun lane => by simp))
    have rest := loadFrom_sound interval dst count (k + 1) written.1
      ((le.trans value.le).trans written.2) bound enabled
    exact ⟨rest.1, (value.le.trans written.2).trans rest.2⟩

theorem sloadFrom_sound {low high offset : Id} {base : Nat} (delta : Nat) (dst : SReg)
    {G : Graph} {x y : LaneWord} (hx : Denotes env G low x) (hy : Denotes env G high y)
    (same : ∀ lane, (pair (x lane) (y lane)).toNat = base)
    (zero : Denotes env G offset fun _ => 0) (count : Nat) :
    ∀ (k : Nat) {S : SymRegs} {r : Regs}, S.Describes env r → G.Le S.graph →
      (SymOp.sloadFrom offset dst low high delta k count S).1.Describes env
        (r.setAll ((List.range' k count).map fun k =>
          .s (dst + k) (env.global.read (base + (delta + 4 * k))))) ∧
      S.graph.Le (SymOp.sloadFrom offset dst low high delta k count S).1.graph := by
  induction count with
  | zero => intro k S r h _; exact ⟨h, .refl _⟩
  | succ count ih =>
    intro k S r h le
    have value := node3_runs (r := r) (op := .readGlobal (delta + 4 * k)) hx hy zero S h le
    have word : Denotes env (node (.readGlobal (delta + 4 * k)) [low, high, offset] S).1.graph
        (node (.readGlobal (delta + 4 * k)) [low, high, offset] S).2
        fun _ => env.global.read (base + (delta + 4 * k)) := value.post.congr fun lane => by
      simp only [Op.eval, same, BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat, Nat.zero_mod,
        Nat.add_zero]
    have written := Write.apply_sound value.describes (.s (dst := dst + k) word)
    have rest := ih (k + 1) written.1 ((le.trans value.le).trans written.2)
    rw [List.range'_succ, List.map_cons]
    exact ⟨rest.1, (value.le.trans written.2).trans rest.2⟩

theorem zipIdx_range {α β : Type} (f : Nat → α) (g : α × Nat → β) (count : Nat) :
    (((List.range count).map f).zipIdx.map g) = (List.range' 0 count).map fun k => g (f k, k) := by
  rw [← List.range_eq_range']
  apply List.ext_getElem
  · simp
  · intro n _ _; simp

/-- Completing a symbolic operation does the register writes of the operation. -/
theorem SymOp.complete_sound {S : SymRegs} {r : Regs} (h : S.Describes env r) {op : SymOp}
    {pending : Pending} (is : OpIs env S.graph op pending) (interval : Nat) :
    (op.complete interval S).1.Describes env (r.setAll (pending.regWrites (env.memory interval))) ∧
      S.graph.Le (op.complete interval S).1.graph := by
  obtain ⟨bound, uniform, rfl⟩ := is
  cases op with
  | sload dst low high delta count =>
    have zero := lit_runs (env := env) (r := r) (G := S.graph) 0 S h (.refl _)
    have denotes : ∀ id ∈ [low, high], Denotes env S.graph id (S.graph.value env id) :=
      fun id member => ⟨bound id member, rfl⟩
    have all := sloadFrom_sound (base := (pair (S.graph.value env low 0)
      (S.graph.value env high 0)).toNat) delta dst ((denotes low (by simp)).mono zero.le)
      ((denotes high (by simp)).mono zero.le) (fun lane => by
        rw [uniform low (by simp [SymOp.scalars]), uniform high (by simp [SymOp.scalars])])
      zero.post count 0 zero.describes (.refl _)
    refine ⟨?_, zero.le.trans all.2⟩
    simp only [SymOp.denote, Pending.regWrites, zipIdx_range]
    exact all.1
  | vload dst low high address count =>
    simp only [SymOp.ids, List.mem_cons, forall_eq_or_imp] at bound
    have condition := node2_runs (r := r) (op := .laneBit)
      (⟨bound.1, rfl⟩ : Denotes env S.graph low _) (⟨bound.2.1, rfl⟩ : Denotes env S.graph high _)
      S h (.refl _)
    have unfolded : (SymOp.vload dst low high address count).complete interval S =
        SymOp.loadFrom interval (node .laneBit [low, high] S).2 dst address 0 count
          (node .laneBit [low, high] S).1 := rfl
    rw [unfolded]
    generalize node .laneBit [low, high] S = result at condition
    obtain ⟨S', id⟩ := result
    have enabled := condition.post.congr (value' := fun lane => flag
        (maskOf (S.graph.value env low 0) (S.graph.value env high 0))[lane]) fun lane => by
      simp only [Op.eval, uniform low (by simp [SymOp.scalars]) lane,
        uniform high (by simp [SymOp.scalars]) lane]
    have all := loadFrom_sound (address := address) interval dst count 0 condition.describes
      (.refl _) (fun id member => lt_of_lt_of_le (bound.2.2 id member) condition.le.size) enabled
    refine ⟨?_, condition.le.trans all.2⟩
    have same : ∀ k lane, address.byte? env S'.graph k lane = address.byte? env S.graph k lane :=
      Address.byte?_congr fun id member => condition.le.value env id (bound.2.2 id member)
    have writes : (SymOp.denote env S.graph (.vload dst low high address count)).regWrites
        (env.memory interval) = (List.range' 0 count).map fun k => .v (dst + k)
          (maskOf (S.graph.value env low 0) (S.graph.value env high 0))
          (Vector.ofFn fun lane => ((address.byte? env S'.graph k lane).map
            (env.memory interval address.space).read).getD 0) := by
      simp only [SymOp.denote, Pending.regWrites, zipIdx_range, same]
      refine List.map_congr_left fun k _ => ?_
      refine congrArg (RegWrite.v _ _) (Vector.ext fun n lt => ?_)
      simp only [Vector.getElem_map, Vector.getElem_ofFn]
    rw [writes]
    exact all.1
  | store => exact ⟨h, .refl _⟩

end Loads

/-- The registers an outstanding operation writes. -/
structure DestIs (dest : Dest) (op : Pending) : Prop where
  vregs : op.vregs = if dest.vector then dest.registers else []
  sregs : op.sregs = if dest.vector then [] else dest.registers

theorem OpIs.dest {env : Env} {G : Graph} {op : SymOp} {pending : Pending}
    (h : OpIs env G op pending) : DestIs op.dest pending := by
  obtain ⟨_, _, rfl⟩ := h
  cases op <;> constructor <;>
    simp [SymOp.dest, SymOp.denote, Pending.vregs, Pending.sregs, Dest.registers]

/-- The outstanding operations are those listed, after older ones without destination registers. -/
def Outstanding (older : Bool) (dests : List Dest) (ops : List Pending) : Prop :=
  ∃ before after, ops = before ++ after ∧ List.Forall₂ DestIs dests after ∧
    (older = false → before = []) ∧ ∀ op ∈ before, op.vregs = [] ∧ op.sregs = []

namespace Outstanding

theorem nil : Outstanding false [] [] := ⟨[], [], rfl, .nil, fun _ => rfl, by simp⟩

theorem empty {ops : List Pending} (h : Outstanding false [] ops) : ops = [] := by
  obtain ⟨before, after, rfl, dests, old, _⟩ := h
  cases dests
  simp [old rfl]

theorem push {older : Bool} {dests : List Dest} {ops : List Pending}
    (h : Outstanding older dests ops) {dest : Dest} {op : Pending} (is : DestIs dest op) :
    Outstanding older (dests ++ [dest]) (ops ++ [op]) := by
  obtain ⟨before, after, rfl, all, old, free⟩ := h
  exact ⟨before, after ++ [op], by simp, List.rel_append all (.cons is .nil), old, free⟩

theorem clear {older : Bool} {dests : List Dest} {ops : List Pending}
    (h : Outstanding older dests ops) {instr : Instr} (none : dests.any (·.hazard instr) = false) :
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
        unfold Dest.hazard at this
        unfold Pending.hazard
        rw [is.vregs, is.sregs]
        cases kind : dest.vector <;> simpa [kind] using this
      · exact ih none.2 (List.mem_append_right _ member) member

theorem forall₂_drop {α β : Type} {R : α → β → Prop} : ∀ (n : Nat) {l : List α} {l' : List β},
    List.Forall₂ R l l' → List.Forall₂ R (l.drop n) (l'.drop n)
  | 0, _, _, h => h
  | _ + 1, _, _, .nil => .nil
  | n + 1, _, _, .cons _ h => forall₂_drop n h

theorem kept {older : Bool} {dests : List Dest} {ops : List Pending}
    (h : Outstanding older dests ops) (limit : Option Nat) :
    Outstanding (keptDests limit older dests).2 (keptDests limit older dests).1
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

end Outstanding

/-- A symbolic point describes a point of the plan. -/
structure SymPoint.Describes (p : SymPoint) (env : Env) (x : Point) : Prop where
  regs : p.regs.Describes env x.regs
  pc : x.pc = p.pc
  interval : x.interval = env.start + p.interval
  vm : Outstanding p.olderVm p.vm x.vm
  lgkm : Outstanding p.olderLgkm p.lgkm x.lgkm
  finished : x.finished = p.finished

variable {Group : Type} {waves : Nat}

/-- The environment has the memory that the plan gives a workgroup. -/
structure Env.Matches (env : Env) (P : Plan Group waves) (g : Group) : Prop where
  global : env.global = P.globalStart
  lds : env.lds = P.ldsAt g

theorem Env.Matches.memory {env : Env} {P : Plan Group waves} {g : Group} (h : env.Matches P g)
    (interval : Nat) : env.memory interval = P.view g (env.start + interval) := by
  funext space
  cases space
  · exact h.global
  · exact congrFun h.lds _

/-- What an event requires. -/
def Event.Holds (P : Plan Group waves) (access : Access) (g : Group) (i : Fin waves) (env : Env)
    (G : Graph) : Event → Prop
  | .access interval op => P.OpValid access g i (env.start + interval) (op.denote env G)
  | .resource word1 word3 => RawWords (G.value env word1 0) (G.value env word3 0)
  | .decided condition taken => (G.value env condition 0 != 0) = taken

def Event.ids : Event → List Id
  | .access _ op => op.ids
  | .resource word1 word3 => [word1, word3]
  | .decided condition _ => [condition]

/-- The nodes of the events are in the graph. -/
def Bounded (G : Graph) (events : List Event) : Prop := ∀ event ∈ events, ∀ id ∈ event.ids, id < G.size

theorem Bounded.mono {G G' : Graph} {events : List Event} (h : Bounded G events) (le : G.Le G') :
    Bounded G' events :=
  fun event member id used => lt_of_lt_of_le (h event member id used) le.size

theorem Event.holds_congr {P : Plan Group waves} {access : Access} {g : Group} {i : Fin waves}
    {env : Env} {G G' : Graph} (le : G.Le G') {event : Event} (bound : ∀ id ∈ event.ids, id < G.size) :
    event.Holds P access g i env G' ↔ event.Holds P access g i env G := by
  cases event with
  | access interval op =>
    simp only [Event.Holds, SymOp.denote_congr fun id member => le.value env id (bound id member)]
  | resource word1 word3 =>
    simp only [Event.Holds, le.value env word1 (bound _ (by simp [Event.ids])),
      le.value env word3 (bound _ (by simp [Event.ids]))]
  | decided condition taken =>
    simp only [Event.Holds, le.value env condition (bound _ (by simp [Event.ids]))]

/-- The memory operations of a list of events, each with its barrier interval. -/
def operations (env : Env) (G : Graph) (events : List Event) : List (Nat × Pending) :=
  events.filterMap fun
    | .access interval op => some (env.start + interval, op.denote env G)
    | _ => none

theorem operations_congr {env : Env} {G G' : Graph} (le : G.Le G') {events : List Event}
    (bound : Bounded G events) : operations env G' events = operations env G events := by
  refine List.filterMap_congr fun event member => ?_
  cases event with
  | access interval op =>
    simp only [SymOp.denote_congr fun id used => le.value env id (bound _ member id used)]
  | _ => rfl

theorem operations_append (env : Env) (G : Graph) (first rest : List Event) :
    operations env G (first ++ rest) = operations env G first ++ operations env G rest :=
  List.filterMap_append ..

/-- How a step changes the record of issued operations. -/
inductive Emits (x y : Point) : List (Nat × Pending) → Prop where
  | none (issued : y.issued = x.issued) (recent : y.recent = x.recent)
      (interval : y.interval = x.interval) : Emits x y []
  | one {op} (issued : y.issued = op :: x.issued) (recent : y.recent = op :: x.recent)
      (interval : y.interval = x.interval) : Emits x y [(x.interval, op)]
  | barrier (issued : y.issued = x.issued) (interval : y.interval = x.interval + 1) : Emits x y []

/-- What evaluation decides about a buffer resource is correct. -/
theorem rawBuffer_sound {env : Env} {G : Graph} (wf : G.Wf) {id1 id3 : Id} {word1 word3 : Word}
    (h1 : Denotes env G id1 fun _ => word1) (h3 : Denotes env G id3 fun _ => word3)
    (ok : rawBuffer G id1 id3 = true) : RawWords word1 word3 := by
  unfold rawBuffer at ok
  split at ok
  · rename_i value eq
    simp only [Bool.and_eq_true, beq_iff, Nat.ble_eq] at ok
    have small := Simplify.width_sound (wf.consistent env) 0 Simplify.analysisDepth id1
    rw [h1.eq] at small
    have small : word1.toNat < 2 ^ 16 :=
      small.trans_le (Nat.pow_le_pow_right (by omega) ok.2)
    constructor
    · apply BitVec.eq_of_toNat_eq
      rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt small]
      rfl
    · have := congrFun ((wf.consistent env).const eq) 0
      rw [h3.eq, ok.1] at this
      exact this
  · cases ok

theorem Target.resolve_sound {P : Plan Group waves} {access : Access} {g : Group} {i : Fin waves}
    {env : Env} {G : Graph} (wf : G.Wf) {target : Target} {pc pc' : Nat} {decisions rest : List Bool}
    {events : List Event} (is : TargetIs env G target pc)
    (found : target.resolve G decisions = some (pc', rest, events)) : Bounded G events ∧
      operations env G events = [] ∧ ((∀ event ∈ events, event.Holds P access g i env G) → pc' = pc) := by
  cases is with
  | pc =>
    simp only [Target.resolve, Option.some.injEq, Prod.mk.injEq] at found
    obtain ⟨rfl, rfl, rfl⟩ := found
    exact ⟨by simp [Bounded], rfl, fun _ => rfl⟩
  | @branch condition yes no value h =>
    simp only [Target.resolve] at found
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
      rw [← nat]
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
        cases value <;> rfl

variable {P : Plan Group waves} {program : Program} {access : Access} {g : Group} {i : Fin waves}

/-- The table holds instructions of the program. -/
def Code.Of (code : Code) (program : Program) : Prop :=
  ∀ pc entry, code.get pc = some (some entry) → program pc = some entry

/-- What one successful symbolic step establishes. -/
structure Stepped (P : Plan Group waves) (program : Program) (access : Access) (g : Group)
    (i : Fin waves) (env : Env) (p : SymPoint) (x : Point) (p' : SymPoint) (events : List Event) :
    Prop where
  le : p.regs.graph.Le p'.regs.graph
  bounded : Bounded p'.regs.graph events
  /-- This part does not depend on the events, so a whole run can be checked before them. -/
  regs : ∃ r, p'.regs.Describes env r
  next : (∀ event ∈ events, event.Holds P access g i env p'.regs.graph) →
    ∃ y, P.Next program access g i x y ∧ Emits x y (operations env p'.regs.graph events) ∧
      p'.Describes env y

theorem step_sound {env : Env} {code : Code} (of : code.Of program) (memory : env.Matches P g)
    {p p' : SymPoint} {x : Point} {decisions rest : List Bool} {events : List Event}
    (h : p.Describes env x) (active : p.finished = false)
    (ok : step code decisions p = .ok (p', rest, events)) :
    Stepped P program access g i env p x p' events := by
  unfold step at ok
  split at ok
  · cases ok
  · cases ok
  · rename_i instr size fetched
    have fetch : program x.pc = some (instr, size) := by rw [h.pc]; exact of _ _ fetched
    have active : x.finished = false := h.finished.trans active
    cases hazard : p.vm.any (·.hazard instr) || p.lgkm.any (·.hazard instr)
    case true => rw [hazard] at ok; cases ok
    rw [hazard, Bool.cond_false] at ok
    rw [Bool.or_eq_false_iff] at hazard
    have clear : ∀ op ∈ x.vm ++ x.lgkm, op.hazard instr = false := fun op member =>
      (List.mem_append.mp member).elim (h.vm.clear hazard.1 op) (h.lgkm.clear hazard.2 op)
    have outcome := effect_sound (env := env) (r := x.regs) (G := p.regs.graph) instr (p.pc + size)
      p.regs h.regs (.refl _)
    rw [← h.pc] at outcome
    rw [← h.pc] at ok
    generalize effect instr (x.pc + size) p.regs = result at outcome ok
    obtain ⟨S, symbolic⟩ := result
    obtain ⟨describes, le, is⟩ := outcome
    dsimp only at describes le is ok
    generalize concrete : instr.effect x.regs (x.pc + size) = effect at is
    have complete : ∀ {op : SymOp} {pending : Pending}, OpIs env S.graph op pending →
        (op.complete p.interval S).1.Describes env
            (x.regs.setAll (pending.regWrites (P.view g x.interval))) ∧
          S.graph.Le (op.complete p.interval S).1.graph := fun isOp => by
      rw [h.interval, ← memory.memory]
      exact SymOp.complete_sound describes isOp p.interval
    cases is with
    | regs writes next =>
      dsimp only at ok
      split at ok
      · cases ok
      · rename_i found
        cases ok
        have applied := applyAll_sound describes writes
        have target := Target.resolve_sound (P := P) (access := access) (g := g) (i := i)
          describes.wf next found
        refine ⟨le.trans applied.2, target.1.mono applied.2, ⟨_, applied.1⟩, fun holds => ?_⟩
        have here := target.2.2 fun event member =>
          (Event.holds_congr applied.2 (target.1 event member)).mp (holds event member)
        refine ⟨_, .regs active fetch clear concrete, ?_, ?_⟩
        · rw [operations_congr applied.2 target.1, target.2.1]
          exact .none rfl rfl rfl
        · exact { h with regs := applied.1, pc := here.symm }
    | @memory queue op pending isOp =>
      have done := complete isOp
      have bound : Bounded S.graph [.access p.interval op] := by
        simpa [Bounded, Event.ids] using isOp.bound
      have issued : operations env (op.complete p.interval S).1.graph [.access p.interval op] =
          [(x.interval, pending)] := by
        rw [operations_congr done.2 bound, h.interval, ← isOp.eq]; rfl
      have valid : (.access p.interval op : Event).Holds P access g i env
          (op.complete p.interval S).1.graph → P.OpValid access g i x.interval pending := by
        intro holds
        have := (Event.holds_congr done.2 (bound _ (List.mem_singleton_self _))).mp holds
        simpa only [Event.Holds, isOp.eq, ← h.interval] using this
      cases queue <;> cases ok <;> refine ⟨le.trans done.2, bound.mono done.2, ⟨_, done.1⟩, fun holds => ?_⟩
      · refine ⟨_, .vm active fetch clear concrete (valid (holds _ (List.mem_singleton_self _))),
          ?_, ?_⟩
        · rw [issued]; exact .one rfl rfl rfl
        · exact { h with regs := done.1, pc := rfl, vm := h.vm.push isOp.dest }
      · refine ⟨_, .lgkm active fetch clear concrete (valid (holds _ (List.mem_singleton_self _))),
          ?_, ?_⟩
        · rw [issued]; exact .one rfl rfl rfl
        · exact { h with regs := done.1, pc := rfl, lgkm := h.lgkm.push isOp.dest }
    | @buffer queue op pending id1 id3 word1 word3 effect isOp h1 h3 raw =>
      have done := complete isOp
      dsimp only at ok
      generalize decidedRaw : rawBuffer S.graph id1 id3 = known at ok
      -- The events that evaluation leaves, and what they give.
      obtain ⟨list, listed, bound, issued, valid⟩ : ∃ list : List Event,
          (bif known then [.access p.interval op]
            else [.resource id1 id3, .access p.interval op]) = list ∧ Bounded S.graph list ∧
          operations env S.graph list = [(x.interval, pending)] ∧
          ((∀ event ∈ list, event.Holds P access g i env S.graph) →
            RawWords word1 word3 ∧ P.OpValid access g i x.interval pending) := by
        have accessed : (Event.access p.interval op).Holds P access g i env S.graph →
            P.OpValid access g i x.interval pending := fun holds => by
          simpa only [Event.Holds, isOp.eq, ← h.interval] using holds
        have emitted : (env.start + p.interval, op.denote env S.graph) = (x.interval, pending) := by
          rw [h.interval, isOp.eq]
        cases known
        · refine ⟨_, rfl, ?_, congrArg (fun entry => [entry]) emitted, fun holds => ⟨?_, ?_⟩⟩
          · simpa [Bounded, Event.ids] using ⟨⟨h1.bound, h3.bound⟩, isOp.bound⟩
          · have := holds (.resource id1 id3) (by simp)
            simpa only [Event.Holds, h1.eq, h3.eq] using this
          · exact accessed (holds _ (by simp))
        · refine ⟨_, rfl, ?_, congrArg (fun entry => [entry]) emitted, fun holds =>
            ⟨rawBuffer_sound describes.wf h1 h3 decidedRaw, accessed (holds _ (by simp))⟩⟩
          simpa [Bounded, Event.ids] using isOp.bound
      rw [listed] at ok
      have lifted : operations env (op.complete p.interval S).1.graph list =
          [(x.interval, pending)] := (operations_congr done.2 bound).trans issued
      have lower : (∀ event ∈ list, event.Holds P access g i env
          (op.complete p.interval S).1.graph) →
          RawWords word1 word3 ∧ P.OpValid access g i x.interval pending := fun holds =>
        valid fun event member =>
          (Event.holds_congr done.2 (bound event member)).mp (holds event member)
      cases queue <;> cases ok <;> refine ⟨le.trans done.2, bound.mono done.2, ⟨_, done.1⟩, fun holds => ?_⟩
      · refine ⟨_, .vm active fetch clear (concrete.trans (raw (lower holds).1)) (lower holds).2,
          ?_, ?_⟩
        · rw [lifted]; exact .one rfl rfl rfl
        · exact { h with regs := done.1, pc := rfl, vm := h.vm.push isOp.dest }
      · refine ⟨_, .lgkm active fetch clear (concrete.trans (raw (lower holds).1)) (lower holds).2,
          ?_, ?_⟩
        · rw [lifted]; exact .one rfl rfl rfl
        · exact { h with regs := done.1, pc := rfl, lgkm := h.lgkm.push isOp.dest }
    | wait =>
      cases ok
      refine ⟨le, by simp [Bounded], ⟨_, describes⟩, fun _ => ⟨_, .wait active fetch clear concrete, ?_, ?_⟩⟩
      · exact .none rfl rfl rfl
      · exact { h with
          regs := describes, pc := rfl, vm := h.vm.kept _
          lgkm := by
            rename_i lgkm _
            cases lgkm
            · exact h.lgkm
            · exact .nil }
    | barrier =>
      dsimp only at ok
      generalize idle : (p.vm.isEmpty && p.lgkm.isEmpty && !p.olderVm && !p.olderLgkm) = free at ok
      cases free <;> cases ok
      simp only [Bool.and_eq_true, List.isEmpty_iff, Bool.not_eq_true'] at idle
      obtain ⟨⟨⟨vm, lgkm⟩, olderVm⟩, olderLgkm⟩ := idle
      refine ⟨le, by simp [Bounded], ⟨_, describes⟩, fun _ => ⟨_, .barrier active fetch concrete
        ⟨Outstanding.empty (by simpa [vm, olderVm] using h.vm),
          Outstanding.empty (by simpa [lgkm, olderLgkm] using h.lgkm)⟩, ?_, ?_⟩⟩
      · exact .barrier rfl rfl
      · exact { h with
          regs := describes, pc := rfl
          interval := by simp only [h.interval]; omega }
    | exit =>
      cases ok
      refine ⟨le, by simp [Bounded], ⟨_, describes⟩, fun _ => ⟨_, .exit active fetch clear concrete, ?_, ?_⟩⟩
      · exact .none rfl rfl rfl
      · exact { h with regs := describes, pc := rfl, vm := .nil, lgkm := .nil, finished := rfl }
    | unsupported => cases ok

end AMDGPU.Symbolic
