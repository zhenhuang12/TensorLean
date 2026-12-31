import AMDGPU.Symbolic.MetaTheory.BitRules
import AMDGPU.Symbolic.MetaTheory.LaneRules
import AMDGPU.Symbolic.SymRegs

/-!
The symbolic effect of an instruction describes `Instr.effect`. `Describes` relates symbolic to
concrete registers, bit for bit and in every lane. `effect_sound` covers every instruction, for all
register contents, all masks and all environments.
-/

namespace AMDGPU.Symbolic

theorem rules_sound (op : Op) : ∀ rule ∈ rules op, rule.Sound := by
  intro rule member
  unfold rules at member
  split at member
  · rcases List.mem_append.mp member with member | member
    · exact Simplify.wordRules_sound _ rule member
    · obtain rfl := List.mem_singleton.mp member
      exact Simplify.lowBits_sound
  · exact Simplify.wordRules_sound _ rule member
  all_goals first
    | (obtain rfl := List.mem_singleton.mp member; exact Simplify.acrossLanes_sound)
    | cases member

/-- A node exists and has this value. -/
structure Denotes (env : Env) (G : Graph) (id : Id) (value : LaneWord) : Prop where
  bound : id < G.size
  eq : G.value env id = value

theorem Denotes.mono {env : Env} {G G' : Graph} {id : Id} {value : LaneWord}
    (h : Denotes env G id value) (le : G.Le G') : Denotes env G' id value :=
  ⟨lt_of_lt_of_le h.bound le.size, (le.value env id h.bound).trans h.eq⟩

theorem Denotes.congr {env : Env} {G : Graph} {id : Id} {value value' : LaneWord}
    (h : Denotes env G id value) (eq : ∀ lane, value lane = value' lane) :
    Denotes env G id value' := ⟨h.bound, h.eq.trans (funext eq)⟩

/-- The symbolic registers have the values of `r` when the symbols have the values of `env`. -/
structure SymRegs.Describes (S : SymRegs) (env : Env) (r : Regs) : Prop where
  wf : S.graph.Wf
  sgpr : ∀ index, match S.sgpr.get index with
    | some id => Denotes env S.graph id fun _ => r.sgpr index
    | none => r.sgpr index = env.regs.sgpr index
  vgpr : ∀ index, match S.vgpr.get index with
    | some id => Denotes env S.graph id fun lane => (r.vgpr index)[lane]
    | none => r.vgpr index = env.regs.vgpr index
  scc : match S.scc with
    | some id => Denotes env S.graph id fun _ => flag r.scc
    | none => r.scc = env.regs.scc

/-- The registers described stay the same when the graph is extended. -/
theorem SymRegs.Describes.extend {S : SymRegs} {env : Env} {r : Regs} (h : S.Describes env r)
    {G : Graph} (wf : G.Wf) (le : S.graph.Le G) : ({ S with graph := G }).Describes env r where
  wf := wf
  sgpr index := by
    have := h.sgpr index
    dsimp only
    split at this
    · exact this.mono le
    · exact this
  vgpr index := by
    have := h.vgpr index
    dsimp only
    split at this
    · exact this.mono le
    · exact this
  scc := by
    have := h.scc
    dsimp only
    split at this
    · exact this.mono le
    · exact this

/-- What a symbolic computation started in `S` gives. -/
structure Outcome {α : Type} (env : Env) (r : Regs) (S : SymRegs) (result : SymRegs × α)
    (post : Graph → α → Prop) : Prop where
  describes : result.1.Describes env r
  le : S.graph.Le result.1.graph
  post : post result.1.graph result.2

/-- `m` keeps the registers it describes and establishes `post`, from every graph that extends
`G`. -/
def Runs {α : Type} (env : Env) (r : Regs) (G : Graph) (m : SymM α) (post : Graph → α → Prop) :
    Prop :=
  ∀ S, S.Describes env r → G.Le S.graph → Outcome env r S (m S) post

namespace Runs

variable {α β : Type} {env : Env} {r : Regs} {G : Graph}

theorem pure {value : α} {post : Graph → α → Prop} (h : ∀ G', G.Le G' → post G' value) :
    Runs env r G (Pure.pure value : SymM α) post :=
  fun _ describes le => ⟨describes, .refl _, h _ le⟩

theorem bind {m : SymM α} {next : α → SymM β} {post : Graph → α → Prop}
    {post' : Graph → β → Prop} (first : Runs env r G m post)
    (second : ∀ G' value, G.Le G' → post G' value → Runs env r G' (next value) post') :
    Runs env r G (m >>= next) post' := by
  intro S describes le
  have h := first S describes le
  have h' := second _ _ (le.trans h.le) h.post _ h.describes (.refl _)
  exact ⟨h'.describes, h.le.trans h'.le, h'.post⟩

theorem weaken {m : SymM α} {post post' : Graph → α → Prop} (h : Runs env r G m post)
    (imp : ∀ G' value, post G' value → post' G' value) : Runs env r G m post' :=
  fun S describes le => let o := h S describes le; ⟨o.describes, o.le, imp _ _ o.post⟩

end Runs

/-- Prove that one graph extends another by a chain of hypotheses. -/
macro "extends" : tactic => `(tactic|
  repeat first | exact Graph.Le.refl _ | assumption | refine Graph.Le.trans ?_ (by assumption))

/-- Find the value of a node that an earlier step established. -/
macro "known" : tactic => `(tactic|
  first
    | assumption
    | (refine Denotes.mono (G := ?known) ?fact ?le
       case fact => assumption
       case le => extends))

section Computations

variable {env : Env} {r : Regs} {G : Graph}

theorem node_runs {op : Op} {args : List Id} {values : List LaneWord}
    (h : List.Forall₂ (Denotes env G) args values) :
    Runs env r G (node op args) fun G' id => Denotes env G' id (op.eval env values) := by
  intro S describes le
  have bound : ∀ arg ∈ args, arg < S.graph.size := by
    intro arg member
    induction h with
    | nil => cases member
    | cons d _ ih =>
      rcases List.mem_cons.mp member with rfl | member
      · exact (d.mono le).bound
      · exact ih member
  have eq : args.map (S.graph.value env) = values := by
    clear bound
    induction h with
    | nil => rfl
    | cons d _ ih => rw [List.map_cons, (d.mono le).eq, ih]
  have added := Graph.build_spec rules_sound env rewriteDepth S.graph op args describes.wf bound
  exact ⟨describes.extend added.wf added.le, added.le, added.bound, by
    rw [← eq]; exact added.value⟩

theorem node1_runs {op : Op} {a : Id} {x : LaneWord} (ha : Denotes env G a x) :
    Runs env r G (node op [a]) fun G' id => Denotes env G' id (op.eval env [x]) :=
  node_runs (.cons ha .nil)

theorem node2_runs {op : Op} {a b : Id} {x y : LaneWord} (ha : Denotes env G a x)
    (hb : Denotes env G b y) :
    Runs env r G (node op [a, b]) fun G' id => Denotes env G' id (op.eval env [x, y]) :=
  node_runs (.cons ha (.cons hb .nil))

theorem node3_runs {op : Op} {a b c : Id} {x y z : LaneWord} (ha : Denotes env G a x)
    (hb : Denotes env G b y) (hc : Denotes env G c z) :
    Runs env r G (node op [a, b, c]) fun G' id => Denotes env G' id (op.eval env [x, y, z]) :=
  node_runs (.cons ha (.cons hb (.cons hc .nil)))

theorem lit_runs (value : Word) :
    Runs env r G (lit value) fun G' id => Denotes env G' id fun _ => value :=
  (node_runs .nil).weaken fun _ _ h => h.congr fun _ => by simp [Op.eval]

theorem readS_runs (index : SReg) :
    Runs env r G (readS index) fun G' id => Denotes env G' id fun _ => r.sgpr index := by
  intro S describes le
  have here := describes.sgpr index
  unfold readS
  split at here
  · rename_i id found
    rw [found]
    exact ⟨describes, .refl _, here⟩
  · rename_i found
    rw [found]
    have added := Graph.push_added env describes.wf (.sgpr index) (args := []) (by simp)
    have extended := describes.extend added.wf added.le
    have new : Denotes env (S.graph.push (.sgpr index) []).1 (S.graph.push (.sgpr index) []).2
        fun _ => r.sgpr index := ⟨added.bound, by rw [added.value, here]; rfl⟩
    refine ⟨{ extended with sgpr := ?_ }, added.le, new⟩
    intro other
    dsimp only
    rw [Table.get_insert]
    by_cases same : other = index
    · subst same; simpa using new
    · simpa [same] using extended.sgpr other

theorem readV_runs (index : VReg) : Runs env r G (readV index) fun G' id =>
    Denotes env G' id fun lane => (r.vgpr index)[lane] := by
  intro S describes le
  have here := describes.vgpr index
  unfold readV
  split at here
  · rename_i id found
    rw [found]
    exact ⟨describes, .refl _, here⟩
  · rename_i found
    rw [found]
    have added := Graph.push_added env describes.wf (.vgpr index) (args := []) (by simp)
    have extended := describes.extend added.wf added.le
    have new : Denotes env (S.graph.push (.vgpr index) []).1 (S.graph.push (.vgpr index) []).2
        fun lane => (r.vgpr index)[lane] := ⟨added.bound, by rw [added.value, here]; rfl⟩
    refine ⟨{ extended with vgpr := ?_ }, added.le, new⟩
    intro other
    dsimp only
    rw [Table.get_insert]
    by_cases same : other = index
    · subst same; simpa using new
    · simpa [same] using extended.vgpr other

theorem readScc_runs :
    Runs env r G readScc fun G' id => Denotes env G' id fun _ => flag r.scc := by
  intro S describes le
  have here := describes.scc
  unfold readScc
  split at here
  · rename_i id found
    rw [found]
    exact ⟨describes, .refl _, here⟩
  · rename_i found
    rw [found]
    have added := Graph.push_added env describes.wf .scc (args := []) (by simp)
    have extended := describes.extend added.wf added.le
    have new : Denotes env (S.graph.push .scc []).1 (S.graph.push .scc []).2
        fun _ => flag r.scc := ⟨added.bound, by rw [added.value, here]; rfl⟩
    exact ⟨{ extended with scc := new }, added.le, new⟩

theorem ssrc_runs (source : SSrc) :
    Runs env r G (ssrc source) fun G' id => Denotes env G' id fun _ => r.ssrc source := by
  cases source with
  | reg index => exact readS_runs index
  | lit value => exact lit_runs value

theorem vsrc_runs (source : VSrc) : Runs env r G (vsrc source) fun G' id =>
    Denotes env G' id fun lane => r.vsrc lane source := by
  cases source with
  | vgpr index => exact readV_runs index
  | scalar source => exact ssrc_runs source

theorem half_regs_pair (r : Regs) (low : SReg) (high : Bool) :
    half high (r.pair low) = if high then r.sgpr (low + 1) else r.sgpr low :=
  Simplify.half_pair high _ _

theorem ssrc64_runs (source : SSrc64) : Runs env r G (ssrc64 source) fun G' ids =>
    Denotes env G' ids.1 (fun _ => half false (r.ssrc64 source)) ∧
      Denotes env G' ids.2 (fun _ => half true (r.ssrc64 source)) := by
  cases source with
  | reg low =>
    refine .bind (readS_runs low) fun G1 a _ ha => .bind (readS_runs _) fun G2 b _ hb =>
      .pure fun G3 _ => ⟨?_, ?_⟩
    · exact (ha.mono (by extends)).congr fun _ => (half_regs_pair r low false).symm
    · exact (hb.mono (by extends)).congr fun _ => (half_regs_pair r low true).symm
  | lit value =>
    exact .bind (lit_runs _) fun G1 a _ ha => .bind (lit_runs _) fun G2 b _ hb =>
      .pure fun G3 _ => ⟨by known, by known⟩

theorem execMask_runs : Runs env r G execMask fun G' ids =>
    Denotes env G' ids.1 (fun _ => r.sgpr execReg) ∧
      Denotes env G' ids.2 (fun _ => r.sgpr (execReg + 1)) :=
  .bind (readS_runs _) fun _ _ _ _ => .bind (readS_runs _) fun _ _ _ _ =>
    .pure fun _ _ => ⟨by known, by known⟩

theorem maskOf_exec (r : Regs) : maskOf (r.sgpr execReg) (r.sgpr (execReg + 1)) = r.exec := rfl

theorem active_runs :
    Runs env r G active fun G' id => Denotes env G' id fun lane => flag r.exec[lane] :=
  .bind execMask_runs fun _ _ _ h => by
    obtain ⟨low, high⟩ := h
    exact node2_runs low high

/-- An operation without a shared form is applied as it is, so its case holds by definition. -/
theorem vop1Node_runs (op : VOp1) {a : Id} {x : LaneWord} (ha : Denotes env G a x) :
    Runs env r G (vop1Node op a) fun G' id => Denotes env G' id fun lane => op.eval (x lane) := by
  unfold vop1Node
  split
  · exact .pure fun _ le => ha.mono le
  all_goals exact node1_runs ha

theorem vop2Node_runs (op : VOp2) {a b : Id} {x y : LaneWord} (ha : Denotes env G a x)
    (hb : Denotes env G b y) : Runs env r G (vop2Node op a b) fun G' id =>
      Denotes env G' id fun lane => op.eval (x lane) (y lane) := by
  unfold vop2Node
  split
  · exact node2_runs ha hb
  · exact node2_runs ha hb
  · exact node2_runs hb ha
  · exact node2_runs hb ha
  all_goals exact node2_runs ha hb

theorem vop3Node_runs (op : VOp3) {a b c : Id} {x y z : LaneWord} (ha : Denotes env G a x)
    (hb : Denotes env G b y) (hc : Denotes env G c z) :
    Runs env r G (vop3Node op a b c) fun G' id =>
      Denotes env G' id fun lane => op.eval (x lane) (y lane) (z lane) := by
  unfold vop3Node
  split
  · exact .bind (node2_runs ha hb) fun _ _ le h => node2_runs h (hc.mono le)
  · exact .bind (node2_runs ha hb) fun _ _ le h => node2_runs h (hc.mono le)
  · exact node3_runs ha hb hc

theorem sop2Node_runs (op : SOp2) {a b : Id} {x y : Word} (ha : Denotes env G a fun _ => x)
    (hb : Denotes env G b fun _ => y) : Runs env r G (sop2Node op a b) fun G' id =>
      Denotes env G' id fun _ => op.eval x y := by
  unfold sop2Node
  split
  all_goals exact node2_runs ha hb

end Computations

/-- A symbolic write describes a register write. -/
inductive WriteIs (env : Env) (G : Graph) : Write → RegWrite → Prop where
  | s {dst id value} (h : Denotes env G id fun _ => value) : WriteIs env G (.s dst id) (.s dst value)
  | v {dst condition id mask value} (enabled : Denotes env G condition fun lane => flag mask[lane])
      (h : Denotes env G id fun lane => value[lane]) :
      WriteIs env G (.v dst condition id) (.v dst mask value)
  | scc {id value} (h : Denotes env G id fun _ => flag value) : WriteIs env G (.scc id) (.scc value)

theorem WriteIs.mono {env : Env} {G G' : Graph} {write : Write} {concrete : RegWrite}
    (h : WriteIs env G write concrete) (le : G.Le G') : WriteIs env G' write concrete := by
  cases h with
  | s h => exact .s (h.mono le)
  | v enabled h => exact .v (enabled.mono le) (h.mono le)
  | scc h => exact .scc (h.mono le)

/-- A symbolic target describes a program counter. -/
inductive TargetIs (env : Env) (G : Graph) : Target → Nat → Prop where
  | pc {next} : TargetIs env G (.pc next) next
  | branch {condition yes no} {value : Bool} (h : Denotes env G condition fun _ => flag value) :
      TargetIs env G (.branch condition yes no) (if value then yes else no)

/-- The byte address of word `k`, or none where a buffer has no such word. -/
def Address.byte? (env : Env) (G : Graph) (k : Nat) (lane : Fin 64) : Address → Option Nat
  | .lds offset delta => some ((G.value env offset lane).toNat + (delta + 4 * k))
  | .global low high offset delta => some
      ((pair (G.value env low lane) (G.value env high lane)).toNat +
        (G.value env offset lane).toNat + (delta + 4 * k))
  | .buffer low high offset records delta =>
    if (G.value env offset lane).toNat + (delta + 4 * k) < (G.value env records lane).toNat then some
      ((pair (G.value env low lane) (G.value env high lane)).toNat +
        (G.value env offset lane).toNat + (delta + 4 * k))
    else none

def Address.space : Address → Space
  | .lds .. => .lds
  | .global .. | .buffer .. => .global

def Address.ids : Address → List Id
  | .lds offset _ => [offset]
  | .global low high offset _ => [low, high, offset]
  | .buffer low high offset records _ => [low, high, offset, records]

/-- The concrete operation. Scalar operands are read in lane 0. -/
def SymOp.denote (env : Env) (G : Graph) : SymOp → Pending
  | .sload dst low high delta count => .sload dst ((List.range count).map fun k =>
      (pair (G.value env low 0) (G.value env high 0)).toNat + (delta + 4 * k))
  | .vload dst low high address count =>
    .vload address.space dst (maskOf (G.value env low 0) (G.value env high 0))
      ((List.range count).map fun k => Vector.ofFn fun lane => address.byte? env G k lane)
  | .store low high address data =>
    .store address.space ((List.finRange 64).flatMap fun lane =>
      if (maskOf (G.value env low 0) (G.value env high 0))[lane] then
        data.zipIdx.filterMap fun entry =>
          (address.byte? env G entry.2 lane).map (·, G.value env entry.1 lane)
      else [])

def SymOp.scalars : SymOp → List Id
  | .sload _ low high _ _ | .vload _ low high _ _ | .store low high _ _ => [low, high]

def SymOp.ids : SymOp → List Id
  | .sload _ low high _ _ => [low, high]
  | .vload _ low high address _ => low :: high :: address.ids
  | .store low high address data => low :: high :: (address.ids ++ data)

/-- A symbolic operation describes a memory operation. -/
structure OpIs (env : Env) (G : Graph) (op : SymOp) (pending : Pending) : Prop where
  bound : ∀ id ∈ op.ids, id < G.size
  uniform : ∀ id ∈ op.scalars, ∀ lane, G.value env id lane = G.value env id 0
  eq : op.denote env G = pending

theorem Address.byte?_congr {env : Env} {G G' : Graph} {address : Address}
    (h : ∀ id ∈ address.ids, G'.value env id = G.value env id) (k : Nat) (lane : Fin 64) :
    address.byte? env G' k lane = address.byte? env G k lane := by
  cases address <;> simp only [Address.ids, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at h <;> simp only [Address.byte?, h]

theorem SymOp.scalars_subset (op : SymOp) : op.scalars ⊆ op.ids := by
  cases op <;> simp [SymOp.scalars, SymOp.ids]

theorem SymOp.denote_congr {env : Env} {G G' : Graph} {op : SymOp}
    (h : ∀ id ∈ op.ids, G'.value env id = G.value env id) : op.denote env G' = op.denote env G := by
  cases op with
  | sload =>
    simp only [SymOp.ids, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at h
    simp only [SymOp.denote, h]
  | vload dst low high address count =>
    simp only [SymOp.ids, List.mem_cons, forall_eq_or_imp] at h
    simp only [SymOp.denote, h.1, h.2.1, Address.byte?_congr h.2.2]
  | store low high address data =>
    simp only [SymOp.ids, List.mem_cons, List.mem_append, forall_eq_or_imp] at h
    simp only [SymOp.denote, h.1, h.2.1, Address.byte?_congr fun id m => h.2.2 id (.inl m)]
    refine congrArg (Pending.store _) (List.flatMap_congr fun lane _ => ?_)
    split
    · refine List.filterMap_congr fun entry member => ?_
      rw [h.2.2 entry.1 (.inr (List.fst_mem_of_mem_zipIdx member))]
    · rfl

theorem OpIs.mono {env : Env} {G G' : Graph} {op : SymOp} {pending : Pending}
    (h : OpIs env G op pending) (le : G.Le G') : OpIs env G' op pending where
  bound id member := lt_of_lt_of_le (h.bound id member) le.size
  uniform id member lane := by
    rw [le.value env id (h.bound id (op.scalars_subset member))]
    exact h.uniform id member lane
  eq := (SymOp.denote_congr fun id member => le.value env id (h.bound id member)).trans h.eq

/-- These are the second and fourth words of a raw buffer resource. -/
def RawWords (word1 word3 : Word) : Prop := word1.extractLsb' 16 16 = 0 ∧ word3 = 0x27000

/-- A symbolic effect describes an effect. Nothing is claimed for an unsupported instruction, which
`step` rejects. -/
inductive EffectIs (env : Env) (G : Graph) : SymEffect → Effect → Prop where
  | regs {writes concrete target pc} (h : List.Forall₂ (WriteIs env G) writes concrete)
      (next : TargetIs env G target pc) : EffectIs env G (.regs writes target) (.regs concrete pc)
  | memory {queue op pending} (h : OpIs env G op pending) :
      EffectIs env G (.memory queue op none) (.memory queue pending)
  | buffer {queue op pending id1 id3 word1 word3 effect} (h : OpIs env G op pending)
      (h1 : Denotes env G id1 fun _ => word1) (h3 : Denotes env G id3 fun _ => word3)
      (raw : RawWords word1 word3 → effect = .memory queue pending) :
      EffectIs env G (.memory queue op (some (id1, id3))) effect
  | wait {vm lgkm} : EffectIs env G (.wait vm lgkm) (.wait vm lgkm)
  | barrier : EffectIs env G .barrier .barrier
  | exit : EffectIs env G .exit .exit
  | unsupported {effect} : EffectIs env G .unsupported effect

section Effects

variable {env : Env} {r : Regs} {G : Graph}

theorem writeS64_is {dst : SReg} {low high : Id} {value : BitVec 64}
    (h0 : Denotes env G low fun _ => half false value)
    (h1 : Denotes env G high fun _ => half true value) :
    List.Forall₂ (WriteIs env G) [.s dst low, .s (dst + 1) high] (writeS64 dst value) :=
  .cons (.s h0) (.cons (.s h1) .nil)

theorem half_and (high : Bool) (x y : BitVec 64) : half high (x &&& y) = half high x &&& half high y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [Simplify.getLsbD_half, BitVec.getLsbD_and, hi, decide_true, Bool.true_and]

theorem half_or_eq_zero (x : BitVec 64) : (half false x ||| half true x != 0) = (x != 0) := by
  have key : half false x ||| half true x = 0 ↔ x = 0 := by
    constructor
    · intro zero
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have bit (i : Nat) : (half false x).getLsbD i = false ∧ (half true x).getLsbD i = false := by
        have := congrArg (·.getLsbD i) zero
        simpa [BitVec.getLsbD_or] using this
      rw [show (0 : BitVec 64).getLsbD i = false from BitVec.getLsbD_zero]
      by_cases low : i < 32
      · have := (bit i).1
        rw [Simplify.getLsbD_half] at this
        simpa [low] using this
      · have := (bit (i - 32)).2
        rw [Simplify.getLsbD_half] at this
        simpa [show i - 32 < 32 by omega, show 32 + (i - 32) = i by omega] using this
    · rintro rfl; rfl
  rw [Bool.eq_iff_iff]
  simp only [bne_iff_ne, ne_eq, key]

theorem select_flag (condition : Bool) (x y : Word) :
    (if flag condition = 0 then y else x) = if condition then x else y := by
  cases condition <;> rfl

theorem writeMask_runs {dst : SReg} {condition : Id} {value : Fin 64 → Bool}
    (h : Denotes env G condition fun lane => flag (value lane)) :
    Runs env r G (writeMask dst condition) fun G' writes =>
      List.Forall₂ (WriteIs env G') writes (writeS64 dst (BitVec.ofFnLE value)) := by
  have eq (high : Bool) : ∀ lane : Fin 64,
      (Op.mask high).eval env [fun lane => flag (value lane)] lane =
        half high (BitVec.ofFnLE value) := by
    intro _; simp only [Op.eval, Simplify.flag_ne_zero]
  refine .bind (node1_runs h) fun G1 low _ h0 =>
    .bind (node1_runs (by known)) fun G2 high _ h1 => .pure fun G3 _ => ?_
  exact writeS64_is ((h0.mono (by extends)).congr (eq false)) ((h1.mono (by extends)).congr (eq true))

/-- The masked base of a raw buffer is the base of the semantics. -/
theorem buffer_base (word0 word1 : Word) : (pair word0 (word1 &&& 0xffff)).toNat =
    (word1.extractLsb' 0 16 ++ word0 : BitVec 48).toNat := by
  have low : (word1 &&& 0xffff).toNat = word1.toNat % 2 ^ 16 :=
    Simplify.toNat_and_mask word1 (count := 16) (by omega)
  rw [Simplify.toNat_pair, low, BitVec.toNat_append, Nat.shiftLeft_eq, Nat.mul_comm _ (2 ^ 32),
    ← Nat.two_pow_add_eq_or_of_lt word0.isLt, BitVec.extractLsb'_toNat]
  simp

theorem buffer?_of_raw {resource : SReg}
    (raw : RawWords (r.sgpr (resource + 1)) (r.sgpr (resource + 3))) : r.buffer? resource = some
      ⟨(pair (r.sgpr resource) (r.sgpr (resource + 1) &&& 0xffff)).toNat,
        (r.sgpr (resource + 2)).toNat⟩ := by
  unfold Regs.buffer?
  rw [buffer_base]
  exact ite_eq_left raw

/-- What `effect.bufferAddress` returns. -/
structure BufferIs (env : Env) (r : Regs) (addr : VReg) (resource : SReg) (offset : Nat)
    (G : Graph) (result : Address × Id × Id) : Prop where
  bound : ∀ id ∈ result.1.ids, id < G.size
  space : result.1.space = .global
  byte : ∀ k lane, result.1.byte? env G k lane = Buffer.address?
    ⟨(pair (r.sgpr resource) (r.sgpr (resource + 1) &&& 0xffff)).toNat,
      (r.sgpr (resource + 2)).toNat⟩ ((r.vgpr addr)[lane].toNat + offset + 4 * k)
  word1 : Denotes env G result.2.1 fun _ => r.sgpr (resource + 1)
  word3 : Denotes env G result.2.2 fun _ => r.sgpr (resource + 3)

theorem bufferAddress_runs (addr : VReg) (resource : SReg) (offset : Nat) :
    Runs env r G (effect.bufferAddress addr resource offset)
      (BufferIs env r addr resource offset) := by
  refine .bind (readS_runs _) fun G0 word0 _ h0 => .bind (readS_runs _) fun G1 word1 _ h1 =>
    .bind (readS_runs _) fun G2 records _ h2 => .bind (readS_runs _) fun G3 word3 _ h3 =>
    .bind (readV_runs _) fun G4 address _ h4 => .bind (lit_runs _) fun G5 low16 _ h5 =>
    .bind (node2_runs (by known) h5) fun G6 high _ h6 => .pure fun G7 _ => ?_
  have h0 : Denotes env G7 word0 _ := h0.mono (by extends)
  have h2 : Denotes env G7 records _ := h2.mono (by extends)
  have h4 : Denotes env G7 address _ := h4.mono (by extends)
  have h6 : Denotes env G7 high _ := h6.mono (by extends)
  refine ⟨?_, rfl, ?_, by known, by known⟩
  · simp only [Address.ids, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨h0.bound, h6.bound, h4.bound, h2.bound⟩
  · intro k lane
    simp only [Address.byte?, Buffer.address?, h0.eq, h2.eq, h4.eq, h6.eq, Op.eval, List.map,
      LaneOp.eval, BinOp.eval, Nat.add_assoc]

theorem loads_eq (f : Nat → Fin 64 → Option Nat) (g : Nat → Fin 64 → Option Nat) (count : Nat)
    (h : ∀ k lane, f k lane = g k lane) :
    ((List.range count).map fun k => Vector.ofFn (f k)) =
      (List.range count).map fun k => Vector.ofFn (g k) := by
  rw [show f = g from funext fun k => funext (h k)]

/-- At most one word per lane, written as a list per lane. -/
theorem filterMap_lanes {β : Type} {lanes : List (Fin 64)} {single : Fin 64 → Option β}
    {many : Fin 64 → List β} (h : ∀ lane, (single lane).toList = many lane) :
    lanes.filterMap single = lanes.flatMap many := by
  rw [List.filterMap_eq_flatMap_toList, show many = fun lane => (single lane).toList from
    funext fun lane => (h lane).symm]

/-- The symbolic effect of every instruction describes its effect. -/
theorem effect_sound (instr : Instr) (next : Nat) :
    Runs env r G (effect instr next) fun G' e => EffectIs env G' e (instr.effect r next) := by
  cases instr with
  | nop states => exact .pure fun _ _ => .regs .nil .pc
  | branch offset => exact .pure fun _ _ => .regs .nil .pc
  | endpgm => exact .pure fun _ _ => .exit
  | barrier => exact .pure fun _ _ => .barrier
  | waitcnt vm lgkm => exact .pure fun _ _ => .wait
  | smov dst src =>
    exact .bind (ssrc_runs src) fun _ _ _ h => .pure fun _ _ =>
      .regs (.cons (.s (by known)) .nil) .pc
  | smov64 dst src =>
    exact .bind (ssrc64_runs src) fun _ _ _ h => .pure fun _ le =>
      .regs (writeS64_is (h.1.mono le) (h.2.mono le)) .pc
  | sop2 op dst a b =>
    refine .bind (ssrc_runs a) fun _ _ _ ha => .bind (ssrc_runs b) fun _ _ _ hb =>
      .bind readScc_runs fun _ _ _ hc => .bind (sop2Node_runs op (by known) (by known))
      fun _ value _ hv => .bind (node3_runs (by known) (by known) (by known)) fun _ carry _ hs =>
      .pure fun G' _ => .regs (.cons (.s (by known)) (.cons (.scc ?_) .nil)) .pc
    refine (hs.mono (by extends)).congr fun lane => ?_
    simp only [Op.eval, List.map, LaneOp.eval, Simplify.flag_ne_zero]
  | sand64 dst a b =>
    refine .bind (ssrc64_runs a) fun _ a _ ha => ?_
    obtain ⟨a0, a1⟩ := ha
    refine .bind (ssrc64_runs b) fun _ b _ hb => ?_
    obtain ⟨b0, b1⟩ := hb
    refine .bind (node2_runs (a0.mono (by extends)) b0) fun _ low _ h0 =>
      .bind (node2_runs (a1.mono (by extends)) (b1.mono (by extends))) fun _ high _ h1 =>
      .bind (node2_runs (h0.mono (by extends)) h1) fun _ either _ h2 =>
      .bind (node1_runs h2) fun _ scc _ h3 => .pure fun G' _ => .regs ?_ .pc
    refine .cons (.s ((h0.mono (by extends)).congr fun _ => ?_))
      (.cons (.s ((h1.mono (by extends)).congr fun _ => ?_))
      (.cons (.scc ((h3.mono (by extends)).congr fun _ => ?_)) .nil))
    · exact (half_and false _ _).symm
    · exact (half_and true _ _).symm
    · simp only [Op.eval, List.map, LaneOp.eval, BinOp.eval, ← half_and, half_or_eq_zero]
  | scselect64 dst a b =>
    refine .bind readScc_runs fun _ scc _ hc => .bind (ssrc64_runs a) fun _ a _ ha => ?_
    obtain ⟨a0, a1⟩ := ha
    refine .bind (ssrc64_runs b) fun _ b _ hb => ?_
    obtain ⟨b0, b1⟩ := hb
    refine .bind (node3_runs (hc.mono (by extends)) (a0.mono (by extends)) b0) fun _ low _ h0 =>
      .bind (node3_runs (hc.mono (by extends)) (a1.mono (by extends)) (b1.mono (by extends))) fun _ high _ h1 => .pure fun G' _ =>
      .regs (writeS64_is ((h0.mono (by extends)).congr fun _ => ?_)
        ((h1.mono (by extends)).congr fun _ => ?_)) .pc <;>
    · simp only [Op.eval, List.map, LaneOp.eval]
      cases r.scc <;> rfl
  | scmpEqU32 a b =>
    exact .bind (ssrc_runs a) fun _ _ _ ha => .bind (ssrc_runs b) fun _ _ _ hb =>
      .bind (node2_runs (by known) (by known)) fun _ _ _ h => .pure fun _ _ =>
      .regs (.cons (.scc (by known)) .nil) .pc
  | sload count dst base offset =>
    refine .bind (readS_runs _) fun _ low _ h0 => .bind (readS_runs _) fun _ high _ h1 =>
      .pure fun G' _ => .memory ⟨?_, ?_, ?_⟩ <;>
    · have h0 : Denotes env G' low _ := h0.mono (by extends)
      have h1 : Denotes env G' high _ := h1.mono (by extends)
      simp [SymOp.ids, SymOp.scalars, SymOp.denote, h0.eq, h1.eq, h0.bound, h1.bound, Regs.pair,
        pair, Nat.add_assoc]
  | readfirstlane dst src =>
    refine .bind execMask_runs fun _ _ _ h => ?_
    obtain ⟨low, high⟩ := h
    exact .bind (readV_runs _) fun _ _ _ ha => .bind (node3_runs (by known) (by known) (by known)) fun _ _ _ h =>
      .pure fun _ _ => .regs (.cons (.s (by known)) .nil) .pc
  | vop1 op dst a =>
    refine .bind active_runs fun _ mask _ hm => .bind (vsrc_runs a) fun _ a _ ha =>
      .bind (vop1Node_runs op (by known)) fun _ value _ hv => .pure fun G' _ =>
      .regs (.cons (.v (by known) ?_) .nil) .pc
    exact (hv.mono (by extends)).congr fun _ => by simp
  | vop2 op dst a b =>
    refine .bind active_runs fun _ mask _ hm => .bind (vsrc_runs a) fun _ a _ ha =>
      .bind (vsrc_runs b) fun _ b _ hb => .bind (vop2Node_runs op (by known) (by known))
      fun _ value _ hv => .pure fun G' _ => .regs (.cons (.v (by known) ?_) .nil) .pc
    exact (hv.mono (by extends)).congr fun _ => by simp
  | vop3 op dst a b c =>
    refine .bind active_runs fun _ mask _ hm => .bind (vsrc_runs a) fun _ a _ ha =>
      .bind (vsrc_runs b) fun _ b _ hb => .bind (vsrc_runs c) fun _ c _ hc =>
      .bind (vop3Node_runs op (by known) (by known) (by known))
      fun _ value _ hv => .pure fun G' _ => .regs (.cons (.v (by known) ?_) .nil) .pc
    exact (hv.mono (by extends)).congr fun _ => by simp
  | vcmpGtI32 dst a b =>
    refine .bind active_runs fun _ mask _ hm => .bind (vsrc_runs a) fun _ x _ ha =>
      .bind (vsrc_runs b) fun _ y _ hb => .bind (node2_runs (by known) (by known)) fun _ greater _ hg =>
      .bind (lit_runs _) fun _ disabled _ hz => .bind (node3_runs (by known) (by known) (by known))
      fun G1 condition _ hc => ?_
    have hc : Denotes env G1 condition fun lane =>
        flag (r.exec[lane] && (r.vsrc lane b).slt (r.vsrc lane a)) := hc.congr fun lane => by
      simp only [Op.eval, List.map, LaneOp.eval]
      cases r.exec[lane] <;> rfl
    exact .bind (writeMask_runs hc) fun _ _ _ h => .pure fun _ le =>
      .regs (h.imp fun _ _ w => w.mono le) .pc
  | vcndmask dst a b mask =>
    refine .bind active_runs fun _ enabled _ hm => .bind (vsrc_runs a) fun _ x _ ha =>
      .bind (vsrc_runs b) fun _ y _ hb => .bind (readS_runs _) fun _ low _ h0 =>
      .bind (readS_runs _) fun _ high _ h1 => .bind (node2_runs (by known) (by known)) fun _ c _ hc =>
      .bind (node3_runs (by known) (by known) (by known)) fun _ value _ hv => .pure fun G' _ =>
      .regs (.cons (.v (by known) ?_) .nil) .pc
    refine (hv.mono (by extends)).congr fun lane => ?_
    simp only [Op.eval, List.map, LaneOp.eval, select_flag, Simplify.maskOf_get]
    simp [Regs.pair, pair]
  | movDpp dst src select =>
    refine .bind active_runs fun _ mask _ hm => .bind execMask_runs fun _ _ _ h => ?_
    obtain ⟨low, high⟩ := h
    refine .bind (readV_runs _) fun _ _ _ ha => .bind (node3_runs (low.mono (by extends)) (high.mono (by extends)) ha)
      fun _ value _ h => .pure fun G' _ => .regs (.cons (.v (by known) ?_) .nil) .pc
    refine (h.mono (by extends)).congr fun lane => ?_
    simp only [Op.eval, maskOf_exec, Fin.getElem_fin, Vector.getElem_ofFn]
    rfl
  | pk2 op dst a b =>
    refine .bind active_runs fun _ mask _ hm => .bind (readV_runs _) fun _ _ _ a0 =>
      .bind (readV_runs _) fun _ _ _ b0 => .bind (readV_runs _) fun _ _ _ a1 =>
      .bind (readV_runs _) fun _ _ _ b1 => .bind (node2_runs (by known) (by known)) fun _ low _ h0 =>
      .bind (node2_runs (by known) (by known)) fun _ high _ h1 => .pure fun G' _ =>
      .regs (.cons (.v (by known) ?_) (.cons (.v (by known) ?_) .nil)) .pc
    · exact (h0.mono (by extends)).congr fun _ => by
        cases op <;> simp [Op.eval, pk2Op, LaneOp.eval, PkOp2.eval]
    · exact (h1.mono (by extends)).congr fun _ => by
        cases op <;> simp [Op.eval, pk2Op, LaneOp.eval, PkOp2.eval]
  | pkFma dst a b c =>
    refine .bind active_runs fun _ mask _ hm => .bind (readV_runs _) fun _ _ _ a0 =>
      .bind (readV_runs _) fun _ _ _ b0 => .bind (readV_runs _) fun _ _ _ c0 =>
      .bind (readV_runs _) fun _ _ _ a1 => .bind (readV_runs _) fun _ _ _ b1 =>
      .bind (readV_runs _) fun _ _ _ c1 => .bind (node3_runs (by known) (by known) (by known)) fun _ low _ h0 =>
      .bind (node3_runs (by known) (by known) (by known)) fun _ high _ h1 => .pure fun G' _ =>
      .regs (.cons (.v (by known) ?_) (.cons (.v (by known) ?_) .nil)) .pc
    · exact (h0.mono (by extends)).congr fun _ => by simp [Op.eval, LaneOp.eval]
    · exact (h1.mono (by extends)).congr fun _ => by simp [Op.eval, LaneOp.eval]
  | bufferLoad count dst addr resource offset =>
    refine .bind execMask_runs fun _ mask _ h => ?_
    obtain ⟨low, high⟩ := h
    refine .bind (bufferAddress_runs addr resource offset) fun G1 result _ h => .pure fun G' le => ?_
    have low : Denotes env G1 mask.1 _ := low.mono (by extends)
    have high : Denotes env G1 mask.2 _ := high.mono (by extends)
    refine .buffer (OpIs.mono ⟨?_, ?_, rfl⟩ le) (h.word1.mono le) (h.word3.mono le) ?_
    · simp only [SymOp.ids, List.mem_cons, forall_eq_or_imp]
      exact ⟨low.bound, high.bound, h.bound⟩
    · simp [SymOp.scalars, low.eq, high.eq]
    · intro raw
      simp only [Instr.effect, buffer?_of_raw raw, SymOp.denote, low.eq, high.eq, maskOf_exec,
        h.space, h.byte]
  | bufferStore src addr resource offset =>
    refine .bind execMask_runs fun _ mask _ h => ?_
    obtain ⟨low, high⟩ := h
    refine .bind (readV_runs _) fun _ data _ hd =>
      .bind (bufferAddress_runs addr resource offset) fun G1 result _ h => .pure fun G' le => ?_
    have low : Denotes env G1 mask.1 _ := low.mono (by extends)
    have high : Denotes env G1 mask.2 _ := high.mono (by extends)
    have hd : Denotes env G1 data _ := hd.mono (by extends)
    refine .buffer (OpIs.mono ⟨?_, ?_, rfl⟩ le) (h.word1.mono le) (h.word3.mono le) ?_
    · simp only [SymOp.ids, List.mem_cons, List.mem_append, List.not_mem_nil, or_false,
        forall_eq_or_imp]
      refine ⟨low.bound, high.bound, ?_⟩
      rintro id (member | rfl)
      · exact h.bound id member
      · exact hd.bound
    · simp [SymOp.scalars, low.eq, high.eq]
    · intro raw
      simp only [Instr.effect, buffer?_of_raw raw, SymOp.denote, low.eq, high.eq, maskOf_exec,
        h.space, h.byte]
      refine congrArg (fun writes => Effect.memory .vm (.store .global writes))
        (filterMap_lanes fun lane => ?_)
      split
      · simp only [List.zipIdx_cons, List.zipIdx_nil, List.filterMap_cons, List.filterMap_nil,
          Nat.mul_zero, Nat.add_zero, hd.eq]
        split <;> simp_all
      · rfl
  | dsWrite64 addr data offset =>
    refine .bind execMask_runs fun _ mask _ h => ?_
    obtain ⟨low, high⟩ := h
    refine .bind (readV_runs _) fun _ address _ ha => .bind (readV_runs _) fun _ first _ h0 =>
      .bind (readV_runs _) fun _ second _ h1 => .pure fun G' _ => .memory ?_
    have low : Denotes env G' mask.1 _ := low.mono (by extends)
    have high : Denotes env G' mask.2 _ := high.mono (by extends)
    have ha : Denotes env G' address _ := ha.mono (by extends)
    have h0 : Denotes env G' first _ := h0.mono (by extends)
    have h1 : Denotes env G' second _ := h1.mono (by extends)
    refine ⟨?_, ?_, ?_⟩
    · simp [SymOp.ids, Address.ids, low.bound, high.bound, ha.bound, h0.bound, h1.bound]
    · simp [SymOp.scalars, low.eq, high.eq]
    · simp only [SymOp.denote, low.eq, high.eq, maskOf_exec, Address.space, Address.byte?, ha.eq,
        h0.eq, h1.eq, List.zipIdx_cons, List.zipIdx_nil, List.filterMap_cons, List.filterMap_nil,
        Option.map_some, Nat.mul_zero, Nat.add_zero, Nat.zero_add, Nat.mul_one, Nat.add_assoc]
  | dsRead32 dst addr offset =>
    refine .bind execMask_runs fun _ mask _ h => ?_
    obtain ⟨low, high⟩ := h
    refine .bind (readV_runs _) fun _ address _ ha => .pure fun G' _ => .memory ?_
    have low : Denotes env G' mask.1 _ := low.mono (by extends)
    have high : Denotes env G' mask.2 _ := high.mono (by extends)
    have ha : Denotes env G' address _ := ha.mono (by extends)
    refine ⟨?_, ?_, ?_⟩
    · simp [SymOp.ids, Address.ids, low.bound, high.bound, ha.bound]
    · simp [SymOp.scalars, low.eq, high.eq]
    · simp [SymOp.denote, low.eq, high.eq, maskOf_exec, Address.space, Address.byte?, ha.eq]

end Effects

end AMDGPU.Symbolic
