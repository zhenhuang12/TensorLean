import AMDGPU.Symbolic.MetaTheory.BitRules
import AMDGPU.Symbolic.MetaTheory.LaneRules
import AMDGPU.Symbolic.SymRegs

/-!
The symbolic effect of an instruction describes `Instr.effect`. `Describes` relates symbolic to
concrete registers, bit for bit and in every lane. `effect_sound` covers every instruction, for all
register contents, all masks and all environments.
-/

namespace AMDGPU.Symbolic

theorem binRules_sound (op : BinOp) : (binRules op).Sound := by
  intro env G value op' args result consistent found
  unfold binRules at found
  cases tried : mayRewrite G op args
  · rw [tried] at found; cases found
  · rw [tried] at found
    refine firstMatch_sound (fun rule member => ?_) env G value op' args result consistent found
    rcases List.mem_append.mp member with member | member
    · exact Simplify.wordRules_sound _ rule member
    · obtain rfl := List.mem_singleton.mp member
      exact Simplify.lowBits_sound

theorem rules_sound (op : Op) : ∀ rule ∈ rules op, rule.Sound := by
  intro rule member
  unfold rules at member
  split at member
  · obtain rfl := List.mem_singleton.mp member
    exact binRules_sound _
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

/-- Changing the table of shared nodes changes no register. -/
theorem SymRegs.Describes.share {S : SymRegs} (h : S.Describes env r) (shared : Table Id) :
    ({ S with shared }).Describes env r := ⟨h.wf, h.sgpr, h.vgpr, h.scc⟩

/-- A node that `holds` accepts has the value of the operation. -/
theorem holds_value {G : Graph} (wf : G.Wf) {id : Id} {op : Op} {args : List Id}
    (h : G.holds id op args = true) : Denotes env G id (op.eval env (args.map (G.value env))) := by
  unfold Graph.holds at h
  split at h
  · rename_i found
    refine ⟨Graph.lt_size_of_get found, ?_⟩
    rw [Graph.value_of_get env wf found, beq_iff.mp h]
  · rename_i found
    rw [Bool.and_eq_true, beq_iff, beq_iff] at h
    refine ⟨Graph.lt_size_of_get found, ?_⟩
    rw [Graph.value_of_get env wf found, h.1, h.2]
  · rename_i low high value found
    rw [Bool.and_eq_true, beq_iff] at h
    refine ⟨Graph.lt_size_of_get found, ?_⟩
    rw [Graph.value_of_get env wf found, h.1]
    funext lane
    have on := Simplify.allLanes_eval (wf.consistent env) h.2 lane lane
    change _ = flag (maskOf (G.value env low lane) (G.value env high lane))[lane]
    rw [on]
    rfl
  · cases h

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
  have new : Outcome env r S (newNode op args S) fun G' id =>
      Denotes env G' id (op.eval env values) :=
    ⟨describes.extend added.wf added.le, added.le, added.bound, by
      rw [← eq]; exact added.value⟩
  have shared (key : Nat) : Outcome env r S (share key (newNode op args S)) fun G' id =>
      Denotes env G' id (op.eval env values) := ⟨new.describes.share _, new.le, new.post⟩
  unfold node
  split
  · exact new
  · rw [force_eq]
    split
    · exact shared _
    · rename_i id _
      cases holds : S.graph.holds id op args
      · exact shared _
      · exact ⟨describes, .refl _, by rw [← eq]; exact holds_value describes.wf holds⟩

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

theorem node4_runs {op : Op} {a b c d : Id} {x y z w : LaneWord} (ha : Denotes env G a x)
    (hb : Denotes env G b y) (hc : Denotes env G c z) (hd : Denotes env G d w) :
    Runs env r G (node op [a, b, c, d]) fun G' id =>
      Denotes env G' id (op.eval env [x, y, z, w]) :=
  node_runs (.cons ha (.cons hb (.cons hc (.cons hd .nil))))

theorem lit_runs (value : Word) :
    Runs env r G (lit value) fun G' id => Denotes env G' id fun _ => value :=
  (node_runs .nil).weaken fun _ _ h => h.congr fun _ => by simp [Op.eval]

theorem readS_runs (index : SReg) :
    Runs env r G (readS index) fun G' id => Denotes env G' id fun _ => r.sgpr index := by
  intro S describes le
  have here := describes.sgpr index
  unfold readS
  rw [force_eq]
  dsimp only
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
  rw [force_eq]
  dsimp only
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

theorem bin_runs {op : BinOp} {a b : Id} {x y : LaneWord} (ha : Denotes env G a x)
    (hb : Denotes env G b y) :
    Runs env r G (binNode op a b) fun G' id => Denotes env G' id fun lane => op.eval (x lane) (y lane) :=
  node2_runs ha hb

/-- An operation without a shared form is applied as it is, so its case holds by definition. -/
theorem vop1Node_runs (op : VOp1) {a : Id} {x : LaneWord} (ha : Denotes env G a x) :
    Runs env r G (vop1Node op a) fun G' id => Denotes env G' id fun lane => op.eval (x lane) := by
  unfold vop1Node
  split
  · exact .pure fun _ le => ha.mono le
  all_goals exact node1_runs ha

/-- Two operations in a row. -/
theorem bin2_runs {first second : BinOp} {a b c : Id} {x y z : LaneWord} (ha : Denotes env G a x)
    (hb : Denotes env G b y) (hc : Denotes env G c z) :
    Runs env r G (do binNode second (← binNode first a b) c) fun G' id => Denotes env G' id
      fun lane => second.eval (first.eval (x lane) (y lane)) (z lane) :=
  .bind (bin_runs ha hb) fun _ _ le h => bin_runs h (hc.mono le)

theorem vop2Node_runs (op : VOp2) {a b : Id} {x y : LaneWord} (ha : Denotes env G a x)
    (hb : Denotes env G b y) : Runs env r G (vop2Node op a b) fun G' id =>
      Denotes env G' id fun lane => op.eval (x lane) (y lane) := by
  cases op with
  | lshlrev => exact bin_runs hb ha
  | lshrrev => exact bin_runs hb ha
  | mulU24 =>
    exact .bind (lit_runs _) fun _ low _ hl => .bind (bin_runs (by known) hl) fun _ _ _ h0 =>
      .bind (bin_runs (by known) (by known)) fun _ _ _ h1 => bin_runs (by known) h1
  | andWord1 =>
    exact .bind (lit_runs _) fun _ _ _ h16 => .bind (bin_runs (by known) h16) fun _ _ _ h0 =>
      bin_runs h0 (by known)
  | subU32 => exact bin_runs ha hb
  | ashrrev => exact bin_runs hb ha
  | and | or | xor | addU32 | mulLoU32 => exact bin_runs ha hb
  | cvtPkBf16 target => exact node2_runs (op := .lanes (.vop2 (.cvtPkBf16 target))) ha hb
  | _ => exact node2_runs (op := .lanes (.vop2 _)) ha hb

theorem vop3Node_runs (op : VOp3) {a b c : Id} {x y z : LaneWord} (ha : Denotes env G a x)
    (hb : Denotes env G b y) (hc : Denotes env G c z) :
    Runs env r G (vop3Node op a b c) fun G' id =>
      Denotes env G' id fun lane => op.eval (x lane) (y lane) (z lane) := by
  cases op with
  | addLshl | add3 | xad | lshlAdd | lshlOr | andOr | or3 => exact bin2_runs ha hb hc
  | _ => exact node3_runs (op := .lanes (.vop3 _)) ha hb hc

theorem sop2Node_runs (op : SOp2) {a b : Id} {x y : Word} (ha : Denotes env G a fun _ => x)
    (hb : Denotes env G b fun _ => y) : Runs env r G (sop2Node op a b) fun G' id =>
      Denotes env G' id fun _ => op.eval x y := by
  cases op <;> exact bin_runs ha hb

theorem fsrc_runs (target : AMDGPU.Target) (operand : FSrc) : Runs env r G (fsrc target operand) fun G' id =>
    Denotes env G' id fun lane => r.fsrc target lane operand := by
  obtain ⟨source, negative⟩ := operand
  refine .bind (vsrc_runs source) fun _ _ _ h => ?_
  cases negative
  · exact .pure fun _ le => h.mono le
  · exact node1_runs (op := .lanes (.neg target)) h

/-- A computation for each entry of a list. -/
theorem each_runs {α β : Type} {compute : α → SymM β} {post : α → Graph → β → Prop}
    (mono : ∀ entry {G G' : Graph} value, G.Le G' → post entry G value → post entry G' value) :
    ∀ {list : List α} {G : Graph},
      (∀ entry ∈ list, ∀ G', G.Le G' → Runs env r G' (compute entry) (post entry)) →
      Runs env r G (each compute list) fun G' values =>
        List.Forall₂ (fun entry value => post entry G' value) list values
  | [], _, _ => .pure fun _ _ => .nil
  | first :: rest, G, one =>
    .bind (one first (by simp) G (.refl G)) fun G1 _ le h =>
      .bind (each_runs mono fun entry member G' le' =>
        one entry (List.mem_cons_of_mem _ member) G' (le.trans le')) fun G2 _ le' hs =>
      .pure fun G3 le'' => .cons (mono first _ (le'.trans le'') h)
        (hs.imp fun _ _ here => mono _ _ le'' here)

theorem readVs_runs (list : List VReg) : Runs env r G (each readV list) fun G' ids =>
    List.Forall₂ (fun index id => Denotes env G' id fun lane => (r.vgpr index)[lane]) list ids :=
  each_runs (fun _ _ _ _ le h => h.mono le) fun index _ _ _ => readV_runs index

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

/-- A symbolic jump describes a program counter. -/
inductive JumpIs (env : Env) (G : Graph) : Jump → Nat → Prop where
  | pc {next} : JumpIs env G (.pc next) next
  | branch {condition yes no pc} {value : Bool} (h : Denotes env G condition fun _ => flag value)
      (eq : pc = if value then yes else no) : JumpIs env G (.branch condition yes no) pc

/-- The byte address `delta` bytes after an address, or none where a buffer has no such word. -/
def Address.byte? (env : Env) (G : Graph) (delta : Nat) (lane : Fin 64) : Address → Option Nat
  | .lds offset => some ((G.value env offset lane).toNat + delta)
  | .global low high offset => some
      ((pair (G.value env low lane) (G.value env high lane)).toNat +
        (G.value env offset lane).toNat + delta)
  | .buffer low high offset records =>
    if (G.value env offset lane).toNat + delta < (G.value env records lane).toNat then some
      ((pair (G.value env low lane) (G.value env high lane)).toNat +
        (G.value env offset lane).toNat + delta)
    else none

def Address.space : Address → Space
  | .lds .. => .lds
  | .global .. | .buffer .. => .global

def Address.ids : Address → List Id
  | .lds offset => [offset]
  | .global low high offset => [low, high, offset]
  | .buffer low high offset records => [low, high, offset, records]

/-- The mask with these halves. Scalar operands are read in lane 0. -/
def laneMask (env : Env) (G : Graph) (low high : Id) : Lanes Bool :=
  maskOf (G.value env low 0) (G.value env high 0)

/-- The word each lane of a mask writes. -/
def laneWords (env : Env) (G : Graph) (low high : Id) (address : Address) (delta : Nat) (data : Id) :
    List (Nat × Word) :=
  (List.finRange 64).filterMap fun lane =>
    if (laneMask env G low high)[lane] then
      (address.byte? env G delta lane).map (·, G.value env data lane)
    else none

/-- The concrete operation. -/
def SymOp.denote (env : Env) (G : Graph) : SymOp → Pending
  | .sload dst low high delta count => .sload dst ((List.range count).map fun k =>
      (pair (G.value env low 0) (G.value env high 0)).toNat + (delta + 4 * k))
  | .vload dst low high address deltas => .vload address.space dst (laneMask env G low high)
      (deltas.map fun delta => Vector.ofFn fun lane => address.byte? env G delta lane)
  | .store low high address data =>
    .store address.space ((List.finRange 64).flatMap fun lane =>
      if (laneMask env G low high)[lane] then
        data.filterMap fun entry =>
          (address.byte? env G entry.1 lane).map (·, G.value env entry.2 lane)
      else [])
  | .nload form dst low high address delta old => .nload address.space form dst
      (laneMask env G low high) (Vector.ofFn fun lane => address.byte? env G delta lane)
      (Vector.ofFn (G.value env old))
  | .nstore short low high address delta data =>
    .nstore address.space short (laneWords env G low high address delta data)
  | .rmw kind low high address delta data =>
    .rmw address.space kind (laneWords env G low high address delta data)
  | .tload target dst offset delta =>
    .tload dst (Vector.ofFn fun lane => (G.value env offset lane).toNat + delta)
      (device target).transpose16
  | .deliver dst low high values => .deliver dst (laneMask env G low high)
      (values.map fun id => Vector.ofFn (G.value env id))

/-- The operands that have the same word in every lane. -/
def SymOp.scalars : SymOp → List Id
  | .sload _ low high _ _ | .vload _ low high _ _ | .store low high _ _
  | .nload _ _ low high _ _ _ | .nstore _ low high _ _ _ | .rmw _ low high _ _ _
  | .deliver _ low high _ => [low, high]
  | .tload .. => []

def SymOp.ids : SymOp → List Id
  | .sload _ low high _ _ => [low, high]
  | .vload _ low high address _ => low :: high :: address.ids
  | .store low high address data => low :: high :: (address.ids ++ data.map Prod.snd)
  | .nload _ _ low high address _ data | .nstore _ low high address _ data
  | .rmw _ low high address _ data => low :: high :: data :: address.ids
  | .tload _ _ offset _ => [offset]
  | .deliver _ low high values => low :: high :: values

/-- A symbolic operation describes a memory operation. -/
structure OpIs (env : Env) (G : Graph) (op : SymOp) (pending : Pending) : Prop where
  bound : ∀ id ∈ op.ids, id < G.size
  uniform : ∀ id ∈ op.scalars, ∀ lane, G.value env id lane = G.value env id 0
  eq : op.denote env G = pending

theorem Address.byte?_congr {env : Env} {G G' : Graph} {address : Address}
    (h : ∀ id ∈ address.ids, G'.value env id = G.value env id) (delta : Nat) (lane : Fin 64) :
    address.byte? env G' delta lane = address.byte? env G delta lane := by
  cases address <;> simp only [Address.ids, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at h <;> simp only [Address.byte?, h]

theorem laneWords_congr {env : Env} {G G' : Graph} {low high data : Id} {address : Address}
    {delta : Nat} (h0 : G'.value env low = G.value env low) (h1 : G'.value env high = G.value env high)
    (h2 : G'.value env data = G.value env data)
    (h : ∀ id ∈ address.ids, G'.value env id = G.value env id) :
    laneWords env G' low high address delta data = laneWords env G low high address delta data := by
  have mask : laneMask env G' low high = laneMask env G low high := by
    unfold laneMask; rw [h0, h1]
  unfold laneWords
  rw [mask, h2]
  exact List.filterMap_congr fun lane _ => by rw [Address.byte?_congr h]

theorem SymOp.scalars_subset (op : SymOp) : op.scalars ⊆ op.ids := by
  cases op <;> simp [SymOp.scalars, SymOp.ids]

theorem SymOp.denote_congr {env : Env} {G G' : Graph} {op : SymOp}
    (h : ∀ id ∈ op.ids, G'.value env id = G.value env id) : op.denote env G' = op.denote env G := by
  cases op with
  | nload | nstore | rmw =>
    simp only [SymOp.ids, List.mem_cons, forall_eq_or_imp] at h
    simp only [SymOp.denote, laneWords_congr h.1 h.2.1 h.2.2.1 h.2.2.2, laneMask, h.1, h.2.1, h.2.2.1,
      Address.byte?_congr h.2.2.2]
  | sload | tload =>
    simp only [SymOp.ids, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at h
    simp only [SymOp.denote, laneMask, h]
  | vload dst low high address deltas =>
    simp only [SymOp.ids, List.mem_cons, forall_eq_or_imp] at h
    simp only [SymOp.denote, laneMask, h.1, h.2.1, Address.byte?_congr h.2.2]
  | deliver dst low high values =>
    simp only [SymOp.ids, List.mem_cons, forall_eq_or_imp] at h
    simp only [SymOp.denote, laneMask, h.1, h.2.1]
    exact congrArg (Pending.deliver _ _) (List.map_congr_left fun id member => by
      rw [h.2.2 id member])
  | store low high address data =>
    simp only [SymOp.ids, List.mem_cons, List.mem_append, forall_eq_or_imp] at h
    have words (lane : Fin 64) : (data.filterMap fun entry =>
          (address.byte? env G' entry.1 lane).map (·, G'.value env entry.2 lane)) =
        data.filterMap fun entry =>
          (address.byte? env G entry.1 lane).map (·, G.value env entry.2 lane) := by
      apply List.filterMap_congr
      intro entry member
      have used : entry.2 ∈ data.map Prod.snd := List.mem_map_of_mem (f := Prod.snd) member
      rw [h.2.2 entry.2 (.inr used), Address.byte?_congr fun id m => h.2.2 id (.inl m)]
    have mask : laneMask env G' low high = laneMask env G low high := by
      unfold laneMask; rw [h.1, h.2.1]
    simp only [SymOp.denote]
    rw [mask]
    exact congrArg (Pending.store _) (List.flatMap_congr fun lane _ => by rw [words])

theorem OpIs.mono {env : Env} {G G' : Graph} {op : SymOp} {pending : Pending}
    (h : OpIs env G op pending) (le : G.Le G') : OpIs env G' op pending where
  bound id member := lt_of_lt_of_le (h.bound id member) le.size
  uniform id member lane := by
    rw [le.value env id (h.bound id (op.scalars_subset member))]
    exact h.uniform id member lane
  eq := (SymOp.denote_congr fun id member => le.value env id (h.bound id member)).trans h.eq

/-- These are the second and fourth words of a raw buffer resource. -/
def RawWords (word1 word3 : Word) : Prop := word1.extractLsb' 16 16 = 0 ∧ word3 = 0x27000

def Check.ids : Check → List Id
  | .raw word1 word3 => [word1, word3]
  | .full low high => [low, high]
  | .aligned low high offset _ _ => [low, high, offset]

def Check.Holds (env : Env) (G : Graph) : Check → Prop
  | .raw word1 word3 => RawWords (G.value env word1 0) (G.value env word3 0)
  | .full low high => pair (G.value env low 0) (G.value env high 0) = BitVec.allOnes 64
  | .aligned low high offset delta align => ∀ lane : Fin 64, (laneMask env G low high)[lane] = true →
      ((G.value env offset lane).toNat + delta) % align = 0

theorem Check.holds_congr {env : Env} {G G' : Graph} (le : G.Le G') {check : Check}
    (bound : ∀ id ∈ check.ids, id < G.size) : check.Holds env G' ↔ check.Holds env G := by
  have h : ∀ id ∈ check.ids, G'.value env id = G.value env id :=
    fun id member => le.value env id (bound id member)
  cases check <;> simp only [Check.ids, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at h <;> simp only [Check.Holds, laneMask, h]

/-- The nodes of the checks are in the graph. -/
def ChecksIn (G : Graph) (checks : List Check) : Prop := ∀ check ∈ checks, ∀ id ∈ check.ids, id < G.size

/-- A symbolic effect describes an effect if its checks hold. Nothing is claimed for an instruction
that always faults, which `step` rejects. -/
inductive EffectIs (env : Env) (G : Graph) : SymEffect → Effect → Prop where
  | regs {writes concrete target pc checks effect} (h : List.Forall₂ (WriteIs env G) writes concrete)
      (next : JumpIs env G target pc) (bound : ChecksIn G checks)
      (eq : (∀ check ∈ checks, check.Holds env G) → effect = .regs concrete pc) :
      EffectIs env G (.regs writes target checks) effect
  | memory {queue op pending checks effect} (h : OpIs env G op pending) (bound : ChecksIn G checks)
      (eq : (∀ check ∈ checks, check.Holds env G) → effect = .memory queue pending) :
      EffectIs env G (.memory queue op checks) effect
  | wait {vm lgkm} : EffectIs env G (.wait vm lgkm) (.wait vm lgkm)
  | barrier : EffectIs env G .barrier .barrier
  | exit : EffectIs env G .exit .exit
  | unsupported {effect} : EffectIs env G .unsupported effect

/-- Register writes that need no check. -/
theorem EffectIs.writes {env : Env} {G : Graph} {writes : List Write} {concrete : List RegWrite}
    {target : Jump} {pc : Nat} (h : List.Forall₂ (WriteIs env G) writes concrete)
    (next : JumpIs env G target pc) : EffectIs env G (.regs writes target) (.regs concrete pc) :=
  .regs h next (fun _ member => absurd member List.not_mem_nil) fun _ => rfl

/-- A memory operation that needs no check. -/
theorem EffectIs.issues {env : Env} {G : Graph} {queue : Queue} {op : SymOp} {pending : Pending}
    (h : OpIs env G op pending) : EffectIs env G (.memory queue op) (.memory queue pending) :=
  .memory h (fun _ member => absurd member List.not_mem_nil) fun _ => rfl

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

theorem SOp64.half_eval (op : SOp64) (high : Bool) (x y : BitVec 64) : half high (op.eval x y) =
    match op with
    | .or => half high x ||| half high y
    | .xor => half high x ^^^ half high y
    | .andn2 => half high x &&& (half high y ^^^ 0xffffffff) := by
  have ones : (0xffffffff : Word) = BitVec.allOnes 32 := by decide
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have wide : (if high then 32 else 0) + i < 64 := by split <;> omega
  cases op <;> simp only [SOp64.eval, Lowering.Ops.sXorB64, ones, Simplify.getLsbD_half, BitVec.getLsbD_and,
    BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.getLsbD_not, BitVec.getLsbD_allOnes, hi, wide,
    decide_true, Bool.true_and, Bool.xor_true]

theorem sop64Half_runs (op : SOp64) (high : Bool) {a b : Id} {x y : BitVec 64}
    (ha : Denotes env G a fun _ => half high x) (hb : Denotes env G b fun _ => half high y) :
    Runs env r G (effect.sop64Half op a b) fun G' id =>
      Denotes env G' id fun _ => half high (op.eval x y) := by
  rw [show (fun _ : Fin 64 => half high (op.eval x y)) = fun _ => _ from
    funext fun _ => SOp64.half_eval op high x y]
  cases op with
  | or | xor => exact bin_runs ha hb
  | andn2 =>
    exact .bind (lit_runs _) fun _ _ _ h1 => .bind (bin_runs (by known) h1) fun _ _ _ h2 =>
      bin_runs (by known) h2

theorem nonzero64_runs {low high : Id} {value : BitVec 64}
    (h0 : Denotes env G low fun _ => half false value)
    (h1 : Denotes env G high fun _ => half true value) :
    Runs env r G (nonzero64 low high) fun G' id => Denotes env G' id fun _ => flag (value != 0) :=
  .bind (bin_runs h0 h1) fun _ _ _ h => (node1_runs h).weaken fun _ _ h => h.congr fun _ => by
    simp only [Op.eval, List.map, LaneOp.eval, BinOp.eval, half_or_eq_zero]

theorem anyBit_runs (low : SReg) : Runs env r G (effect.anyBit low) fun G' id =>
    Denotes env G' id fun _ => flag (r.pair low != 0) :=
  .bind (readS_runs low) fun _ _ _ h0 => .bind (readS_runs _) fun _ _ _ h1 =>
    nonzero64_runs ((h0.mono (by extends)).congr fun _ => (half_regs_pair r low false).symm)
      (h1.congr fun _ => (half_regs_pair r low true).symm)

theorem writeActiveMask_runs {dst : SReg} {mask condition : Id} {value : Fin 64 → Bool}
    (enabled : Denotes env G mask fun lane => flag r.exec[lane])
    (h : Denotes env G condition fun lane => flag (value lane)) :
    Runs env r G (writeActiveMask dst mask condition) fun G' writes => List.Forall₂ (WriteIs env G')
      writes (writeS64 dst (BitVec.ofFnLE fun lane : Fin 64 => r.exec[lane] && value lane)) := by
  refine .bind (lit_runs _) fun _ _ _ zero => .bind (node3_runs (by known) (by known) zero)
    fun _ _ _ both => writeMask_runs (both.congr fun lane => ?_)
  simp only [Op.eval, List.map, LaneOp.eval]
  cases r.exec[lane] <;> rfl

theorem vcmpNode_runs (op : VCmp) {a b : Id} {x y : LaneWord} (ha : Denotes env G a x)
    (hb : Denotes env G b y) : Runs env r G (effect.vcmpNode op a b) fun G' id =>
      Denotes env G' id fun lane => flag (op.eval (x lane) (y lane)) := by
  cases op with
  | i32 compare =>
    cases compare with
    | eq => exact node2_runs (op := .lanes .eq) ha hb
    | lt => exact node2_runs (op := .lanes .slt) ha hb
    | gt => exact node2_runs (op := .lanes .slt) hb ha
    | _ => exact node2_runs (op := .lanes (.vcmp _)) ha hb
  | u32 compare =>
    cases compare with
    | eq => exact node2_runs (op := .lanes .eq) ha hb
    | _ => exact node2_runs (op := .lanes (.vcmp _)) ha hb
  | _ => exact node2_runs (op := .lanes (.vcmp _)) ha hb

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

/-- What `bufferAddress` returns. -/
structure BufferIs (env : Env) (r : Regs) (addr : VReg) (resource : SReg) (G : Graph)
    (result : Address × Check) : Prop where
  bound : ∀ id ∈ result.1.ids, id < G.size
  space : result.1.space = .global
  byte : ∀ delta lane, result.1.byte? env G delta lane = Buffer.address?
    ⟨(pair (r.sgpr resource) (r.sgpr (resource + 1) &&& 0xffff)).toNat,
      (r.sgpr (resource + 2)).toNat⟩ ((r.vgpr addr)[lane].toNat + delta)
  checked : ChecksIn G [result.2]
  raw : result.2.Holds env G → RawWords (r.sgpr (resource + 1)) (r.sgpr (resource + 3))

theorem bufferAddress_runs (addr : VReg) (resource : SReg) :
    Runs env r G (bufferAddress addr resource) (BufferIs env r addr resource) := by
  refine .bind (readS_runs _) fun G0 word0 _ h0 => .bind (readS_runs _) fun G1 word1 _ h1 =>
    .bind (readS_runs _) fun G2 records _ h2 => .bind (readS_runs _) fun G3 word3 _ h3 =>
    .bind (readV_runs _) fun G4 address _ h4 => .bind (lit_runs _) fun G5 low16 _ h5 =>
    .bind (node2_runs (by known) h5) fun G6 high _ h6 => .pure fun G7 _ => ?_
  have h0 : Denotes env G7 word0 _ := h0.mono (by extends)
  have h1 : Denotes env G7 word1 _ := h1.mono (by extends)
  have h2 : Denotes env G7 records _ := h2.mono (by extends)
  have h3 : Denotes env G7 word3 _ := h3.mono (by extends)
  have h4 : Denotes env G7 address _ := h4.mono (by extends)
  have h6 : Denotes env G7 high _ := h6.mono (by extends)
  refine ⟨?_, rfl, ?_, ?_, ?_⟩
  · simp only [Address.ids, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨h0.bound, h6.bound, h4.bound, h2.bound⟩
  · intro delta lane
    simp only [Address.byte?, Buffer.address?, h0.eq, h2.eq, h4.eq, h6.eq, Op.eval, List.map,
      LaneOp.eval, BinOp.eval, Nat.add_assoc]
  · simp [ChecksIn, Check.ids, h1.bound, h3.bound]
  · intro holds
    simpa only [Check.Holds, h1.eq, h3.eq] using holds

/-- At most one word per lane, written as a list per lane. -/
theorem filterMap_lanes {β : Type} {lanes : List (Fin 64)} {single : Fin 64 → Option β}
    {many : Fin 64 → List β} (h : ∀ lane, (single lane).toList = many lane) :
    lanes.filterMap single = lanes.flatMap many := by
  rw [List.filterMap_eq_flatMap_toList, show many = fun lane => (single lane).toList from
    funext fun lane => (h lane).symm]

theorem filterMap_of_forall₂ {α β γ : Type} {R : α → β → Prop} {f : α → Option γ} {g : β → Option γ}
    (h : ∀ a b, R a b → f a = g b) : ∀ {list : List α} {list' : List β},
      List.Forall₂ R list list' → list'.filterMap g = list.filterMap f
  | _, _, .nil => rfl
  | _, _, .cons first rest => by
    rw [List.filterMap_cons, List.filterMap_cons, h _ _ first, filterMap_of_forall₂ h rest]

/-- `EXEC` as the mask of an operation. -/
structure ExecIs (env : Env) (r : Regs) (G : Graph) (low high : Id) : Prop where
  low : Denotes env G low fun _ => r.sgpr execReg
  high : Denotes env G high fun _ => r.sgpr (execReg + 1)

theorem ExecIs.mask {low high : Id} (h : ExecIs env r G low high) :
    laneMask env G low high = r.exec := by
  rw [laneMask, h.low.eq, h.high.eq]; rfl

theorem ExecIs.uniform {low high : Id} (h : ExecIs env r G low high) :
    ∀ id ∈ [low, high], ∀ lane, G.value env id lane = G.value env id 0 := by
  simp [h.low.eq, h.high.eq]

theorem ExecIs.full {low high : Id} (h : ExecIs env r G low high)
    (holds : (Check.full low high).Holds env G) : r.full = true := by
  simp only [Check.Holds, h.low.eq, h.high.eq] at holds
  exact beq_iff_eq.mpr holds

theorem alignment_in {low high offset : Id} {value : LaneWord} (exec : ExecIs env r G low high)
    (h : Denotes env G offset value) (align : Nat) (deltas : List Nat) :
    ChecksIn G (alignment low high offset align deltas) := by
  cases deltas <;> simp [ChecksIn, alignment, Check.ids, exec.low.bound, exec.high.bound, h.bound]

theorem alignment_holds {low high offset : Id} {value : LaneWord} (exec : ExecIs env r G low high)
    (h : Denotes env G offset value) {align : Nat} {deltas : List Nat}
    (holds : ∀ check ∈ alignment low high offset align deltas, check.Holds env G) :
    ∀ lane : Fin 64, r.exec[lane] = true → ∀ delta ∈ deltas.head?,
      ((value lane).toNat + delta) % align = 0 := by
  intro lane on delta first
  cases deltas with
  | nil => cases first
  | cons head rest =>
    cases first
    have := holds _ (List.mem_singleton_self _) lane
    rw [exec.mask, h.eq] at this
    exact this on

theorem lane_below (lane : Fin 64) :
    (BitVec.ofNat 32 lane.val).slt 32 = decide (lane.val < 32) := by
  revert lane; decide

/-- The registers of a matrix operand among the arguments of the node. -/
theorem operand_eq (regs : List VReg) (rest : List LaneWord) {index : Nat} (lt : index < regs.length) :
    operand (regs.map (fun reg lane => (r.vgpr reg)[lane]) ++ rest) index = r.vgpr regs[index] := by
  unfold operand
  rw [List.getElem?_append_left (by simpa using lt), List.getElem?_map,
    List.getElem?_eq_getElem lt]
  exact Vector.ext fun n h => by simp

/-- The arguments of a matrix node: the registers of both factors and the addend. -/
def matrixArgs (r : Regs) (count a b : Nat) (addend : Lanes Word) : List LaneWord :=
  (Instr.block a count ++ Instr.block b count).map (fun reg lane => (r.vgpr reg)[lane]) ++
    [fun lane => addend[lane]]

theorem matrixArgs_eq (count a b : Nat) (addend : Lanes Word) :
    factorRegs (matrixArgs r count a b addend) 0 count = r.block a count ∧
      factorRegs (matrixArgs r count a b addend) count count = r.block b count ∧
      operand (matrixArgs r count a b addend) (2 * count) = addend := by
  have length (first : Nat) : (Instr.block first count).length = count := by simp [Instr.block]
  refine ⟨funext fun index => ?_, funext fun index => ?_, ?_⟩
  · unfold factorRegs Regs.block matrixArgs
    split
    · rename_i lt
      rw [operand_eq _ _ (by simp [length]; omega), List.getElem_append_left (by simp [length, lt])]
      simp [Instr.block]
    · rfl
  · unfold factorRegs Regs.block matrixArgs
    split
    · rename_i lt
      rw [operand_eq _ _ (by simp [length]; omega), List.getElem_append_right (by simp [length])]
      simp [Instr.block]
    · rfl
  · unfold operand matrixArgs
    rw [List.getElem?_append_right (by simp [length]; omega)]
    simp only [List.length_map, List.length_append, length,
      show 2 * count - (count + count) = 0 by omega, List.getElem?_cons_zero]
    exact Vector.ext fun n h => by simp

theorem forall₂_right {α β : Type} {R : α → β → Prop} {Q : β → Prop} {list : List α}
    {list' : List β} (h : List.Forall₂ R list list') (imp : ∀ a b, R a b → Q b) :
    ∀ b ∈ list', Q b := by
  induction h with
  | nil => intro b member; cases member
  | cons first _ ih =>
    intro b member
    rcases List.mem_cons.mp member with rfl | member
    · exact imp _ _ first
    · exact ih b member

theorem map_of_forall₂ {α β γ : Type} {R : α → β → Prop} {f : α → γ} {g : β → γ}
    (h : ∀ a b, R a b → g b = f a) : ∀ {list : List α} {list' : List β},
      List.Forall₂ R list list' → list'.map g = list.map f
  | _, _, .nil => rfl
  | _, _, .cons first rest => by
    rw [List.map_cons, List.map_cons, h _ _ first, map_of_forall₂ h rest]

/-- The lane number `V_WRITELANE_B32` takes from the low six bits of its operand. -/
theorem lane_named (lane : Fin 64) (index : Word) :
    (BitVec.ofNat 32 lane.val == index &&& 63) = (lane == Fin.ofNat 64 index.toNat) := by
  have low : (index &&& 63).toNat = index.toNat % 2 ^ 6 :=
    Simplify.toNat_and_mask index (count := 6) (by omega)
  have := lane.isLt
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← BitVec.toNat_inj, low, BitVec.toNat_ofNat,
    Fin.ext_iff]
  simp only [Fin.ofNat]
  omega

theorem jump_unless (value : Bool) (yes no : Nat) :
    (if (!value) = true then yes else no) = if value = true then no else yes := by
  cases value <;> rfl

theorem cbranch_runs (cond : Cond) (offset : Int) (next : Nat) :
    Runs env r G (effect (.cbranch cond offset) next) fun G' e =>
      EffectIs env G' e ((Instr.cbranch cond offset).effect r next) := by
  have zero (low : SReg) : (r.pair low == 0) = !(r.pair low != 0) := by simp [bne]
  cases cond with
  | scc0 =>
    exact .bind readScc_runs fun _ _ _ h => .pure fun _ le =>
      .writes .nil (.branch (h.mono le) (jump_unless _ _ _))
  | scc1 =>
    exact .bind readScc_runs fun _ _ _ h => .pure fun _ le => .writes .nil (.branch (h.mono le) rfl)
  | vccz =>
    refine .bind (anyBit_runs vccReg) fun _ _ _ h => .pure fun _ le =>
      .writes .nil (.branch (h.mono le) ?_)
    simp only [Cond.eval, zero]
    exact jump_unless _ _ _
  | vccnz =>
    exact .bind (anyBit_runs vccReg) fun _ _ _ h => .pure fun _ le =>
      .writes .nil (.branch (h.mono le) rfl)
  | execz =>
    refine .bind (anyBit_runs execReg) fun _ _ _ h => .pure fun _ le =>
      .writes .nil (.branch (h.mono le) ?_)
    simp only [Cond.eval, zero]
    exact jump_unless _ _ _
  | execnz =>
    exact .bind (anyBit_runs execReg) fun _ _ _ h => .pure fun _ le =>
      .writes .nil (.branch (h.mono le) rfl)

/-- The symbolic effect of an instruction describes its effect, from registers that `r` holds. -/
abbrev EffectSound (env : Env) (r : Regs) (G : Graph) (instr : Instr) (next : Nat) : Prop :=
  Runs env r G (effect instr next) fun G' e => EffectIs env G' e (instr.effect r next)

theorem nop_effect (states : Nat) (next : Nat) :
    EffectSound env r G (.nop states) next := by
  exact .pure fun _ _ => .writes .nil .pc

theorem branch_effect (offset : Int) (next : Nat) :
    EffectSound env r G (.branch offset) next := by
  exact .pure fun _ _ => .writes .nil .pc

theorem endpgm_effect (next : Nat) :
    EffectSound env r G (.endpgm) next := by
  exact .pure fun _ _ => .exit

theorem barrier_effect (next : Nat) :
    EffectSound env r G (.barrier) next := by
  exact .pure fun _ _ => .barrier

theorem waitcnt_effect (vm : Option Nat) (lgkm : Bool) (next : Nat) :
    EffectSound env r G (.waitcnt vm lgkm) next := by
  exact .pure fun _ _ => .wait

theorem waitLgkm_effect (count : Nat) (next : Nat) :
    EffectSound env r G (.waitLgkm count) next := by
  exact .pure fun _ _ => .wait

theorem cbranch_effect (cond : Cond) (offset : Int) (next : Nat) :
    EffectSound env r G (.cbranch cond offset) next := by
  exact cbranch_runs cond offset next

theorem smov_effect (dst : SReg) (src : SSrc) (next : Nat) :
    EffectSound env r G (.smov dst src) next := by
  exact .bind (ssrc_runs src) fun _ _ _ h => .pure fun _ _ =>
    .writes (.cons (.s (by known)) .nil) .pc

theorem smov64_effect (dst : SReg) (src : SSrc64) (next : Nat) :
    EffectSound env r G (.smov64 dst src) next := by
  exact .bind (ssrc64_runs src) fun _ _ _ h => .pure fun _ le =>
    .writes (writeS64_is (h.1.mono le) (h.2.mono le)) .pc

theorem sop2_effect (op : SOp2) (dst : SReg) (a : SSrc) (b : SSrc) (next : Nat) :
    EffectSound env r G (.sop2 op dst a b) next := by
  refine .bind (ssrc_runs a) fun _ _ _ ha => .bind (ssrc_runs b) fun _ _ _ hb =>
    .bind readScc_runs fun _ _ _ hc => .bind (sop2Node_runs op (by known) (by known))
    fun _ value _ hv => .bind (node3_runs (by known) (by known) (by known)) fun _ carry _ hs =>
    .pure fun G' _ => .writes (.cons (.s (by known)) (.cons (.scc ?_) .nil)) .pc
  refine (hs.mono (by extends)).congr fun lane => ?_
  simp only [Op.eval, List.map, LaneOp.eval, Simplify.flag_ne_zero]

theorem sand64_effect (dst : SReg) (a : SSrc64) (b : SSrc64) (next : Nat) :
    EffectSound env r G (.sand64 dst a b) next := by
  refine .bind (ssrc64_runs a) fun _ a _ ha => ?_
  obtain ⟨a0, a1⟩ := ha
  refine .bind (ssrc64_runs b) fun _ b _ hb => ?_
  obtain ⟨b0, b1⟩ := hb
  refine .bind (bin_runs (a0.mono (by extends)) b0) fun _ low _ h0 =>
    .bind (bin_runs (a1.mono (by extends)) (b1.mono (by extends))) fun _ high _ h1 => ?_
  have h0 := h0.congr fun _ => (half_and false _ _).symm
  have h1 := h1.congr fun _ => (half_and true _ _).symm
  exact .bind (nonzero64_runs (h0.mono (by extends)) h1) fun _ scc _ h2 => .pure fun G' _ =>
    .writes (.cons (.s (h0.mono (by extends))) (.cons (.s (h1.mono (by extends)))
      (.cons (.scc (h2.mono (by extends))) .nil))) .pc

theorem sop64_effect (op : SOp64) (dst : SReg) (a : SSrc64) (b : SSrc64) (next : Nat) :
    EffectSound env r G (.sop64 op dst a b) next := by
  refine .bind (ssrc64_runs a) fun _ a _ ha => ?_
  obtain ⟨a0, a1⟩ := ha
  refine .bind (ssrc64_runs b) fun _ b _ hb => ?_
  obtain ⟨b0, b1⟩ := hb
  exact .bind (sop64Half_runs op false (a0.mono (by extends)) b0) fun _ low _ h0 =>
    .bind (sop64Half_runs op true (a1.mono (by extends)) (b1.mono (by extends)))
    fun _ high _ h1 => .bind (nonzero64_runs (h0.mono (by extends)) h1) fun _ scc _ h2 =>
    .pure fun G' _ => .writes (.cons (.s (h0.mono (by extends))) (.cons (.s (h1.mono (by extends)))
      (.cons (.scc (h2.mono (by extends))) .nil))) .pc

theorem scselect64_effect (dst : SReg) (a : SSrc64) (b : SSrc64) (next : Nat) :
    EffectSound env r G (.scselect64 dst a b) next := by
  refine .bind readScc_runs fun _ scc _ hc => .bind (ssrc64_runs a) fun _ a _ ha => ?_
  obtain ⟨a0, a1⟩ := ha
  refine .bind (ssrc64_runs b) fun _ b _ hb => ?_
  obtain ⟨b0, b1⟩ := hb
  refine .bind (node3_runs (hc.mono (by extends)) (a0.mono (by extends)) b0) fun _ low _ h0 =>
    .bind (node3_runs (hc.mono (by extends)) (a1.mono (by extends)) (b1.mono (by extends)))
    fun _ high _ h1 => .pure fun G' _ =>
    .writes (writeS64_is ((h0.mono (by extends)).congr fun _ => ?_)
      ((h1.mono (by extends)).congr fun _ => ?_)) .pc <;>
  · simp only [Op.eval, List.map, LaneOp.eval]
    cases r.scc <;> rfl

theorem scselect32_effect (dst : SReg) (a : SSrc) (b : SSrc) (next : Nat) :
    EffectSound env r G (.scselect32 dst a b) next := by
  refine .bind readScc_runs fun _ scc _ hc => .bind (ssrc_runs a) fun _ _ _ ha =>
    .bind (ssrc_runs b) fun _ _ _ hb => .bind (node3_runs (by known) (by known) (by known))
    fun _ value _ h => .pure fun G' _ => .writes (.cons (.s ?_) .nil) .pc
  exact (h.mono (by extends)).congr fun _ => select_flag _ _ _

theorem scmpEqU32_effect (a : SSrc) (b : SSrc) (next : Nat) :
    EffectSound env r G (.scmpEqU32 a b) next := by
  exact .bind (ssrc_runs a) fun _ _ _ ha => .bind (ssrc_runs b) fun _ _ _ hb =>
    .bind (node2_runs (by known) (by known)) fun _ _ _ h => .pure fun _ _ =>
    .writes (.cons (.scc (by known)) .nil) .pc

theorem scmp_effect (op : SCmp) (a : SSrc) (b : SSrc) (next : Nat) :
    EffectSound env r G (.scmp op a b) next := by
  exact .bind (ssrc_runs a) fun _ _ _ ha => .bind (ssrc_runs b) fun _ _ _ hb =>
    .bind (node2_runs (by known) (by known)) fun _ _ _ h => .pure fun _ _ =>
    .writes (.cons (.scc (by known)) .nil) .pc

theorem sload_effect (count : Nat) (dst : SReg) (base : SReg) (offset : Nat) (next : Nat) :
    EffectSound env r G (.sload count dst base offset) next := by
  refine .bind (readS_runs _) fun _ low _ h0 => .bind (readS_runs _) fun _ high _ h1 =>
    .pure fun G' _ => .issues ⟨?_, ?_, ?_⟩ <;>
  · have h0 : Denotes env G' low _ := h0.mono (by extends)
    have h1 : Denotes env G' high _ := h1.mono (by extends)
    simp [SymOp.ids, SymOp.scalars, SymOp.denote, h0.eq, h1.eq, h0.bound, h1.bound, Regs.pair,
      pair, Nat.add_assoc]

theorem readfirstlane_effect (dst : SReg) (src : VReg) (next : Nat) :
    EffectSound env r G (.readfirstlane dst src) next := by
  refine .bind execMask_runs fun _ _ _ h => ?_
  obtain ⟨low, high⟩ := h
  exact .bind (readV_runs _) fun _ _ _ ha => .bind (node3_runs (by known) (by known) (by known))
    fun _ _ _ h => .pure fun _ _ => .writes (.cons (.s (by known)) .nil) .pc

theorem readlane_effect (dst : SReg) (src : VReg) (lane : SSrc) (next : Nat) :
    EffectSound env r G (.readlane dst src lane) next := by
  exact .bind (readV_runs _) fun _ _ _ ha => .bind (ssrc_runs lane) fun _ _ _ hi =>
    .bind (node2_runs (by known) (by known)) fun _ _ _ h => .pure fun _ _ =>
    .writes (.cons (.s (by known)) .nil) .pc

theorem writelane_effect (dst : VReg) (src : SSrc) (lane : SSrc) (next : Nat) :
    EffectSound env r G (.writelane dst src lane) next := by
  refine .bind (ssrc_runs src) fun _ value _ hv => .bind (ssrc_runs lane) fun _ _ _ hi =>
    .bind (lit_runs _) fun _ _ _ h6 => .bind (bin_runs (by known) h6) fun _ _ _ hm =>
    .bind (node_runs .nil) fun _ here _ hl => .bind (node2_runs hl (by known)) fun _ mask _ h =>
    .pure fun G' _ => .writes (.cons (.v ?_ ?_) .nil) .pc
  · refine (h.mono (by extends)).congr fun l => ?_
    simp only [Op.eval, List.map, LaneOp.eval, BinOp.eval, Fin.getElem_fin, Vector.getElem_ofFn]
    exact congrArg flag (lane_named l _)
  · exact (hv.mono (by extends)).congr fun _ => by simp

theorem vop1_effect (op : VOp1) (dst : VReg) (a : VSrc) (next : Nat) :
    EffectSound env r G (.vop1 op dst a) next := by
  refine .bind active_runs fun _ mask _ hm => .bind (vsrc_runs a) fun _ a _ ha =>
    .bind (vop1Node_runs op (by known)) fun _ value _ hv => .pure fun G' _ =>
    .writes (.cons (.v (by known) ?_) .nil) .pc
  exact (hv.mono (by extends)).congr fun _ => by simp

theorem vop2_effect (op : VOp2) (dst : VReg) (a : VSrc) (b : VSrc) (next : Nat) :
    EffectSound env r G (.vop2 op dst a b) next := by
  refine .bind active_runs fun _ mask _ hm => .bind (vsrc_runs a) fun _ a _ ha =>
    .bind (vsrc_runs b) fun _ b _ hb => .bind (vop2Node_runs op (by known) (by known))
    fun _ value _ hv => .pure fun G' _ => .writes (.cons (.v (by known) ?_) .nil) .pc
  exact (hv.mono (by extends)).congr fun _ => by simp

theorem vop3_effect (op : VOp3) (dst : VReg) (a : VSrc) (b : VSrc) (c : VSrc) (next : Nat) :
    EffectSound env r G (.vop3 op dst a b c) next := by
  refine .bind active_runs fun _ mask _ hm => .bind (vsrc_runs a) fun _ a _ ha =>
    .bind (vsrc_runs b) fun _ b _ hb => .bind (vsrc_runs c) fun _ c _ hc =>
    .bind (vop3Node_runs op (by known) (by known) (by known))
    fun _ value _ hv => .pure fun G' _ => .writes (.cons (.v (by known) ?_) .nil) .pc
  exact (hv.mono (by extends)).congr fun _ => by simp

theorem fop2_effect (target : Target) (op : FOp2) (dst : VReg) (a : FSrc) (b : FSrc) (next : Nat) :
    EffectSound env r G (.fop2 target op dst a b) next := by
  refine .bind active_runs fun _ mask _ hm => .bind (fsrc_runs _ a) fun _ a _ ha =>
    .bind (fsrc_runs _ b) fun _ b _ hb => .bind (node2_runs (by known) (by known))
    fun _ value _ hv => .pure fun G' _ => .writes (.cons (.v (by known) ?_) .nil) .pc
  exact (hv.mono (by extends)).congr fun _ => by
    cases op <;> simp [Op.eval, fop2Op, LaneOp.eval, FOp2.eval]

theorem fop3_effect (target : Target) (op : FOp3) (dst : VReg) (a : FSrc) (b : FSrc) (c : FSrc) (next : Nat) :
    EffectSound env r G (.fop3 target op dst a b c) next := by
  refine .bind active_runs fun _ mask _ hm => .bind (fsrc_runs _ a) fun _ a _ ha =>
    .bind (fsrc_runs _ b) fun _ b _ hb => .bind (fsrc_runs _ c) fun _ c _ hc =>
    .bind (node3_runs (by known) (by known) (by known))
    fun _ value _ hv => .pure fun G' _ => .writes (.cons (.v (by known) ?_) .nil) .pc
  exact (hv.mono (by extends)).congr fun _ => by
    cases op <;> simp [Op.eval, fop3Op, LaneOp.eval, FOp3.eval]

theorem fop1_effect (target : Target) (op : FOp1) (dst : VReg) (a : FSrc) (next : Nat) :
    EffectSound env r G (.fop1 target op dst a) next := by
  refine .bind active_runs fun _ mask _ hm => .bind (fsrc_runs _ a) fun _ a _ ha =>
    .bind (node1_runs (by known)) fun _ value _ hv => .pure fun G' _ =>
    .writes (.cons (.v (by known) ?_) .nil) .pc
  exact (hv.mono (by extends)).congr fun _ => by simp [Op.eval, LaneOp.eval]

theorem fclamp2_effect (target : Target) (op : FOp2) (dst : VReg) (a : FSrc) (b : FSrc) (next : Nat) :
    EffectSound env r G (.fclamp2 target op dst a b) next := by
  refine .bind active_runs fun _ mask _ hm => .bind (fsrc_runs _ a) fun _ a _ ha =>
    .bind (fsrc_runs _ b) fun _ b _ hb => .bind (node2_runs (by known) (by known))
    fun _ value _ hv => .bind (node1_runs hv) fun _ clamped _ hc => .pure fun G' _ =>
    .writes (.cons (.v (by known) ?_) .nil) .pc
  exact (hc.mono (by extends)).congr fun _ => by
    cases op <;> simp [Op.eval, fop2Op, LaneOp.eval, FOp2.eval]

theorem fclamp3_effect (target : Target) (op : FOp3) (dst : VReg) (a : FSrc) (b : FSrc) (c : FSrc)
    (next : Nat) : EffectSound env r G (.fclamp3 target op dst a b c) next := by
  refine .bind active_runs fun _ mask _ hm => .bind (fsrc_runs _ a) fun _ a _ ha =>
    .bind (fsrc_runs _ b) fun _ b _ hb => .bind (fsrc_runs _ c) fun _ c _ hc =>
    .bind (node3_runs (by known) (by known) (by known))
    fun _ value _ hv => .bind (node1_runs hv) fun _ clamped _ hd => .pure fun G' _ =>
    .writes (.cons (.v (by known) ?_) .nil) .pc
  exact (hd.mono (by extends)).congr fun _ => by
    cases op <;> simp [Op.eval, fop3Op, LaneOp.eval, FOp3.eval]

theorem approx_effect (target : Target) (op : ApproxOp) (dst : VReg) (a : VSrc) (next : Nat) :
    EffectSound env r G (.approx target op dst a) next := by
  refine .bind active_runs fun _ mask _ hm => .bind (vsrc_runs a) fun _ a _ ha =>
    .bind (node1_runs (by known)) fun _ value _ hv => .pure fun G' _ =>
    .writes (.cons (.v (by known) ?_) .nil) .pc
  exact (hv.mono (by extends)).congr fun _ => by simp [Op.eval, LaneOp.eval]

theorem divScale_effect (target : Target) (dst : VReg) (mask : SReg) (value : VSrc) (denominator : VSrc) (numerator : VSrc) (next : Nat) :
    EffectSound env r G (.divScale target dst mask value denominator numerator) next := by
  refine .bind active_runs fun _ enabled _ hm => .bind (vsrc_runs value) fun _ _ _ ha =>
    .bind (vsrc_runs denominator) fun _ _ _ hb => .bind (vsrc_runs numerator) fun _ _ _ hc =>
    .bind (node3_runs (by known) (by known) (by known)) fun _ scaled _ h0 =>
    .bind (node3_runs (by known) (by known) (by known)) fun _ changed _ h1 =>
    .bind (writeActiveMask_runs (value := fun lane => (F32.divScale target (r.vsrc lane value)
      (r.vsrc lane denominator) (r.vsrc lane numerator)).2) (by known) (h1.congr fun _ => rfl))
    fun _ _ _ h2 => .pure fun G' le =>
    .writes (.cons (.v (by known) ?_) (h2.imp fun _ _ w => w.mono le)) .pc
  exact (h0.mono (by extends)).congr fun _ => by simp [Op.eval, LaneOp.eval]

theorem divFmas_effect (target : Target) (dst : VReg) (a : VSrc) (b : VSrc) (c : VSrc) (next : Nat) :
    EffectSound env r G (.divFmas target dst a b c) next := by
  refine .bind active_runs fun _ mask _ hm => .bind (vsrc_runs a) fun _ _ _ ha =>
    .bind (vsrc_runs b) fun _ _ _ hb => .bind (vsrc_runs c) fun _ _ _ hc =>
    .bind (readS_runs _) fun _ low _ h0 => .bind (readS_runs _) fun _ high _ h1 =>
    .bind (node2_runs (by known) (by known)) fun _ scale _ hs =>
    .bind (node4_runs hs (by known) (by known) (by known)) fun _ value _ hv => .pure fun G' _ =>
    .writes (.cons (.v (by known) ?_) .nil) .pc
  refine (hv.mono (by extends)).congr fun lane => ?_
  simp only [Op.eval, List.map, LaneOp.eval, Simplify.flag_ne_zero, Simplify.maskOf_get]
  simp [Regs.mask, Regs.pair, pair]

theorem divFixup_effect (target : Target) (dst : VReg) (value : VSrc) (denominator : VSrc) (numerator : VSrc) (next : Nat) :
    EffectSound env r G (.divFixup target dst value denominator numerator) next := by
  refine .bind active_runs fun _ mask _ hm => .bind (vsrc_runs value) fun _ _ _ ha =>
    .bind (vsrc_runs denominator) fun _ _ _ hb => .bind (vsrc_runs numerator) fun _ _ _ hc =>
    .bind (node3_runs (by known) (by known) (by known)) fun _ _ _ hv => .pure fun G' _ =>
    .writes (.cons (.v (by known) ?_) .nil) .pc
  exact (hv.mono (by extends)).congr fun _ => by simp [Op.eval, LaneOp.eval]

theorem madU64_effect (dst : VReg) (carry : SReg) (a : VSrc) (b : VSrc) (c : VReg) (next : Nat) :
    EffectSound env r G (.madU64 dst carry a b c) next := by
  refine .bind active_runs fun _ mask _ hm => .bind (vsrc_runs a) fun _ _ _ ha =>
    .bind (vsrc_runs b) fun _ _ _ hb => .bind (readV_runs _) fun _ _ _ hc =>
    .bind (readV_runs _) fun _ _ _ hd =>
    .bind (node4_runs (by known) (by known) (by known) (by known)) fun _ _ _ h0 =>
    .bind (node4_runs (by known) (by known) (by known) (by known)) fun _ _ _ h1 =>
    .bind (node4_runs (by known) (by known) (by known) (by known)) fun _ _ _ h2 =>
    .bind (writeActiveMask_runs (value := fun lane => ((r.vsrc lane a).setWidth 65 *
      (r.vsrc lane b).setWidth 65 +
        ((r.vgpr (c + 1))[lane] ++ (r.vgpr c)[lane]).setWidth 65 : BitVec 65).msb)
      (by known) (h2.congr fun _ => by
        simp only [Op.eval, List.map, LaneOp.eval, MadPart.eval]))
    fun _ _ _ h3 => .pure fun G' le => .writes (.cons (.v (by known) ?_)
      (.cons (.v (by known) ?_) (h3.imp fun _ _ w => w.mono le))) .pc
  · exact (h0.mono (by extends)).congr fun _ => by simp [Op.eval, LaneOp.eval, MadPart.eval]
  · exact (h1.mono (by extends)).congr fun _ => by simp [Op.eval, LaneOp.eval, MadPart.eval]

theorem vcmpGtI32_effect (dst : SReg) (a : VSrc) (b : VSrc) (next : Nat) :
    EffectSound env r G (.vcmpGtI32 dst a b) next := by
  exact .bind active_runs fun _ mask _ hm => .bind (vsrc_runs a) fun _ x _ ha =>
    .bind (vsrc_runs b) fun _ y _ hb => .bind (node2_runs (by known) (by known))
    fun _ greater _ hg => .bind (writeActiveMask_runs
      (value := fun lane => (r.vsrc lane b).slt (r.vsrc lane a)) (by known)
      (hg.congr fun _ => rfl)) fun _ _ _ h => .pure fun _ le =>
    .writes (h.imp fun _ _ w => w.mono le) .pc

theorem vcmp_effect (op : VCmp) (dst : SReg) (a : VSrc) (b : VSrc) (next : Nat) :
    EffectSound env r G (.vcmp op dst a b) next := by
  exact .bind active_runs fun _ mask _ hm => .bind (vsrc_runs a) fun _ x _ ha =>
    .bind (vsrc_runs b) fun _ y _ hb => .bind (vcmpNode_runs op (by known) (by known))
    fun _ holds _ hg => .bind (writeActiveMask_runs (by known) hg) fun _ _ _ h =>
    .pure fun _ le => .writes (h.imp fun _ _ w => w.mono le) .pc

theorem vcndmask_effect (dst : VReg) (a : VSrc) (b : VSrc) (mask : SReg) (next : Nat) :
    EffectSound env r G (.vcndmask dst a b mask) next := by
  refine .bind active_runs fun _ enabled _ hm => .bind (vsrc_runs a) fun _ x _ ha =>
    .bind (vsrc_runs b) fun _ y _ hb => .bind (readS_runs _) fun _ low _ h0 =>
    .bind (readS_runs _) fun _ high _ h1 => .bind (node2_runs (by known) (by known))
    fun _ c _ hc => .bind (node3_runs (by known) (by known) (by known)) fun _ value _ hv =>
    .pure fun G' _ => .writes (.cons (.v (by known) ?_) .nil) .pc
  refine (hv.mono (by extends)).congr fun lane => ?_
  simp only [Op.eval, List.map, LaneOp.eval, select_flag, Simplify.maskOf_get]
  simp [Regs.pair, pair]

theorem movDpp_effect (dst : VReg) (src : VReg) (select : Dpp) (next : Nat) :
    EffectSound env r G (.movDpp dst src select) next := by
  refine .bind active_runs fun _ mask _ hm => .bind execMask_runs fun _ _ _ h => ?_
  obtain ⟨low, high⟩ := h
  refine .bind (readV_runs _) fun _ _ _ ha => .bind (node3_runs (low.mono (by extends))
    (high.mono (by extends)) ha) fun _ value _ h => .pure fun G' _ =>
    .writes (.cons (.v (by known) ?_) .nil) .pc
  refine (h.mono (by extends)).congr fun lane => ?_
  simp only [Op.eval, maskOf_exec, Fin.getElem_fin, Vector.getElem_ofFn]
  rfl

theorem addDpp_effect (target : Target) (dst : VReg) (a : VReg) (b : VReg) (select : Dpp) (next : Nat) :
    EffectSound env r G (.addDpp target dst a b select) next := by
  refine .bind active_runs fun _ mask _ hm => .bind execMask_runs fun _ _ _ h => ?_
  obtain ⟨low, high⟩ := h
  refine .bind (readV_runs _) fun _ _ _ ha => .bind (readV_runs _) fun _ _ _ hb =>
    .bind (node3_runs (low.mono (by extends)) (high.mono (by extends)) (ha.mono (by extends)))
    fun _ _ _ hm => .bind (node2_runs hm (by known)) fun _ value _ h => .pure fun G' _ =>
    .writes (.cons (.v (by known) ?_) .nil) .pc
  refine (h.mono (by extends)).congr fun lane => ?_
  simp only [Op.eval, List.map, LaneOp.eval, maskOf_exec, Fin.getElem_fin, Vector.getElem_ofFn]
  rfl

theorem pk2_effect (target : Target) (op : PkOp2) (dst : VReg) (a : VReg) (b : VReg) (next : Nat) :
    EffectSound env r G (.pk2 target op dst a b) next := by
  refine .bind active_runs fun _ mask _ hm => .bind (readV_runs _) fun _ _ _ a0 =>
    .bind (readV_runs _) fun _ _ _ b0 => .bind (readV_runs _) fun _ _ _ a1 =>
    .bind (readV_runs _) fun _ _ _ b1 => .bind (node2_runs (by known) (by known))
    fun _ low _ h0 => .bind (node2_runs (by known) (by known)) fun _ high _ h1 =>
    .pure fun G' _ => .writes (.cons (.v (by known) ?_) (.cons (.v (by known) ?_) .nil)) .pc
  · exact (h0.mono (by extends)).congr fun _ => by
      cases op <;> simp [Op.eval, pk2Op, LaneOp.eval, PkOp2.eval]
  · exact (h1.mono (by extends)).congr fun _ => by
      cases op <;> simp [Op.eval, pk2Op, LaneOp.eval, PkOp2.eval]

theorem pkSel2_effect (target : Target) (op : PkOp2) (dst : VReg) (a : PkSrc) (b : PkSrc) (next : Nat) :
    EffectSound env r G (.pkSel2 target op dst a b) next := by
  refine .bind active_runs fun _ mask _ hm => .bind (fsrc_runs _ _) fun _ _ _ a0 =>
    .bind (fsrc_runs _ _) fun _ _ _ b0 => .bind (fsrc_runs _ _) fun _ _ _ a1 =>
    .bind (fsrc_runs _ _) fun _ _ _ b1 => .bind (node2_runs (by known) (by known))
    fun _ low _ h0 => .bind (node2_runs (by known) (by known)) fun _ high _ h1 =>
    .pure fun G' _ => .writes (.cons (.v (by known) ?_) (.cons (.v (by known) ?_) .nil)) .pc
  · exact (h0.mono (by extends)).congr fun _ => by
      cases op <;> simp [Op.eval, pk2Op, LaneOp.eval, PkOp2.eval]
  · exact (h1.mono (by extends)).congr fun _ => by
      cases op <;> simp [Op.eval, pk2Op, LaneOp.eval, PkOp2.eval]

theorem pkFma_effect (target : Target) (dst : VReg) (a : VReg) (b : VReg) (c : VReg) (next : Nat) :
    EffectSound env r G (.pkFma target dst a b c) next := by
  refine .bind active_runs fun _ mask _ hm => .bind (readV_runs _) fun _ _ _ a0 =>
    .bind (readV_runs _) fun _ _ _ b0 => .bind (readV_runs _) fun _ _ _ c0 =>
    .bind (readV_runs _) fun _ _ _ a1 => .bind (readV_runs _) fun _ _ _ b1 =>
    .bind (readV_runs _) fun _ _ _ c1 => .bind (node3_runs (by known) (by known) (by known))
    fun _ low _ h0 => .bind (node3_runs (by known) (by known) (by known)) fun _ high _ h1 =>
    .pure fun G' _ => .writes (.cons (.v (by known) ?_) (.cons (.v (by known) ?_) .nil)) .pc
  · exact (h0.mono (by extends)).congr fun _ => by simp [Op.eval, LaneOp.eval]
  · exact (h1.mono (by extends)).congr fun _ => by simp [Op.eval, LaneOp.eval]

theorem pkSelFma_effect (target : Target) (dst : VReg) (a : PkSrc) (b : PkSrc) (c : PkSrc) (next : Nat) :
    EffectSound env r G (.pkSelFma target dst a b c) next := by
  refine .bind active_runs fun _ mask _ hm => .bind (fsrc_runs _ _) fun _ _ _ a0 =>
    .bind (fsrc_runs _ _) fun _ _ _ b0 => .bind (fsrc_runs _ _) fun _ _ _ c0 =>
    .bind (fsrc_runs _ _) fun _ _ _ a1 => .bind (fsrc_runs _ _) fun _ _ _ b1 =>
    .bind (fsrc_runs _ _) fun _ _ _ c1 => .bind (node3_runs (by known) (by known) (by known))
    fun _ low _ h0 => .bind (node3_runs (by known) (by known) (by known)) fun _ high _ h1 =>
    .pure fun G' _ => .writes (.cons (.v (by known) ?_) (.cons (.v (by known) ?_) .nil)) .pc
  · exact (h0.mono (by extends)).congr fun _ => by simp [Op.eval, LaneOp.eval]
  · exact (h1.mono (by extends)).congr fun _ => by simp [Op.eval, LaneOp.eval]

theorem pkMov_effect (dst : VReg) (low : VSrc) (high : VSrc) (next : Nat) :
    EffectSound env r G (.pkMov dst low high) next := by
  refine .bind active_runs fun _ mask _ hm => .bind (vsrc_runs _) fun _ _ _ h0 =>
    .bind (vsrc_runs _) fun _ _ _ h1 => .pure fun G' _ =>
    .writes (.cons (.v (by known) ?_) (.cons (.v (by known) ?_) .nil)) .pc
  · exact (h0.mono (by extends)).congr fun _ => by simp
  · exact (h1.mono (by extends)).congr fun _ => by simp

theorem permlane32Swap_effect (a : VReg) (b : VReg) (next : Nat) :
    EffectSound env r G (.permlane32Swap a b) next := by
  unfold EffectSound effect
  dsimp only
  split
  · exact .pure fun _ _ => .unsupported
  rename_i differ
  refine .bind active_runs fun _ mask _ hm => .bind execMask_runs fun _ _ _ h => ?_
  obtain ⟨low, high⟩ := h
  refine .bind (readV_runs _) fun _ _ _ ha => .bind (readV_runs _) fun _ _ _ hb =>
    .bind (node1_runs (by known)) fun _ _ _ ma => .bind (node1_runs (by known)) fun _ _ _ mb =>
    .bind (node_runs .nil) fun _ _ _ here => .bind (lit_runs _) fun _ _ _ half =>
    .bind (node2_runs (by known) half) fun _ _ _ lower =>
    .bind (node3_runs lower (by known) (by known)) fun _ _ _ newA =>
    .bind (node3_runs (by known) (by known) (by known)) fun _ _ _ newB => .pure fun G' _ => ?_
  have exec : ExecIs env r G' _ _ := ⟨low.mono (by extends), high.mono (by extends)⟩
  refine .regs (concrete := [
      .v a r.exec (Vector.ofFn fun lane => if lane.val < 32 then
        (r.vgpr b)[Fin.ofNat 64 (lane.val + 32)] else (r.vgpr a)[lane]),
      .v b r.exec (Vector.ofFn fun lane => if lane.val < 32 then (r.vgpr b)[lane] else
        (r.vgpr a)[Fin.ofNat 64 (lane.val + 32)])])
    (.cons (.v (by known) ((newA.mono (by extends)).congr fun lane => ?_))
      (.cons (.v (by known) ((newB.mono (by extends)).congr fun lane => ?_)) .nil)) .pc ?_ ?_
  · simp only [Op.eval, List.map, LaneOp.eval, lane_below, select_flag]
    simp
  · simp only [Op.eval, List.map, LaneOp.eval, lane_below, select_flag]
    simp
  · simp [ChecksIn, Check.ids, exec.low.bound, exec.high.bound]
  · intro holds
    have full := exec.full (holds _ (List.mem_singleton_self _))
    simp only [Instr.effect]
    rw [ite_eq_left ⟨full, differ⟩]

/-- The registers of the addend of a matrix product. -/
def matrixAddend (r : Regs) (count : Nat) : VReg ⊕ Word → Nat → Lanes Word
  | .inl first => r.block first count
  | .inr value => fun _ => Vector.replicate 64 value

theorem matrixWrites_runs {op : Nat → Op} {inputRegs outputRegs dst a b : Nat} {c : VReg ⊕ Word}
    {result : Nat → Lanes Word}
    (computes : ∀ reg, (op reg).eval env (matrixArgs r inputRegs a b (matrixAddend r outputRegs c reg)) =
      fun lane => (result reg)[lane]) :
    Runs env r G (matrixWrites op inputRegs outputRegs dst a b c) fun G' writes =>
      List.Forall₂ (WriteIs env G') writes
        ((List.range outputRegs).map fun reg => .v (dst + reg) Pending.allLanes (result reg)) := by
  refine .bind (lit_runs _) fun _ all _ h1 => .bind (readVs_runs _) fun G1 factors _ hf =>
    (each_runs (post := fun reg G' write => WriteIs env G' write
      (.v (dst + reg) Pending.allLanes (result reg)))
      (fun _ _ _ _ le h => h.mono le) fun reg member G2 le => ?_).weaken fun G' _ h =>
      List.forall₂_map_right_iff.mpr (List.Forall₂.flip h)
  have small : reg < outputRegs := List.mem_range.mp member
  have addend : Runs env r G2 (addendNode c reg) fun G' id =>
      Denotes env G' id fun lane => (matrixAddend r outputRegs c reg)[lane] := by
    cases c with
    | inl first =>
      refine (readV_runs _).weaken fun _ _ h => h.congr fun lane => ?_
      simp only [matrixAddend, Regs.block, ite_eq_left small]
    | inr value =>
      exact (lit_runs value).weaken fun _ _ h => h.congr fun lane => by simp [matrixAddend]
  refine .bind addend fun G3 addend le' ha => ?_
  have args : List.Forall₂ (Denotes env G3) (factors ++ [addend])
      (matrixArgs r inputRegs a b (matrixAddend r outputRegs c reg)) :=
    List.rel_append (List.forall₂_map_right_iff.mpr (List.Forall₂.flip (hf.imp
      fun _ _ h => h.mono (by extends)))) (.cons ha .nil)
  refine .bind (node_runs args) fun G4 id _ hv => .pure fun G5 _ =>
    .v ?_ ((hv.mono (by extends)).congr fun lane => congrFun (computes reg) lane)
  exact (h1.mono (by extends)).congr fun lane => by simp [Pending.allLanes, flag]

theorem mfma_effect (target : AMDGPU.Target) (shape : MfmaShape) (dst a b : VReg) (c : VReg ⊕ Word)
    (next : Nat) : EffectSound env r G (.mfma target shape dst a b c) next := by
  refine .bind execMask_runs fun _ _ _ h => ?_
  obtain ⟨low, high⟩ := h
  refine .bind (matrixWrites_runs (result := fun reg => shape.result (device target).dot
      (r.block a shape.inputRegs) (r.block b shape.inputRegs)
      (matrixAddend r shape.outputRegs c) reg) fun reg => ?_)
    fun _ writes _ h => .pure fun G' le => ?_
  · obtain ⟨first, second, third⟩ :=
      matrixArgs_eq (r := r) shape.inputRegs a b (matrixAddend r shape.outputRegs c reg)
    simp only [Op.eval, mfmaValue, first, second, third, MfmaShape.result]
  · have exec : ExecIs env r G' _ _ := ⟨low.mono (by extends), high.mono (by extends)⟩
    refine .regs (h.imp fun _ _ w => w.mono le) .pc ?_ ?_
    · simp [ChecksIn, Check.ids, exec.low.bound, exec.high.bound]
    · intro holds
      have full := exec.full (holds _ (List.mem_singleton_self _))
      cases c <;> simp only [Instr.effect, full, ite_true] <;> rfl

theorem matrix_effect (target : AMDGPU.Target) (form : MatrixForm) (dst a b : VReg) (c : VReg ⊕ Word)
    (next : Nat) : EffectSound env r G (.matrix target form dst a b c) next := by
  refine .bind execMask_runs fun _ _ _ h => ?_
  obtain ⟨low, high⟩ := h
  refine .bind (matrixWrites_runs (result := fun reg =>
      form.result ((device target).matrix form.format) (r.block a form.inputRegs)
        (r.block b form.inputRegs) (matrixAddend r form.outputRegs c) reg) fun reg => ?_)
    fun _ writes _ h => .pure fun G' le => ?_
  · obtain ⟨first, second, third⟩ :=
      matrixArgs_eq (r := r) form.inputRegs a b (matrixAddend r form.outputRegs c reg)
    simp only [Op.eval, matrixValue, first, second, third, MatrixForm.result]
  · have exec : ExecIs env r G' _ _ := ⟨low.mono (by extends), high.mono (by extends)⟩
    refine .regs (h.imp fun _ _ w => w.mono le) .pc ?_ ?_
    · simp [ChecksIn, Check.ids, exec.low.bound, exec.high.bound]
    · intro holds
      have full := exec.full (holds _ (List.mem_singleton_self _))
      cases c <;> simp only [Instr.effect, full, ite_true] <;> rfl

theorem bufferLoad_effect (count : Nat) (dst : VReg) (addr : VReg) (resource : SReg) (offset : Nat) (next : Nat) :
    EffectSound env r G (.bufferLoad count dst addr resource offset) next := by
  refine .bind execMask_runs fun _ mask _ h => ?_
  obtain ⟨low, high⟩ := h
  refine .bind (bufferAddress_runs addr resource) fun G1 result _ h => .pure fun G' le => ?_
  have exec : ExecIs env r G1 mask.1 mask.2 := ⟨low.mono (by extends), high.mono (by extends)⟩
  refine .memory (OpIs.mono ⟨?_, exec.uniform, rfl⟩ le)
    (fun check member id used => lt_of_lt_of_le (h.checked check member id used) le.size) ?_
  · simp only [SymOp.ids, List.mem_cons, forall_eq_or_imp]
    exact ⟨exec.low.bound, exec.high.bound, h.bound⟩
  · intro holds
    have raw := h.raw ((Check.holds_congr le (h.checked _ (List.mem_singleton_self _))).mp
      (holds _ (List.mem_singleton_self _)))
    simp only [Instr.effect, buffer?_of_raw raw, SymOp.denote, exec.mask, h.space, h.byte,
      List.map_map, Function.comp_def, Nat.add_assoc]

theorem bufferStore_effect (src : VReg) (addr : VReg) (resource : SReg) (offset : Nat) (next : Nat) :
    EffectSound env r G (.bufferStore src addr resource offset) next := by
  refine .bind execMask_runs fun _ mask _ h => ?_
  obtain ⟨low, high⟩ := h
  refine .bind (readV_runs _) fun _ data _ hd =>
    .bind (bufferAddress_runs addr resource) fun G1 result _ h => .pure fun G' le => ?_
  have exec : ExecIs env r G1 mask.1 mask.2 := ⟨low.mono (by extends), high.mono (by extends)⟩
  have hd : Denotes env G1 data _ := hd.mono (by extends)
  refine .memory (OpIs.mono ⟨?_, exec.uniform, rfl⟩ le)
    (fun check member id used => lt_of_lt_of_le (h.checked check member id used) le.size) ?_
  · simp only [SymOp.ids, List.mem_cons, List.mem_append, List.map_cons, List.map_nil,
      List.not_mem_nil, or_false, forall_eq_or_imp]
    refine ⟨exec.low.bound, exec.high.bound, ?_⟩
    rintro id (member | rfl)
    · exact h.bound id member
    · exact hd.bound
  · intro holds
    have raw := h.raw ((Check.holds_congr le (h.checked _ (List.mem_singleton_self _))).mp
      (holds _ (List.mem_singleton_self _)))
    simp only [Instr.effect, buffer?_of_raw raw, SymOp.denote, exec.mask, h.space, h.byte]
    refine congrArg (fun writes => Effect.memory .vm (.store .global writes))
      (filterMap_lanes fun lane => ?_)
    split
    · simp only [List.filterMap_cons, List.filterMap_nil, hd.eq]
      split <;> simp_all
    · rfl

theorem bufferStores_effect (count : Nat) (src : VReg) (addr : VReg) (resource : SReg) (offset : Nat) (next : Nat) :
    EffectSound env r G (.bufferStores count src addr resource offset) next := by
  refine .bind execMask_runs fun _ mask _ h => ?_
  obtain ⟨low, high⟩ := h
  refine .bind (each_runs (post := fun (k : Nat) G' (entry : Nat × Id) => k < count ∧ entry.1 = offset + 4 * k ∧
      Denotes env G' entry.2 fun lane => (r.vgpr (src + k))[lane])
    (fun _ _ _ _ le h => ⟨h.1, h.2.1, h.2.2.mono le⟩) fun k member G2 _ =>
      .bind (readV_runs _) fun _ _ _ h => .pure fun _ le =>
        ⟨List.mem_range.mp member, rfl, h.mono le⟩) fun _ data _ hd =>
    .bind (bufferAddress_runs addr resource) fun G1 result _ h => .pure fun G' le => ?_
  have exec : ExecIs env r G1 mask.1 mask.2 := ⟨low.mono (by extends), high.mono (by extends)⟩
  have hd : List.Forall₂ (fun (k : Nat) (entry : Nat × Id) => k < count ∧ entry.1 = offset + 4 * k ∧
      Denotes env G1 entry.2 fun lane => (r.vgpr (src + k))[lane]) (List.range count) data :=
    hd.imp fun k entry h => ⟨h.1, h.2.1, h.2.2.mono (by extends)⟩
  refine .memory (OpIs.mono ⟨?_, exec.uniform, rfl⟩ le)
    (fun check member id used => lt_of_lt_of_le (h.checked check member id used) le.size) ?_
  · simp only [SymOp.ids, List.mem_cons, List.mem_append, forall_eq_or_imp]
    refine ⟨exec.low.bound, exec.high.bound, ?_⟩
    rintro id (member | member)
    · exact h.bound id member
    · obtain ⟨entry, listed, rfl⟩ := List.mem_map.mp member
      exact forall₂_right (Q := fun entry => entry.2 < G1.size) hd (fun _ _ h => h.2.2.bound) entry
        listed
  · intro holds
    have raw := h.raw ((Check.holds_congr le (h.checked _ (List.mem_singleton_self _))).mp
      (holds _ (List.mem_singleton_self _)))
    simp only [Instr.effect, buffer?_of_raw raw, SymOp.denote, exec.mask, h.space, h.byte]
    refine congrArg (fun writes => Effect.memory .vm (.store .global writes))
      (List.flatMap_congr fun lane _ => ?_)
    split
    · refine (filterMap_of_forall₂ (fun k entry h => ?_) hd).symm
      rw [h.2.1, h.2.2.eq, Regs.block, ite_eq_left h.1, Nat.add_assoc]
    · rfl

theorem dsWrite64_effect (addr : VReg) (data : VReg) (offset : Nat) (next : Nat) :
    EffectSound env r G (.dsWrite64 addr data offset) next := by
  refine .bind execMask_runs fun _ mask _ h => ?_
  obtain ⟨low, high⟩ := h
  refine .bind (readV_runs _) fun _ address _ ha => .bind (readV_runs _) fun _ first _ h0 =>
    .bind (readV_runs _) fun _ second _ h1 => .pure fun G' _ => .issues ?_
  have exec : ExecIs env r G' mask.1 mask.2 := ⟨low.mono (by extends), high.mono (by extends)⟩
  have ha : Denotes env G' address _ := ha.mono (by extends)
  have h0 : Denotes env G' first _ := h0.mono (by extends)
  have h1 : Denotes env G' second _ := h1.mono (by extends)
  refine ⟨?_, exec.uniform, ?_⟩
  · simp [SymOp.ids, Address.ids, exec.low.bound, exec.high.bound, ha.bound, h0.bound, h1.bound]
  · simp only [SymOp.denote, exec.mask, Address.space, Address.byte?, ha.eq, h0.eq, h1.eq,
      List.filterMap_cons, List.filterMap_nil, Option.map_some, Nat.add_assoc]

theorem dsRead32_effect (dst : VReg) (addr : VReg) (offset : Nat) (next : Nat) :
    EffectSound env r G (.dsRead32 dst addr offset) next := by
  refine .bind execMask_runs fun _ mask _ h => ?_
  obtain ⟨low, high⟩ := h
  refine .bind (readV_runs _) fun _ address _ ha => .pure fun G' _ => .issues ?_
  have exec : ExecIs env r G' mask.1 mask.2 := ⟨low.mono (by extends), high.mono (by extends)⟩
  have ha : Denotes env G' address _ := ha.mono (by extends)
  refine ⟨?_, exec.uniform, ?_⟩
  · simp [SymOp.ids, Address.ids, exec.low.bound, exec.high.bound, ha.bound]
  · simp [SymOp.denote, exec.mask, Address.space, Address.byte?, ha.eq]

theorem dsRead_effect (align : Nat) (dst : VReg) (addr : VReg) (offsets : List Nat) (next : Nat) :
    EffectSound env r G (.dsRead align dst addr offsets) next := by
  refine .bind execMask_runs fun _ mask _ h => ?_
  obtain ⟨low, high⟩ := h
  refine .bind (readV_runs _) fun _ address _ ha => .pure fun G' _ => ?_
  have exec : ExecIs env r G' mask.1 mask.2 := ⟨low.mono (by extends), high.mono (by extends)⟩
  have ha : Denotes env G' address _ := ha.mono (by extends)
  refine .memory ⟨?_, exec.uniform, rfl⟩ (alignment_in exec ha align offsets) ?_
  · simp [SymOp.ids, Address.ids, exec.low.bound, exec.high.bound, ha.bound]
  · intro holds
    simp only [Instr.effect]
    rw [ite_eq_left (alignment_holds exec ha holds)]
    simp only [SymOp.denote, exec.mask, Address.space, Address.byte?, ha.eq]

theorem dsWrite_effect (align : Nat) (addr : VReg) (words : List (VReg × Nat)) (next : Nat) :
    EffectSound env r G (.dsWrite align addr words) next := by
  refine .bind execMask_runs fun _ mask _ h => ?_
  obtain ⟨low, high⟩ := h
  refine .bind (readV_runs _) fun _ address _ ha => .bind (each_runs
    (post := fun (word : VReg × Nat) G' (entry : Nat × Id) => entry.1 = word.2 ∧
      Denotes env G' entry.2 fun lane => (r.vgpr word.1)[lane])
    (fun _ _ _ _ le h => ⟨h.1, h.2.mono le⟩) fun word _ _ _ =>
      .bind (readV_runs _) fun _ _ _ h => .pure fun _ le => ⟨rfl, h.mono le⟩) fun _ data _ hd =>
    .pure fun G' le => ?_
  have exec : ExecIs env r G' mask.1 mask.2 := ⟨low.mono (by extends), high.mono (by extends)⟩
  have ha : Denotes env G' address _ := ha.mono (by extends)
  have hd := hd.imp fun _ _ h => And.intro h.1 (h.2.mono le)
  refine .memory ⟨?_, exec.uniform, rfl⟩ (alignment_in exec ha align _) ?_
  · simp only [SymOp.ids, Address.ids, List.mem_cons, List.mem_append, List.not_mem_nil, or_false,
      forall_eq_or_imp]
    refine ⟨exec.low.bound, exec.high.bound, ha.bound, fun id member => ?_⟩
    obtain ⟨entry, listed, rfl⟩ := List.mem_map.mp member
    exact forall₂_right (Q := fun entry => entry.2 < G'.size) hd (fun _ _ h => h.2.bound) entry listed
  · intro holds
    have aligned := alignment_holds exec ha holds
    have aligned : ∀ lane : Fin 64, r.exec[lane] = true → ∀ word ∈ words.head?,
        ((r.vgpr addr)[lane].toNat + word.2) % align = 0 := by
      intro lane on word first
      refine aligned lane on word.2 ?_
      rw [List.head?_map, Option.mem_def, Option.mem_def.mp first]
      rfl
    simp only [Instr.effect]
    rw [ite_eq_left aligned]
    simp only [SymOp.denote, exec.mask, Address.space, Address.byte?, ha.eq]
    refine congrArg (fun writes => Effect.memory .lgkm (.store .lds writes))
      (List.flatMap_congr fun lane _ => ?_)
    split
    · rw [filterMap_of_forall₂ (f := fun word : VReg × Nat => some
        ((r.vgpr addr)[lane].toNat + word.2, (r.vgpr word.1)[lane])) (fun word entry h => by
          rw [h.1, h.2.eq]; rfl) hd]
      exact (congrFun List.filterMap_eq_map' words).symm
    · rfl

theorem dsReadTr16_effect (target : Target) (dst : VReg) (addr : VReg) (offset : Nat) (next : Nat) :
    EffectSound env r G (.dsReadTr16 target dst addr offset) next := by
  refine .bind execMask_runs fun _ mask _ h => ?_
  obtain ⟨low, high⟩ := h
  refine .bind (readV_runs _) fun _ address _ ha => .pure fun G' _ => ?_
  have exec : ExecIs env r G' mask.1 mask.2 := ⟨low.mono (by extends), high.mono (by extends)⟩
  have ha : Denotes env G' address _ := ha.mono (by extends)
  refine .memory ⟨?_, ?_, rfl⟩ ?_ ?_
  · simp [SymOp.ids, ha.bound]
  · simp [SymOp.scalars]
  · simp [ChecksIn, Check.ids, exec.low.bound, exec.high.bound, ha.bound]
  · intro holds
    have full := exec.full (holds _ (by simp))
    have aligned := holds (.aligned mask.1 mask.2 address offset 8) (by simp)
    simp only [Check.Holds, exec.mask, ha.eq] at aligned
    have on : ∀ lane : Fin 64, r.exec[lane] = true := by
      intro lane
      have ones : r.pair execReg = BitVec.allOnes 64 := beq_iff_eq.mp full
      simp only [Regs.exec, Fin.getElem_fin, Vector.getElem_ofFn, ones, BitVec.getLsbD_allOnes,
        lane.isLt, decide_true]
    simp only [Instr.effect]
    rw [ite_eq_left ⟨full, fun lane => by simpa using aligned lane (on lane)⟩]
    simp only [SymOp.denote, ha.eq]

theorem dsBpermute_effect (dst : VReg) (addr : VReg) (src : VReg) (offset : Nat) (next : Nat) :
    EffectSound env r G (.dsBpermute dst addr src offset) next := by
  refine .bind execMask_runs fun _ mask _ h => ?_
  obtain ⟨low, high⟩ := h
  refine .bind (readV_runs _) fun _ address _ ha => .bind (readV_runs _) fun _ data _ hd =>
    .bind (node4_runs (low.mono (by extends)) (high.mono (by extends)) (by known) hd)
    fun _ value _ hv => .pure fun G' _ => .issues ?_
  have exec : ExecIs env r G' mask.1 mask.2 := ⟨low.mono (by extends), high.mono (by extends)⟩
  have hv : Denotes env G' value _ := hv.mono (by extends)
  refine ⟨?_, exec.uniform, ?_⟩
  · simp [SymOp.ids, exec.low.bound, exec.high.bound, hv.bound]
  · simp only [SymOp.denote, exec.mask, List.map, hv.eq]
    rfl

theorem scratchLoad_effect (count : Nat) (dst : VReg) (slot : Nat) (next : Nat) :
    EffectSound env r G (.scratchLoad count dst slot) next := by
  refine .bind execMask_runs fun _ mask _ h => ?_
  obtain ⟨low, high⟩ := h
  refine .bind (readVs_runs _) fun _ values _ hv => .pure fun G' le => .issues ?_
  have exec : ExecIs env r G' mask.1 mask.2 := ⟨low.mono (by extends), high.mono (by extends)⟩
  have hv := hv.imp fun _ _ h => h.mono le
  refine ⟨?_, exec.uniform, ?_⟩
  · simp only [SymOp.ids, List.mem_cons, forall_eq_or_imp]
    exact ⟨exec.low.bound, exec.high.bound, forall₂_right hv fun _ _ h => h.bound⟩
  · simp only [SymOp.denote, exec.mask]
    refine congrArg (Pending.deliver dst r.exec) ?_
    have values_eq : values.map (fun id => Vector.ofFn (G'.value env id)) =
        (Instr.block (scratchReg + slot) count).map r.vgpr :=
      map_of_forall₂ (fun reg id h => by
        rw [h.eq]; exact Vector.ext fun n lt => by simp) hv
    rw [values_eq, Instr.block, List.map_map]
    refine List.map_congr_left fun k member => ?_
    simp only [Function.comp_apply, Regs.block, ite_eq_left (List.mem_range.mp member)]

theorem scratchStore_effect (count : Nat) (src : VReg) (slot : Nat) (next : Nat) :
    EffectSound env r G (.scratchStore count src slot) next := by
  refine .bind active_runs fun _ mask _ hm => .bind (each_runs
    (post := fun k G' write => WriteIs env G' write
      (.v (scratchReg + slot + k) r.exec (r.block src count k)))
    (fun _ _ _ _ le h => h.mono le) fun k member _ _ =>
      .bind (readV_runs _) fun _ _ _ h => .pure fun _ _ => .v (by known)
        ((h.mono (by extends)).congr fun lane => by
          rw [Regs.block, ite_eq_left (List.mem_range.mp member)])) fun _ writes _ h =>
    .pure fun G' le => .writes (List.forall₂_map_right_iff.mpr
      (List.Forall₂.flip (h.imp fun _ _ w => w.mono le))) .pc

theorem smovSharedBase_effect (target : Target) (dst : SReg) (next : Nat) :
    EffectSound env r G (.smovSharedBase target dst) next := by
  refine .bind (lit_runs _) fun _ low _ h0 => .bind (node_runs .nil) fun _ high _ h1 =>
    .pure fun G' _ => .writes (writeS64_is ((h0.mono (by extends)).congr fun _ => ?_)
      ((h1.mono (by extends)).congr fun _ => ?_)) .pc
  · exact (Simplify.half_pair false 0 _).symm
  · exact (Simplify.half_pair true 0 _).symm

theorem half_not (high : Bool) (x : BitVec 64) : half high x ^^^ 0xffffffff = half high (~~~x) := by
  rw [show (0xffffffff : Word) = BitVec.allOnes 32 by decide]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have wide : (if high then 32 else 0) + i < 64 := by split <;> omega
  simp only [Simplify.getLsbD_half, BitVec.getLsbD_xor, BitVec.getLsbD_not, BitVec.getLsbD_allOnes,
    hi, wide, decide_true, Bool.true_and, Bool.xor_true]

theorem snot64_effect (dst : SReg) (src : SSrc64) (next : Nat) :
    EffectSound env r G (.snot64 dst src) next := by
  refine .bind (ssrc64_runs src) fun _ a _ ha => ?_
  obtain ⟨a0, a1⟩ := ha
  refine .bind (lit_runs _) fun _ ones _ hl =>
    .bind (bin_runs (a0.mono (by extends)) hl) fun _ low _ h0 =>
    .bind (bin_runs (a1.mono (by extends)) (by known)) fun _ high _ h1 => ?_
  have h0 := h0.congr fun _ => half_not false _
  have h1 := h1.congr fun _ => half_not true _
  exact .bind (nonzero64_runs (h0.mono (by extends)) h1) fun _ scc _ h2 => .pure fun G' _ =>
    .writes (.cons (.s (h0.mono (by extends))) (.cons (.s (h1.mono (by extends)))
      (.cons (.scc (h2.mono (by extends))) .nil))) .pc

/-- A 64-bit value from its halves. -/
theorem pair_half (x : BitVec 64) : pair (half false x) (half true x) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [pair, BitVec.getLsbD_append]
  split
  · rename_i low
    rw [Simplify.getLsbD_half]
    simp [low]
  · rename_i high
    rw [Simplify.getLsbD_half]
    simp [show i - 32 < 32 by omega, show 32 + (i - 32) = i by omega]

theorem sff1_effect (dst : SReg) (src : SSrc64) (next : Nat) :
    EffectSound env r G (.sff1 dst src) next := by
  refine .bind (ssrc64_runs src) fun _ a _ ha => ?_
  obtain ⟨a0, a1⟩ := ha
  refine .bind (node2_runs a0 a1) fun _ value _ h => .pure fun G' _ =>
    .writes (.cons (.s ((h.mono (by extends)).congr fun _ => ?_)) .nil) .pc
  simp only [Op.eval, List.map, LaneOp.eval, pair_half]

theorem mbcnt_effect (upper : Bool) (dst : VReg) (a b : VSrc) (next : Nat) :
    EffectSound env r G (.mbcnt upper dst a b) next := by
  refine .bind active_runs fun _ mask _ hm => .bind (vsrc_runs a) fun _ a _ ha =>
    .bind (vsrc_runs b) fun _ b _ hb => .bind (node2_runs (by known) (by known))
    fun _ value _ hv => .pure fun G' _ => .writes (.cons (.v (by known) ?_) .nil) .pc
  exact (hv.mono (by extends)).congr fun _ => by simp [Op.eval]

theorem carryNode_runs (carryIn : Option SReg) : Runs env r G (carryNode carryIn) fun G' id =>
    Denotes env G' id fun lane => flag (r.carry carryIn lane) := by
  cases carryIn with
  | none => exact lit_runs 0
  | some mask =>
    exact .bind (readS_runs _) fun _ _ _ h0 => .bind (readS_runs _) fun _ _ _ h1 =>
      (node2_runs (by known) h1).weaken fun _ _ h => h.congr fun lane => by
        simp only [Op.eval, maskOf, Fin.getElem_fin, Vector.getElem_ofFn]
        rfl

theorem addCarry_effect (subtract : Bool) (dst : VReg) (carryOut : SReg) (a b : VSrc)
    (carryIn : Option SReg) (next : Nat) :
    EffectSound env r G (.addCarry subtract dst carryOut a b carryIn) next := by
  refine .bind active_runs fun _ mask _ hm => .bind (vsrc_runs a) fun _ x _ ha =>
    .bind (vsrc_runs b) fun _ y _ hb => .bind (carryNode_runs carryIn) fun G1 carry _ hc =>
    .bind (post := fun G' id => Denotes env G' id fun lane =>
      ((if subtract then Lowering.Ops.subbU32 else Lowering.Ops.addcU32) (r.vsrc lane a)
        (r.vsrc lane b) (r.carry carryIn lane)).1) ?_ fun _ value _ h0 =>
    .bind (node3_runs (by known) (by known) (by known)) fun _ out _ h1 =>
    .bind (writeActiveMask_runs (value := fun lane =>
      ((if subtract then Lowering.Ops.subbU32 else Lowering.Ops.addcU32) (r.vsrc lane a)
        (r.vsrc lane b) (r.carry carryIn lane)).2) (by known) (h1.congr fun lane => ?_))
    fun _ _ _ h2 => .pure fun G' le =>
    .writes (.cons (.v (by known) ((h0.mono (by extends)).congr fun _ => by simp))
      (h2.imp fun _ _ w => w.mono le)) .pc
  · have ha : Denotes env G1 x _ := ha.mono (by extends)
    have hb : Denotes env G1 y _ := hb.mono (by extends)
    cases carryIn with
    | none =>
      cases subtract with
      | false =>
        refine (bin_runs ha hb).weaken fun _ _ h => h.congr fun lane => ?_
        apply BitVec.eq_of_toNat_eq
        simp [BinOp.eval, Lowering.Ops.addcU32, Regs.carry, BitVec.toNat_add]
      | true =>
        refine (bin_runs ha hb).weaken fun _ _ h => h.congr fun lane => ?_
        simp [BinOp.eval, Lowering.Ops.subbU32, Regs.carry]
    | some low =>
      cases subtract <;>
      · refine (node3_runs (op := .lanes (.addCarry _ false)) ha hb hc).weaken fun _ _ h =>
          h.congr fun lane => ?_
        simp only [Op.eval, List.map, LaneOp.eval, addCarryValue, Simplify.flag_ne_zero]
        rfl
  · simp only [Op.eval, List.map, LaneOp.eval, addCarryValue, Simplify.flag_ne_zero, ite_true]

theorem vsrc64_runs (source : VSrc64) : Runs env r G (effect.vsrc64 source) fun G' ids =>
    Denotes env G' ids.1 (fun lane => half false (r.vsrc64 lane source)) ∧
      Denotes env G' ids.2 (fun lane => half true (r.vsrc64 lane source)) := by
  cases source with
  | vgpr low =>
    refine .bind (readV_runs low) fun _ _ _ h0 => .bind (readV_runs _) fun _ _ _ h1 =>
      .pure fun _ _ => ⟨(h0.mono (by extends)).congr fun lane => ?_,
        (h1.mono (by extends)).congr fun lane => ?_⟩
    · exact (Simplify.half_pair false _ _).symm
    · exact (Simplify.half_pair true _ _).symm
  | scalar source => exact ssrc64_runs source

theorem shift64_eval (op : VShift64) (x : BitVec 64) (amount : Word) :
    (effect.shift64Op op).eval x (pair amount 0) = op.eval amount x := by
  have nat : (pair amount 0).toNat = amount.toNat := by simp [Simplify.toNat_pair]
  cases op <;> simp only [effect.shift64Op, WideOp.eval, nat] <;> rfl

theorem shift64_effect (op : VShift64) (dst : VReg) (amount : VSrc) (value : VSrc64) (next : Nat) :
    EffectSound env r G (.shift64 op dst amount value) next := by
  refine .bind active_runs fun _ mask _ hm => .bind (vsrc_runs amount) fun _ amount _ ha =>
    .bind (vsrc64_runs value) fun _ value _ hv => ?_
  obtain ⟨v0, v1⟩ := hv
  refine .bind (lit_runs _) fun _ zero _ hz =>
    .bind (node4_runs (v0.mono (by extends)) (v1.mono (by extends)) (by known) (by known))
      fun _ _ _ h0 =>
    .bind (node4_runs (v0.mono (by extends)) (v1.mono (by extends)) (by known) (by known))
      fun _ _ _ h1 => .pure fun G' _ => .writes (.cons (.v (by known) ?_)
        (.cons (.v (by known) ?_) .nil)) .pc
  · refine (h0.mono (by extends)).congr fun lane => ?_
    simp only [Op.eval, List.map, LaneOp.eval, pair_half, shift64_eval, Fin.getElem_fin,
      Vector.getElem_ofFn]
    rfl
  · refine (h1.mono (by extends)).congr fun lane => ?_
    simp only [Op.eval, List.map, LaneOp.eval, pair_half, shift64_eval, Fin.getElem_fin,
      Vector.getElem_ofFn]
    rfl

theorem madI64_effect (dst : VReg) (carry : SReg) (a b : VSrc) (c : VReg) (next : Nat) :
    EffectSound env r G (.madI64 dst carry a b c) next := by
  refine .bind active_runs fun _ mask _ hm => .bind (vsrc_runs a) fun _ _ _ ha =>
    .bind (vsrc_runs b) fun _ _ _ hb => .bind (readV_runs c) fun _ _ _ h0 =>
    .bind (readV_runs _) fun _ _ _ h1 =>
    .bind (node4_runs (by known) (by known) (by known) (by known)) fun _ low _ hl =>
    .bind (node4_runs (by known) (by known) (by known) (by known)) fun _ high _ hh =>
    .bind (node4_runs (by known) (by known) (by known) (by known)) fun _ out _ ho =>
    .bind (writeActiveMask_runs (value := fun lane => Lowering.Ops.madI64Carry (r.vsrc lane a)
      (r.vsrc lane b) ((r.vgpr (c + 1))[lane] ++ (r.vgpr c)[lane])) (by known)
      (ho.congr fun _ => by
        simp only [Op.eval, List.map, LaneOp.eval, MadPart.evalSigned, pair])) fun _ _ _ h2 => .pure fun G' le =>
    .writes (.cons (.v (by known) ?_) (.cons (.v (by known) ?_)
      (h2.imp fun _ _ w => w.mono le))) .pc
  · exact (hl.mono (by extends)).congr fun _ => by simp [Op.eval, LaneOp.eval, MadPart.evalSigned, half, pair]
  · exact (hh.mono (by extends)).congr fun _ => by simp [Op.eval, LaneOp.eval, MadPart.evalSigned, half, pair]

/-- The sum of two 64-bit values, by halves. -/
theorem add64_runs {low high : Id} {x : Fin 64 → BitVec 64} (value : BitVec 64)
    (h0 : Denotes env G low fun lane => half false (x lane))
    (h1 : Denotes env G high fun lane => half true (x lane)) :
    Runs env r G (add64 low high value) fun G' ids =>
      Denotes env G' ids.1 (fun lane => half false (x lane + value)) ∧
        Denotes env G' ids.2 (fun lane => half true (x lane + value)) := by
  unfold add64
  split
  · rename_i zero
    subst zero
    exact .pure fun _ le => ⟨(h0.mono le).congr fun _ => by simp, (h1.mono le).congr fun _ => by simp⟩
  · refine .bind (lit_runs _) fun _ _ _ c0 => .bind (lit_runs _) fun _ _ _ c1 =>
      .bind (node4_runs (by known) (by known) (by known) (by known)) fun _ _ _ s0 =>
      .bind (node4_runs (by known) (by known) (by known) (by known)) fun _ _ _ s1 =>
      .pure fun _ _ => ⟨(s0.mono (by extends)).congr fun _ => ?_,
        (s1.mono (by extends)).congr fun _ => ?_⟩ <;>
    simp only [Op.eval, List.map, LaneOp.eval, pair_half, WideOp.eval]

/-- What `locate` returns. A place that is not supported says nothing. -/
def PlaceIs (env : Env) (r : Regs) (operand : AMDGPU.Address) (G : Graph) : Option Place → Prop
  | none => True
  | some place => (∀ id ∈ place.address.ids, id < G.size) ∧ ChecksIn G place.checks ∧
    ∃ location : Location, location.space = place.address.space ∧
      location.queue = some place.address.queue ∧
      (∀ extra (lane : Fin 64), (location.address extra)[lane] =
        place.address.byte? env G (place.delta + extra) lane) ∧
      ((∀ check ∈ place.checks, check.Holds env G) → r.locate operand = some location)

theorem PlaceIs.mono {operand : AMDGPU.Address} {G G' : Graph} {place : Place}
    (h : PlaceIs env r operand G (some place)) (le : G.Le G') :
    PlaceIs env r operand G' (some place) := by
  obtain ⟨bound, inside, location, space, queue, byte, found⟩ := h
  refine ⟨fun id member => lt_of_lt_of_le (bound id member) le.size,
    fun check member id used => lt_of_lt_of_le (inside check member id used) le.size, location, space,
    queue, fun extra lane => ?_, fun holds => found fun check member =>
      (Check.holds_congr le (inside check member)).mp (holds check member)⟩
  rw [byte, Address.byte?_congr fun id member => le.value env id (bound id member)]

theorem Location.address_get (location : Location) (extra : Nat) (lane : Fin 64) :
    (location.address extra)[lane] = if location.limit.all (location.offsets[lane] + extra < ·) then
      some (location.start + location.offsets[lane] + extra) else none := by
  simp [Location.address]

theorem global_place {operand : AMDGPU.Address} {low high zero : Id} {x : Fin 64 → BitVec 64}
    (h0 : Denotes env G low fun lane => half false (x lane))
    (h1 : Denotes env G high fun lane => half true (x lane))
    (h2 : Denotes env G zero fun _ => 0)
    (found : r.locate operand = some
      { space := .global, queue := some .vm, offsets := Vector.ofFn fun lane => (x lane).toNat }) :
    PlaceIs env r operand G (some ⟨.global low high zero, 0, []⟩) := by
  refine ⟨by simp [Address.ids, h0.bound, h1.bound, h2.bound], by simp [ChecksIn], _, rfl, rfl, ?_,
    fun _ => found⟩
  intro extra lane
  rw [Location.address_get]
  simp [Address.byte?, h0.eq, h1.eq, h2.eq, pair_half]

theorem locate_runs (operand : AMDGPU.Address) :
    Runs env r G (locate operand) (PlaceIs env r operand) := by
  cases operand with
  | buffer addr resource offset =>
    refine .bind (bufferAddress_runs addr resource) fun G1 result _ h => .pure fun G' le => ?_
    suffices all : PlaceIs env r (.buffer addr resource offset) G1
        (some ⟨result.1, offset, [result.2]⟩) from all.mono le
    refine ⟨h.bound, h.checked, {
      space := .global
      queue := some .vm
      start := (pair (r.sgpr resource) (r.sgpr (resource + 1) &&& 0xffff)).toNat
      limit := some (r.sgpr (resource + 2)).toNat
      offsets := Vector.ofFn fun lane => (r.vgpr addr)[lane].toNat + offset }, h.space.symm, ?_, ?_, ?_⟩
    · have := h.space
      cases kind : result.1 <;> simp [kind, Address.space, Address.queue] at this ⊢
    · intro extra lane
      rw [h.byte, Location.address_get, Buffer.address?]
      simp [Nat.add_assoc]
    · intro holds
      have raw := h.raw (holds _ (List.mem_singleton_self _))
      simp only [Regs.locate, buffer?_of_raw raw, Option.map_some]
  | lds addr offset =>
    refine .bind (readV_runs addr) fun _ _ _ h => .pure fun G' le => ?_
    have h := h.mono le
    refine ⟨by simp [Address.ids, h.bound], by simp [ChecksIn], _, rfl, rfl, ?_, fun _ => rfl⟩
    intro extra lane
    rw [Location.address_get]
    simp [Address.byte?, h.eq, Nat.add_assoc]
  | global addr offset =>
    refine .bind (readV_runs addr) fun _ _ _ h0 => .bind (readV_runs _) fun _ _ _ h1 =>
      .bind (add64_runs (x := fun lane => (r.vgpr (addr + 1))[lane] ++ (r.vgpr addr)[lane]) _
        ((h0.mono (by extends)).congr fun _ => (Simplify.half_pair false _ _).symm)
        (h1.congr fun _ => (Simplify.half_pair true _ _).symm)) fun _ sum _ h2 => ?_
    obtain ⟨s0, s1⟩ := h2
    exact .bind (lit_runs _) fun _ _ _ hz => .pure fun _ _ => global_place (s0.mono (by extends))
      (s1.mono (by extends)) (hz.mono (by extends)) rfl
  | globalBase base addr offset =>
    refine .bind (readS_runs base) fun _ _ _ h0 => .bind (readS_runs _) fun _ _ _ h1 =>
      .bind (add64_runs (x := fun _ => r.pair base) _
        ((h0.mono (by extends)).congr fun _ => (half_regs_pair r base false).symm)
        (h1.congr fun _ => (half_regs_pair r base true).symm)) fun _ sum _ h2 => ?_
    obtain ⟨s0, s1⟩ := h2
    refine .bind (readV_runs addr) fun _ _ _ ha => .bind (lit_runs _) fun _ _ _ hz =>
      .bind (node4_runs (s0.mono (by extends)) (s1.mono (by extends)) (by known) (by known))
        fun _ _ _ t0 =>
      .bind (node4_runs (s0.mono (by extends)) (s1.mono (by extends)) (by known) (by known))
        fun _ _ _ t1 => .pure fun _ _ => global_place
          (x := fun lane => r.pair base + (r.vgpr addr)[lane].setWidth 64 + BitVec.ofInt 64 offset)
          ((t0.mono (by extends)).congr fun lane => ?_) ((t1.mono (by extends)).congr fun lane => ?_)
          (hz.mono (by extends)) rfl <;>
    · have wide : pair (r.vgpr addr)[lane] 0 = (r.vgpr addr)[lane].setWidth 64 := by
        apply BitVec.eq_of_toNat_eq
        have := (r.vgpr addr)[lane].isLt
        rw [Simplify.toNat_pair, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
        simp
      simp only [Op.eval, List.map, LaneOp.eval, pair_half, WideOp.eval, wide]
      rw [BitVec.add_assoc, BitVec.add_comm (BitVec.ofInt 64 offset), ← BitVec.add_assoc]
  | flat => exact .pure fun _ _ => trivial

/-- The effect of an instruction whose place is known. -/
theorem issue_place {operand : AMDGPU.Address} {place : Place} {op : SymOp} {pending : Pending}
    {location : Location} {body : Location → Effect}
    (queue : location.queue = some place.address.queue) (isOp : OpIs env G op pending)
    (inside : ChecksIn G place.checks)
    (found : (∀ check ∈ place.checks, check.Holds env G) → r.locate operand = some location)
    (eq : body location = location.issue pending) :
    EffectIs env G (.memory place.address.queue op place.checks)
      (match r.locate operand with | none => .fault | some location => body location) := by
  refine .memory isOp inside fun holds => ?_
  rw [found holds]
  dsimp only
  rw [eq, Location.issue, queue]

theorem load_effect (count : Nat) (dst : VReg) (operand : AMDGPU.Address) (next : Nat) :
    EffectSound env r G (.load count dst operand) next := by
  refine .bind execMask_runs fun _ mask _ h => ?_
  obtain ⟨low, high⟩ := h
  refine .bind (locate_runs operand) fun G1 found _ h => ?_
  cases found with
  | none => exact .pure fun _ _ => .unsupported
  | some place =>
    refine .pure fun G' le => ?_
    have exec : ExecIs env r G' mask.1 mask.2 := ⟨low.mono (by extends), high.mono (by extends)⟩
    obtain ⟨bound, inside, location, space, queue, byte, found⟩ := h.mono le
    refine issue_place queue ⟨?_, exec.uniform, rfl⟩ inside found ?_
    · simp only [SymOp.ids, List.mem_cons, forall_eq_or_imp]
      exact ⟨exec.low.bound, exec.high.bound, bound⟩
    · simp only [SymOp.denote, exec.mask, space, List.map_map]
      refine congrArg (fun list => location.issue (.vload _ _ _ list))
        (List.map_congr_left fun k _ => ?_)
      exact Vector.ext fun n lt => by simpa using byte (4 * k) ⟨n, lt⟩

/-- The words of `narrowStore` and `atomic`. -/
theorem laneWords_eq {mask : Id × Id} {place : Place} {location : Location} {data : Id}
    {value : LaneWord} (exec : ExecIs env r G mask.1 mask.2) (hd : Denotes env G data value)
    (byte : ∀ extra (lane : Fin 64), (location.address extra)[lane] =
      place.address.byte? env G (place.delta + extra) lane) :
    laneWords env G mask.1 mask.2 place.address place.delta data = (List.finRange 64).filterMap
      fun lane => if r.exec[lane] then (location.address 0)[lane].map (·, value lane) else none := by
  unfold laneWords
  rw [exec.mask, hd.eq]
  exact List.filterMap_congr fun lane _ => by rw [byte 0 lane, Nat.add_zero]

theorem store_effect (count : Nat) (src : VReg) (operand : AMDGPU.Address) (next : Nat) :
    EffectSound env r G (.store count src operand) next := by
  refine .bind execMask_runs fun _ mask _ h => ?_
  obtain ⟨low, high⟩ := h
  refine .bind (locate_runs operand) fun G1 found _ h => ?_
  cases found with
  | none => exact .pure fun _ _ => .unsupported
  | some place =>
    refine .bind (each_runs (post := fun (k : Nat) G' (entry : Nat × Id) => k < count ∧
        entry.1 = place.delta + 4 * k ∧
        Denotes env G' entry.2 fun lane => (r.vgpr (src + k))[lane])
      (fun _ _ _ _ le h => ⟨h.1, h.2.1, h.2.2.mono le⟩) fun k member G2 _ =>
        .bind (readV_runs _) fun _ _ _ h => .pure fun _ le =>
          ⟨List.mem_range.mp member, rfl, h.mono le⟩) fun _ data _ hd => .pure fun G' le => ?_
    have exec : ExecIs env r G' mask.1 mask.2 := ⟨low.mono (by extends), high.mono (by extends)⟩
    have hd := hd.imp fun (k : Nat) (entry : Nat × Id) h =>
      And.intro h.1 (And.intro h.2.1 (h.2.2.mono le))
    obtain ⟨bound, inside, location, space, queue, byte, found⟩ := h.mono (G' := G') (by extends)
    refine issue_place queue ⟨?_, exec.uniform, rfl⟩ inside found ?_
    · simp only [SymOp.ids, List.mem_cons, List.mem_append, forall_eq_or_imp]
      refine ⟨exec.low.bound, exec.high.bound, ?_⟩
      rintro id (member | member)
      · exact bound id member
      · obtain ⟨entry, listed, rfl⟩ := List.mem_map.mp member
        exact forall₂_right (Q := fun entry => entry.2 < G'.size) hd (fun _ _ h => h.2.2.bound) entry
          listed
    · simp only [SymOp.denote, exec.mask, space]
      refine congrArg (fun writes => location.issue (.store _ writes))
        (List.flatMap_congr fun lane _ => ?_)
      split
      · refine (filterMap_of_forall₂ (fun k entry h => ?_) hd).symm
        rw [h.2.1, h.2.2.eq, Regs.block, ite_eq_left h.1, byte]
      · rfl

theorem narrowLoad_effect (form : NarrowLoad) (dst : VReg) (operand : AMDGPU.Address) (next : Nat) :
    EffectSound env r G (.narrowLoad form dst operand) next := by
  refine .bind execMask_runs fun _ mask _ h => ?_
  obtain ⟨low, high⟩ := h
  refine .bind (locate_runs operand) fun G1 found _ h => ?_
  cases found with
  | none => exact .pure fun _ _ => .unsupported
  | some place =>
    refine .bind (post := fun G' id => Denotes env G' id fun lane => (match form.place with
          | .word => Vector.replicate 64 (0 : Word)
          | .half .. => r.vgpr dst)[lane]) ?_ fun _ old _ hold => .pure fun G' le => ?_
    · unfold effect.oldNode
      cases form.place with
      | word => exact (lit_runs 0).weaken fun _ _ h => h.congr fun lane => by simp
      | half => exact readV_runs dst
    have exec : ExecIs env r G' mask.1 mask.2 := ⟨low.mono (by extends), high.mono (by extends)⟩
    have hold : Denotes env G' old _ := hold.mono le
    obtain ⟨bound, inside, location, space, queue, byte, found⟩ := h.mono (G' := G') (by extends)
    refine issue_place queue ⟨?_, exec.uniform, rfl⟩ inside found ?_
    · simp only [SymOp.ids, List.mem_cons, forall_eq_or_imp]
      exact ⟨exec.low.bound, exec.high.bound, hold.bound, bound⟩
    · simp only [SymOp.denote, exec.mask, space, hold.eq]
      refine congrArg₂ (fun addresses old => location.issue (.nload _ _ _ _ addresses old)) ?_ ?_
      · exact Vector.ext fun n lt => by simpa using byte 0 ⟨n, lt⟩
      · exact Vector.ext fun n lt => by rw [Vector.getElem_ofFn]; rfl

theorem narrowStore_effect (short upper : Bool) (src : VReg) (operand : AMDGPU.Address) (next : Nat) :
    EffectSound env r G (.narrowStore short upper src operand) next := by
  refine .bind execMask_runs fun _ mask _ h => ?_
  obtain ⟨low, high⟩ := h
  refine .bind (locate_runs operand) fun G1 found _ h => ?_
  cases found with
  | none => exact .pure fun _ _ => .unsupported
  | some place =>
    refine .bind (readV_runs src) fun _ word _ hw => .bind (post := fun G' id => Denotes env G' id
      fun lane => (r.vgpr src)[lane] >>> (if upper then 16 else 0)) ?_ fun _ data _ hd =>
      .pure fun G' le => ?_
    · cases upper with
      | false => exact .pure fun _ le => (hw.mono le).congr fun _ => by simp
      | true =>
        refine .bind (lit_runs _) fun _ _ _ h16 =>
          (bin_runs (op := .shr) (hw.mono (by extends)) h16).weaken fun _ _ h => h.congr fun _ => ?_
        simp [BinOp.eval]
    have exec : ExecIs env r G' mask.1 mask.2 := ⟨low.mono (by extends), high.mono (by extends)⟩
    have hd : Denotes env G' data _ := hd.mono le
    obtain ⟨bound, inside, location, space, queue, byte, found⟩ := h.mono (G' := G') (by extends)
    refine issue_place queue ⟨?_, exec.uniform, rfl⟩ inside found ?_
    · simp only [SymOp.ids, List.mem_cons, forall_eq_or_imp]
      exact ⟨exec.low.bound, exec.high.bound, hd.bound, bound⟩
    · simp only [SymOp.denote, laneWords_eq exec hd byte, space]

theorem rmwOperand_runs {op : AtomicOp} {kind : Rmw} {operand : Word → Word}
    (known : op.rmw? = some (kind, operand)) {data : Id} {x : LaneWord} (h : Denotes env G data x) :
    Runs env r G (rmwOperand op data) fun G' id => Denotes env G' id fun lane => operand (x lane) := by
  cases op <;> cases known
  case sub =>
    exact .bind (lit_runs _) fun _ _ _ hz => (bin_runs hz (by known)).weaken fun _ _ h =>
      h.congr fun _ => by simp [BinOp.eval]
  all_goals exact .pure fun _ le => h.mono le

theorem atomic_effect (op : AtomicOp) (result : Option VReg) (operand : AMDGPU.Address)
    (data compare : VReg) (next : Nat) :
    EffectSound env r G (.atomic op result operand data compare) next := by
  refine .bind execMask_runs fun _ mask _ h => ?_
  obtain ⟨low, high⟩ := h
  refine .bind (locate_runs operand) fun G1 found _ h => ?_
  split
  · rename_i kind combine place known
    refine .bind (readV_runs data) fun _ word _ hw => .bind (rmwOperand_runs known hw)
      fun _ value _ hd => .pure fun G' le => ?_
    have exec : ExecIs env r G' mask.1 mask.2 := ⟨low.mono (by extends), high.mono (by extends)⟩
    have hd : Denotes env G' value _ := hd.mono le
    obtain ⟨bound, inside, location, space, queue, byte, found⟩ := h.mono (G' := G') (by extends)
    refine issue_place queue ⟨?_, exec.uniform, rfl⟩ inside found ?_
    · simp only [SymOp.ids, List.mem_cons, forall_eq_or_imp]
      exact ⟨exec.low.bound, exec.high.bound, hd.bound, bound⟩
    · simp only [SymOp.denote, laneWords_eq exec hd byte, space, Atomic.pending, known,
        Atomic.address?]
      refine congrArg (fun writes => location.issue (.rmw _ _ writes))
        (List.filterMap_congr fun lane _ => ?_)
      split <;> rfl
  · exact .pure fun _ _ => .unsupported


/-- The symbolic effect of every instruction describes its effect. -/
theorem effect_sound (instr : Instr) (next : Nat) :
    Runs env r G (effect instr next) fun G' e => EffectIs env G' e (instr.effect r next) := by
  cases instr with
  | nop states => exact nop_effect _ next
  | branch offset => exact branch_effect _ next
  | endpgm => exact endpgm_effect next
  | barrier => exact barrier_effect next
  | waitcnt vm lgkm => exact waitcnt_effect _ _ next
  | waitLgkm count => exact waitLgkm_effect _ next
  | cbranch cond offset => exact cbranch_effect _ _ next
  | smov dst src => exact smov_effect _ _ next
  | smov64 dst src => exact smov64_effect _ _ next
  | sop2 op dst a b => exact sop2_effect _ _ _ _ next
  | sand64 dst a b => exact sand64_effect _ _ _ next
  | sop64 op dst a b => exact sop64_effect _ _ _ _ next
  | scselect64 dst a b => exact scselect64_effect _ _ _ next
  | scselect32 dst a b => exact scselect32_effect _ _ _ next
  | scmpEqU32 a b => exact scmpEqU32_effect _ _ next
  | scmp op a b => exact scmp_effect _ _ _ next
  | sload count dst base offset => exact sload_effect _ _ _ _ next
  | readfirstlane dst src => exact readfirstlane_effect _ _ next
  | readlane dst src lane => exact readlane_effect _ _ _ next
  | writelane dst src lane => exact writelane_effect _ _ _ next
  | vop1 op dst a => exact vop1_effect _ _ _ next
  | vop2 op dst a b => exact vop2_effect _ _ _ _ next
  | vop3 op dst a b c => exact vop3_effect _ _ _ _ _ next
  | fop2 target op dst a b => exact fop2_effect _ _ _ _ _ next
  | fop3 target op dst a b c => exact fop3_effect _ _ _ _ _ _ next
  | fop1 target op dst a => exact fop1_effect _ _ _ _ next
  | fclamp2 target op dst a b => exact fclamp2_effect _ _ _ _ _ next
  | fclamp3 target op dst a b c => exact fclamp3_effect _ _ _ _ _ _ next
  | approx target op dst a => exact approx_effect _ _ _ _ next
  | divScale target dst mask value denominator numerator => exact divScale_effect _ _ _ _ _ _ next
  | divFmas target dst a b c => exact divFmas_effect _ _ _ _ _ next
  | divFixup target dst value denominator numerator => exact divFixup_effect _ _ _ _ _ next
  | madU64 dst carry a b c => exact madU64_effect _ _ _ _ _ next
  | vcmpGtI32 dst a b => exact vcmpGtI32_effect _ _ _ next
  | vcmp op dst a b => exact vcmp_effect _ _ _ _ next
  | vcndmask dst a b mask => exact vcndmask_effect _ _ _ _ next
  | movDpp dst src select => exact movDpp_effect _ _ _ next
  | addDpp target dst a b select => exact addDpp_effect _ _ _ _ _ next
  | pk2 target op dst a b => exact pk2_effect _ _ _ _ _ next
  | pkSel2 target op dst a b => exact pkSel2_effect _ _ _ _ _ next
  | pkFma target dst a b c => exact pkFma_effect _ _ _ _ _ next
  | pkSelFma target dst a b c => exact pkSelFma_effect _ _ _ _ _ next
  | pkMov dst low high => exact pkMov_effect _ _ _ next
  | permlane32Swap a b => exact permlane32Swap_effect _ _ next
  | mfma target shape dst a b c => exact mfma_effect _ _ _ _ _ _ next
  | matrix target form dst a b c => exact matrix_effect _ _ _ _ _ _ next
  | bufferLoad count dst addr resource offset => exact bufferLoad_effect _ _ _ _ _ next
  | bufferStore src addr resource offset => exact bufferStore_effect _ _ _ _ next
  | bufferStores count src addr resource offset => exact bufferStores_effect _ _ _ _ _ next
  | dsWrite64 addr data offset => exact dsWrite64_effect _ _ _ next
  | dsRead32 dst addr offset => exact dsRead32_effect _ _ _ next
  | dsRead align dst addr offsets => exact dsRead_effect _ _ _ _ next
  | dsWrite align addr words => exact dsWrite_effect _ _ _ next
  | dsReadTr16 target dst addr offset => exact dsReadTr16_effect _ _ _ _ next
  | dsBpermute dst addr src offset => exact dsBpermute_effect _ _ _ _ next
  | scratchLoad count dst slot => exact scratchLoad_effect _ _ _ next
  | scratchStore count src slot => exact scratchStore_effect _ _ _ next
  | trap id => exact .pure fun _ _ => .unsupported
  | smovSharedBase target dst => exact smovSharedBase_effect _ _ next
  | snot64 dst src => exact snot64_effect _ _ next
  | sff1 dst src => exact sff1_effect _ _ next
  | mbcnt upper dst a b => exact mbcnt_effect _ _ _ _ next
  | addCarry subtract dst carryOut a b carryIn => exact addCarry_effect _ _ _ _ _ _ next
  | shift64 op dst amount value => exact shift64_effect _ _ _ _ next
  | madI64 dst carry a b c => exact madI64_effect _ _ _ _ _ next
  | load count dst address => exact load_effect _ _ _ next
  | store count src address => exact store_effect _ _ _ next
  | narrowLoad form dst address => exact narrowLoad_effect _ _ _ next
  | narrowStore short upper src address => exact narrowStore_effect _ _ _ _ next
  | atomic op result address data compare => exact atomic_effect _ _ _ _ _ next

end Effects

end AMDGPU.Symbolic
