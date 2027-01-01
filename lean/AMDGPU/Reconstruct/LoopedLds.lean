import AMDGPU.Reconstruct.BarrierLoops
import AMDGPU.Reconstruct.LoopedLdsSpec
import AMDGPU.Reconstruct.RunUses
import AMDGPU.Symbolic.MetaTheory.LoopSound

/-! LDS accesses of a whole program with loops. -/

namespace AMDGPU.Timeline

open Symbolic Footprint

variable {waves : Nat}

/-! ### Known registers -/

theorem lane_found {facts : Facts} {register : VReg} {lane word : Nat} (found : facts.lane register lane = some word) :
    (register, lane, word) ∈ facts.lanes := by
  obtain ⟨⟨r, k, w⟩, here, rfl⟩ := Option.map_eq_some_iff.mp found
  have := List.find?_some here
  rw [Bool.and_eq_true] at this
  obtain rfl := Nat.eq_of_beq_eq_true this.1
  obtain rfl := Nat.eq_of_beq_eq_true this.2
  exact List.mem_of_find?_eq_some here

theorem lane_holds {facts : Facts} {env : Env} (holds : facts.Holds env) {register : VReg} {lane : Fin 64} {word : Nat}
    (found : facts.lane register lane = some word) : ((env.regs.vgpr register)[lane]).toNat = word :=
  holds.lanes _ (lane_found found) lane rfl

theorem facts_correct {G : Graph} (wf : G.Wf) {facts : Facts} {env : Env} (holds : facts.Holds env) :
    Correct (facts.values G) env G := by
  intro id inside packed found
  refine scan_spec wf _ (fun id value => Knows value (G.value env id)) (fun _ _ found => by cases found)
    (fun id node args get h => ?_) inside packed found
  rw [Graph.value_of_get env wf get]
  have plain := node_knows holds.registers (op := node.op) (List.forall₂_map_right_iff.mpr h.flip)
  intro packed found
  split at found
  · rename_i value known
    exact plain packed (known.trans found)
  · split at found
    · rename_i k source op args'
      split at found
      · rename_i register here
        obtain ⟨word, known, rfl⟩ := Option.map_eq_some_iff.mp found
        have := lane_holds holds known
        rw [op, args', List.map_singleton, Graph.value_of_get env wf here]
        exact (ofWords_uniform (this ▸ BitVec.isLt _) fun _ => this).symm
      · cases found
    · cases found

theorem laneOf_holds {G : Graph} (wf : G.Wf) {facts : Facts} {env : Env} (holds : facts.Holds env)
    {log : Log (Option Nat)} (correct : Correct log env G) (lane : Fin 64) : ∀ {steps : Nat} {id : Id} {word : Nat},
    id < G.size → laneOf facts G log lane steps id = some word → (G.value env id lane).toNat = word
  | 0, _, _, _, found => by cases found
  | steps + 1, id, word, inside, found => by
    unfold laneOf at found
    split at found
    · rename_i packed known
      cases found
      rw [← correct id inside packed known, Lanes.read_expected]
    · split at found
      · rename_i register here
        rw [Graph.value_of_get env wf here]
        exact lane_holds holds found
      · rename_i condition yes no here
        have small (arg : Id) (member : arg ∈ [condition, yes, no]) : arg < G.size := by
          have : arg < id := wf id _ here arg member
          exact Nat.lt_trans this inside
        split at found
        · rename_i packed known
          rw [Graph.value_of_get env wf here]
          have chosen : (G.value env condition lane).toNat = Lanes.lane packed lane := by
            rw [← correct condition (small _ (by simp)) packed known, Lanes.read_expected]
          show (if G.value env condition lane = 0 then G.value env no lane else G.value env yes lane).toNat = word
          cases zero : (Lanes.lane packed lane).beq 0 with
          | true =>
            rw [zero, Bool.cond_true] at found
            have none : Lanes.lane packed lane = 0 := Nat.eq_of_beq_eq_true zero
            rw [ite_eq_left (BitVec.eq_of_toNat_eq (y := 0) (chosen.trans none))]
            exact laneOf_holds wf holds correct lane (small _ (by simp)) found
          | false =>
            rw [zero, Bool.cond_false] at found
            rw [ite_eq_right fun same => ?_]
            · exact laneOf_holds wf holds correct lane (small _ (by simp)) found
            · rw [same] at chosen
              rw [← chosen] at zero; exact absurd zero (by decide)
        · cases found
      · cases found

theorem leads_holds {last : SymPoint} {env : Env} {facts next : Facts} {log : Log (Option Nat)}
    (wf : last.regs.graph.Wf)
    (inside : ∀ index id, last.regs.sgpr.get index = some id ∨ last.regs.vgpr.get index = some id →
      id < last.regs.graph.size) (holds : facts.Holds env) (correct : Correct log env last.regs.graph)
    (found : leads last facts next log = true) : next.Holds (last.after env) := by
  rw [leads, Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at found
  constructor
  · intro entry member
    exact after_correct correct inside holds.registers (of_decide_eq_true (found.1 entry member)) entry
      List.mem_cons_self
  · rintro ⟨register, index, word⟩ member lane rfl
    have := found.2 _ member
    rw [Bool.and_eq_true] at this
    have this := of_decide_eq_true this.2
    show ((last.regs.values env).vgpr register)[lane].toNat = word
    simp only [SymRegs.values]
    split at this
    · rename_i id here
      simp only [here, Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta]
      exact laneOf_holds wf holds correct lane (inside register id (.inr here)) this
    · rename_i none
      simp only [none]
      exact lane_holds holds this

theorem facts_expected : FactsExpected := fun _ _ _ _ wf inside holds =>
  ⟨facts_correct wf holds, leads_holds wf inside holds (facts_correct wf holds)⟩

/-! ### Two waves with the same operands -/

/-- What a fold over the nodes records, when each entry may look at its own index. -/
theorem fold_spec {G : Graph} (compute : Nat → Log (Option Nat) → Option Nat) (good : Id → Option Nat → Prop)
    (step : ∀ id < G.size, ∀ log : Log (Option Nat), (∀ k < id, good k (value? log k)) → good id (compute id log))
    {id : Id} (inside : id < G.size) :
    good id (value? ((List.range G.size).foldr (fun index next log => record index (compute index log) next log)
      (fun log => log) .empty) id) := by
  have all : ∀ (rest start : Nat) (log : Log (Option Nat)), start + rest = G.size →
      (∀ index < start, ∃ value, log.get index = some value ∧ good index value) →
      ∀ index < G.size, ∃ value, ((List.range' start rest).foldr (fun index next log =>
        record index (compute index log) next log) (fun log => log) log).get index = some value ∧ good index value := by
    intro rest
    induction rest with
    | zero => intro start log eq holds index less; exact holds index (by omega)
    | succ rest ih =>
      intro start log eq holds
      rw [List.range'_succ, List.foldr_cons, record_eq]
      refine ih (start + 1) _ (by omega) fun index less => ?_
      rw [Log.get_push _ _ _ _ (by omega)]
      by_cases last : index = start
      · subst last
        refine ⟨_, ite_eq_left rfl, step index (by omega) log fun k small => ?_⟩
        obtain ⟨value, get, holds⟩ := holds k small
        rw [value?, get]; exact holds
      · rw [ite_eq_right last]; exact holds index (by omega)
  obtain ⟨value, found, holds⟩ := all G.size 0 .empty (Nat.zero_add _) (by simp) id inside
  rw [value?, List.range_eq_range', found]; exact holds

/-- An operation with operands has the same result in both waves. -/
theorem eval_common {common : Common} {a b : Env} (holds : common.Holds a b) {op : Op} {args : List LaneWord}
    (other : args = [] → (∀ register, op = .sgpr register → common.scalars.testBit register = true) ∧
      (∀ register, op = .vgpr register → common.vectors.testBit register = true) ∧ op ≠ .scc) :
    op.eval a args = op.eval b args := by
  obtain ⟨param, laneParam, global, final, lds, start, scalar, vector⟩ := holds
  cases op with
  | sgpr register =>
    cases args with
    | nil => funext lane; exact scalar register ((other rfl).1 register rfl)
    | cons => rfl
  | vgpr register =>
    cases args with
    | nil => funext lane; exact congrArg (·[lane]) (vector register ((other rfl).2.1 register rfl))
    | cons => rfl
  | scc =>
    cases args with
    | nil => exact ((other rfl).2.2 rfl).elim
    | cons => rfl
  | param index =>
    cases args with
    | nil => funext lane; exact congrFun param index
    | cons => rfl
  | laneParam index =>
    cases args with
    | nil => exact congrFun laneParam index
    | cons => rfl
  | readGlobal last delta | readBuffer last delta =>
    have memory : a.globalAt last = b.globalAt last := by cases last <;> assumption
    rcases args with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩ <;> simp only [Op.eval, memory]
  | readLds | readTransposed | readBytes =>
    rcases args with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> simp only [Op.eval, lds, start]
  | _ => rcases args with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩ <;> rfl

theorem cond_isSome {c : Bool} (h : (bif c then some 0 else none : Option Nat).isSome = true) : c = true := by
  cases c <;> simp_all

theorem same_correct {G : Graph} (wf : G.Wf) {a b : Env} {common : Common} {mine theirs : Log (Option Nat)}
    (correctA : Correct mine a G) (correctB : Correct theirs b G) (holds : common.Holds a b) {id : Id}
    (inside : id < G.size) (found : (value? (same common G mine theirs) id).isSome = true) :
    G.value a id = G.value b id := by
  refine fold_spec (good := fun id value => value.isSome = true → G.value a id = G.value b id) _ ?_ inside found
  intro id inside log before found
  cases here : G.get id with
  | none => rw [here] at found; cases found
  | some node =>
    rw [here, Option.bind_some] at found
    have found := cond_isSome found
    rcases Bool.or_eq_true_iff.mp found with known | found
    · split at known
      · rename_i x y foundX foundY
        rw [← words_ofWords (G.value a id), ← words_ofWords (G.value b id), correctA id inside x foundX,
          correctB id inside y foundY, Nat.eq_of_beq_eq_true known]
      · cases known
    · have small : ∀ arg ∈ node.args, arg < id := wf id node here
      have earlier (arg) (member : arg ∈ node.args) (found : (value? log arg).isSome = true) :
          G.value a arg = G.value b arg := before arg (small arg member) found
      rw [Graph.value_of_get a wf here, Graph.value_of_get b wf here]
      have whole (all : (node.args.map fun arg => value? log arg).all (·.isSome) = true)
          (some : node.args ≠ []) : node.op.eval a (node.args.map (G.value a)) = node.op.eval b (node.args.map (G.value b)) := by
        have : node.args.map (G.value a) = node.args.map (G.value b) :=
          List.map_congr_left fun arg member => earlier arg member
            (List.all_eq_true.mp all _ (List.mem_map_of_mem member))
        rw [this]
        exact eval_common holds fun none => (some (List.map_eq_nil_iff.mp none)).elim
      obtain ⟨op, args⟩ := node
      by_cases shape : ∃ condition yes no, op = .lanes .select ∧ args = [condition, yes, no]
      · obtain ⟨condition, yes, no, rfl, rfl⟩ := shape
        dsimp only at small earlier whole ⊢
        have found : (match value? mine condition, value? theirs condition with
          | some x, some y =>
            bif x.beq 0 && y.beq 0 then (value? log no).isSome
            else bif (Lanes.nonzero x).beq Lanes.ones && (Lanes.nonzero y).beq Lanes.ones then (value? log yes).isSome
            else (value? log condition).isSome && (value? log yes).isSome && (value? log no).isSome
          | _, _ => (value? log condition).isSome && (value? log yes).isSome && (value? log no).isSome) = true := found
        have all (found : ((value? log condition).isSome && (value? log yes).isSome && (value? log no).isSome) = true) :
            (Op.lanes .select).eval a ([condition, yes, no].map (G.value a)) =
              (Op.lanes .select).eval b ([condition, yes, no].map (G.value b)) := by
          simp only [Bool.and_eq_true] at found
          exact whole (by simp [found]) (by simp)
        split at found
        · rename_i x y foundX foundY
          have bound (arg : Id) (member : arg ∈ [condition, yes, no]) : arg < G.size := (small arg member).trans inside
          have isX := correctA condition (bound _ (by simp)) x foundX
          have isY := correctB condition (bound _ (by simp)) y foundY
          cases zero : (x.beq 0 && y.beq 0) with
          | true =>
            rw [zero, Bool.cond_true] at found
            rw [Bool.and_eq_true] at zero
            have none {env : Env} {packed : Nat} (is : Lanes.ofWords (G.value env condition) = packed)
                (zero : packed.beq 0 = true) (lane : Fin 64) : G.value env condition lane = 0 :=
              BitVec.eq_of_toNat_eq (by
                rw [← Lanes.read_expected, is, Nat.eq_of_beq_eq_true zero]; simp [Lanes.lane])
            funext lane
            refine (ite_eq_left (none isX zero.1 lane)).trans (Eq.trans ?_ (ite_eq_left (none isY zero.2 lane)).symm)
            exact congrFun (earlier no (by simp) found) lane
          | false =>
            rw [zero, Bool.cond_false] at found
            cases full : ((Lanes.nonzero x).beq Lanes.ones && (Lanes.nonzero y).beq Lanes.ones) with
            | true =>
              rw [full, Bool.cond_true] at found
              rw [Bool.and_eq_true] at full
              subst isX isY
              funext lane
              refine (ite_eq_right (nonzero_ones full.1 lane)).trans
                (Eq.trans ?_ (ite_eq_right (nonzero_ones full.2 lane)).symm)
              exact congrFun (earlier yes (by simp) found) lane
            | false =>
              rw [full, Bool.cond_false] at found
              exact all found
        · exact all found
      · rcases args with _ | ⟨first, more⟩
        · exact eval_common holds fun _ => ⟨fun r eq => by subst eq; exact found, fun r eq => by subst eq; exact found,
            fun eq => by subst eq; cases found⟩
        · refine whole ?_ (by simp)
          unfold sameNode at found
          split at found
          · contradiction
          · contradiction
          · cases found
          · rename_i op eq _; exact (shape ⟨_, _, _, op, eq⟩).elim
          · exact found

theorem mask_bit {registers mask : Nat} (small : mask.blt (2 ^ registers) = true) {register : Nat}
    (bit : mask.testBit register = true) : register < registers := by
  by_contra large
  have := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.blt_eq.mp small)
    (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt large)))
  rw [this] at bit; cases bit

theorem keeps_holds {last : SymPoint} {a b : Env} {common next : Common} {mine theirs : Log (Option Nat)}
    {registers : Nat} (wf : last.regs.graph.Wf)
    (inside : ∀ index id, last.regs.sgpr.get index = some id ∨ last.regs.vgpr.get index = some id →
      id < last.regs.graph.size) (correctA : Correct mine a last.regs.graph)
    (correctB : Correct theirs b last.regs.graph) (holds : common.Holds a b)
    (found : keeps last common next (same common last.regs.graph mine theirs) registers = true) :
    next.Holds (last.after a) (last.after b) := by
  simp only [keeps, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true'] at found
  obtain ⟨⟨⟨scalars, vectors⟩, smallS⟩, smallV⟩ := found
  refine { holds with
    start := congrArg (· + last.interval) holds.start, scalar := fun register bit => ?_, vector := fun register bit => ?_ }
  · have := (scalars register (mask_bit smallS bit)).resolve_left (by rw [bit]; decide)
    show (last.regs.values a).sgpr register = (last.regs.values b).sgpr register
    simp only [SymRegs.values]
    split at this
    · rename_i id here
      simp only [here]
      exact congrFun (same_correct wf correctA correctB holds (inside register id (.inl here)) this) 0
    · rename_i none
      simp only [none]
      exact holds.scalar register this
  · have := (vectors register (mask_bit smallV bit)).resolve_left (by rw [bit]; decide)
    show (last.regs.values a).vgpr register = (last.regs.values b).vgpr register
    simp only [SymRegs.values]
    split at this
    · rename_i id here
      simp only [here]
      rw [same_correct wf correctA correctB holds (inside register id (.inr here)) this]
    · rename_i none
      simp only [none]
      exact holds.vector register this

theorem common_expected : CommonExpected := fun _ _ _ _ _ _ _ _ wf inside correctA correctB holds =>
  ⟨fun _ small found => same_correct wf correctA correctB holds small found,
    keeps_holds wf inside correctA correctB holds⟩

/-! ### Operations that meet -/

/-- `uses` lists every byte of LDS that the operation touches. -/
structure Lists (uses : List (Use waves)) (entry : Nat × Pending) : Prop where
  stores : ∀ byte, entry.2.StoresAt .lds byte → ∃ use ∈ uses, use.writes = true ∧ use.first ≤ entry.1 ∧
    entry.1 ≤ use.last ∧ use.bytes.testBit byte = true
  reads : ∀ byte, entry.2.ReadsAt .lds byte → ∃ use ∈ uses, use.first ≤ entry.1 ∧
    entry.1 ≤ use.last ∧ use.bytes.testBit byte = true

theorem Lists.mono {uses more : List (Use waves)} {entry : Nat × Pending} (lists : Lists uses entry)
    (sub : ∀ use ∈ uses, use ∈ more) : Lists more entry :=
  ⟨fun byte touch => (lists.stores byte touch).imp fun _ h => ⟨sub _ h.1, h.2⟩,
    fun byte touch => (lists.reads byte touch).imp fun _ h => ⟨sub _ h.1, h.2⟩⟩

theorem Lists.apart {left right : List (Use waves)} {a b : Nat × Pending} (listsA : Lists left a)
    (listsB : Lists right b) (never : ∀ u ∈ left, ∀ v ∈ right, Never u v) (interval : a.1 = b.1) :
    ¬Meet a.2 b.2 := by
  have clash {u v : Use waves} (inU : u ∈ left) (inV : v ∈ right) (u₁ : u.first ≤ a.1) (u₂ : a.1 ≤ u.last)
      (v₁ : v.first ≤ b.1) (v₂ : b.1 ≤ v.last) (writes : u.writes = true ∨ v.writes = true) {byte : Nat}
      (bitU : u.bytes.testBit byte = true) (bitV : v.bytes.testBit byte = true) : False :=
    never u inU v inV (a.1 + 1) a.1 (Nat.lt_succ_self _) u₁ u₂ (interval ▸ v₁) (interval ▸ v₂) writes byte ⟨bitU, bitV⟩
  rintro ⟨byte, ⟨atA, atB⟩ | ⟨atA, atB⟩ | ⟨atA, atB⟩⟩
  · obtain ⟨u, inU, writes, u₁, u₂, bitU⟩ := listsA.stores byte atA
    obtain ⟨v, inV, -, v₁, v₂, bitV⟩ := listsB.stores byte atB
    exact clash inU inV u₁ u₂ v₁ v₂ (.inl writes) bitU bitV
  · obtain ⟨u, inU, writes, u₁, u₂, bitU⟩ := listsA.stores byte atA
    obtain ⟨v, inV, v₁, v₂, bitV⟩ := listsB.reads byte atB
    exact clash inU inV u₁ u₂ v₁ v₂ (.inl writes) bitU bitV
  · obtain ⟨u, inU, u₁, u₂, bitU⟩ := listsA.reads byte atA
    obtain ⟨v, inV, writes, v₁, v₂, bitV⟩ := listsB.stores byte atB
    exact clash inU inV u₁ u₂ v₁ v₂ (.inr writes) bitU bitV

theorem Matches.lists {entry : Nat × Pending} {uses : List (Use waves)} (matching : Matches entry uses)
    (plain : entry.2.placed .lds = entry.2.stores .lds) :
    Lists (uses.filter fun use => !use.bytes.beq 0) entry := by
  have keep {use : Use waves} {byte : Nat} (member : use ∈ uses) (bit : use.bytes.testBit byte = true) :
      use ∈ uses.filter fun use => !use.bytes.beq 0 := by
    refine List.mem_filter.mpr ⟨member, ?_⟩
    cases zero : use.bytes.beq 0 with
    | false => rfl
    | true => rw [Nat.eq_of_beq_eq_true zero, Nat.zero_testBit] at bit; cases bit
  constructor
  · rintro byte ⟨store, member, low, high⟩
    obtain ⟨use, inside, writes, first, last, bits⟩ := matching.stores store (plain ▸ member)
    have bit := bits (byte - store.1) (by omega)
    rw [Nat.add_sub_cancel' low] at bit
    exact ⟨use, keep inside bit, writes, first, last, bit⟩
  · rintro byte ⟨read, member, space, low, high⟩
    obtain ⟨use, inside, -, first, last, bits⟩ := matching.reads read member space
    have bit := bits (byte - read.2) (by omega)
    rw [Nat.add_sub_cancel' low] at bit
    exact ⟨use, keep inside bit, first, last, bit⟩

theorem denote_placed (env : Env) (G : Graph) (op : SymOp) :
    (op.denote env G).placed .lds = (op.denote env G).stores .lds := by cases op <;> rfl

theorem denote_silent (env : Env) (G : Graph) {op : SymOp} (store : isStore op = true) :
    (op.denote env G).reads = [] := by
  cases op with
  | store _ _ address | nstore _ _ _ address => rfl
  | _ => cases store

/-! ### One pass -/

/-- The memory operations of a run with their intervals, as terms. -/
def terms (events : List Event) : List (Nat × SymOp) := events.filterMap fun
  | .access interval op | .update interval op | .readback interval op _ => some (interval, op)
  | _ => none

theorem operations_terms (env : Env) (G : Graph) (events : List Event) :
    operations env G events = (terms events).map fun entry => (env.start + entry.1, entry.2.denote env G) := by
  rw [terms, operations, List.map_filterMap]
  exact List.filterMap_congr fun event _ => by cases event <;> rfl

theorem shared_terms (alike : Log (Option Nat)) (events : List Event) :
    shared alike events = (terms events).map fun entry =>
      isStore entry.2 && entry.2.ids.all fun id => (value? alike id).isSome := by
  rw [terms, shared, List.map_filterMap]
  exact List.filterMap_congr fun event _ => by cases event <;> rfl

theorem terms_bounded {G : Graph} {events : List Event} (bounded : Bounded G events) :
    ∀ entry ∈ terms events, ∀ id ∈ entry.2.ids, id < G.size := by
  intro entry member id used
  obtain ⟨event, inside, eq⟩ := List.mem_filterMap.mp member
  have := bounded event inside
  cases event <;> cases eq
  · exact this id used
  · exact this id used
  · exact this id (by simp [Event.ids, used])

theorem Never.symm {a b : Use waves} (never : Never a b) : Never b a :=
  fun count t less b₁ b₂ a₁ a₂ writes byte both => never count t less a₁ a₂ b₁ b₂ writes.symm byte both.symm

/-- The two operations are one store that the waves share. -/
def Twins (twin : Fin waves → Fin waves) (i j : Fin waves) (a b : Pending) : Prop :=
  a = b ∧ twin i = twin j ∧ a.reads = []

structure Pass (limit : Nat) (twin : Fin waves → Fin waves) (ops : Fin waves → List (Nat × Pending))
    (uses : List (Use waves)) : Prop where
  lists : ∀ i, ∀ entry ∈ ops i, Lists uses entry
  meet : ∀ (i j : Fin waves) (m n : Nat) (a b : Nat × Pending), (ops i)[m]? = some a → (ops j)[n]? = some b → a.1 = b.1 → Meet a.2 b.2 →
    m = n ∧ (i = j ∨ Twins twin i j a.2 b.2)
  allowed : ∀ i, ∀ entry ∈ ops i,
    (∀ read ∈ entry.2.reads, read.1 = .lds → read.2 % entry.2.size = 0 ∧ read.2 + entry.2.size ≤ limit) ∧
    ∀ store ∈ entry.2.stores .lds, store.1 % entry.2.size = 0 ∧ store.1 + entry.2.size ≤ limit

theorem pass_holds {limit registers start : Nat} {twin : Fin waves → Fin waves}
    (involution : ∀ wave, twin (twin wave) = twin wave) {stretch : Stretch waves} {next : Option (Stretch waves)}
    {uses : Fin waves → List (Use waves)} (fits : stretch.Fits limit registers twin next uses) {env : Fin waves → Env}
    (starts : ∀ wave, (env wave).start = start) (facts : ∀ wave, (stretch.facts wave).Holds (env wave))
    (common : ∀ wave, stretch.common.Holds (env wave) (env (twin wave)))
    (never : (((List.finRange waves).flatMap uses).map (·.shift start)).Pairwise Never) :
    Pass limit twin (fun wave => operations (env wave) stretch.last.regs.graph stretch.events)
      (((List.finRange waves).flatMap uses).map (·.shift start)) := by
  have correct (wave : Fin waves) := facts_correct fits.wf (facts wave)
  rw [List.map_flatMap, List.pairwise_flatMap] at never
  obtain ⟨within, between⟩ := never
  have between {r r' : Fin waves} (other : r ≠ r') {u v : Use waves} (inU : u ∈ (uses r).map (·.shift start))
      (inV : v ∈ (uses r').map (·.shift start)) : Never u v := by
    have all : (List.finRange waves).Pairwise fun a b => ∀ x ∈ (uses a).map (·.shift start),
        ∀ y ∈ (uses b).map (·.shift start), Never x y ∧ Never y x :=
      between.imp fun h x inX y inY => ⟨h x inX y inY, (h x inX y inY).symm⟩
    have : Std.Symm fun a b : Fin waves => ∀ x ∈ (uses a).map (·.shift start),
        ∀ y ∈ (uses b).map (·.shift start), Never x y ∧ Never y x := ⟨fun _ _ h x inX y inY => (h y inY x inX).symm⟩
    exact (all.forall (List.mem_finRange r) (List.mem_finRange r') other u inU v inV).1
  -- the accesses of one operation
  have slots (r : Fin waves) : ∃ slot : Nat → List (Use waves), (∀ m, ∀ u ∈ slot m, u ∈ (uses r).map (·.shift start)) ∧
      (∀ m n, m ≠ n → ∀ u ∈ slot m, ∀ v ∈ slot n, Never u v) ∧
      ∀ m a, (operations (env r) stretch.last.regs.graph stretch.events)[m]? = some a → Lists (slot m) a ∨
        twin r ≠ r ∧ a.2.reads = [] ∧
          (operations (env (twin r)) stretch.last.regs.graph stretch.events)[m]? = some a := by
    have view := fits.view r
    obtain ⟨lists, found, eq⟩ := Option.map_eq_some_iff.mp view
    obtain ⟨matching, -, -⟩ := parts_correct (correct r) fits.bounded found
    rw [starts r] at matching
    dsimp only at eq
    generalize isFlags : (bif decide (twin r = r) then lists.map fun _ => false else shared (same stretch.common
      stretch.last.regs.graph ((stretch.facts r).values stretch.last.regs.graph)
      ((stretch.facts (twin r)).values stretch.last.regs.graph)) stretch.events) = flags at eq
    have own := within r (List.mem_finRange r)
    rw [← eq, List.map_flatMap, List.pairwise_flatMap] at own
    let cell (m : Nat) : List (Use waves) := match (lists.zip flags)[m]? with
      | some entry => (bif entry.2 then [] else entry.1.filter fun use => !use.bytes.beq 0).map (·.shift start)
      | none => []
    refine ⟨cell, fun m u inU => ?_, fun m n other u inU v inV => ?_, fun m a here => ?_⟩
    · dsimp only [cell] at inU
      split at inU
      · rename_i entry here
        rw [← eq, List.map_flatMap]
        exact List.mem_flatMap.mpr ⟨entry, List.mem_of_getElem? here, inU⟩
      · cases inU
    · dsimp only [cell] at inU inV
      split at inU
      swap
      · cases inU
      rename_i x hereX
      split at inV
      swap
      · cases inV
      rename_i y hereY
      obtain ⟨boundX, rfl⟩ := List.getElem?_eq_some_iff.mp hereX
      obtain ⟨boundY, rfl⟩ := List.getElem?_eq_some_iff.mp hereY
      have apart := List.pairwise_iff_getElem.mp own.2
      rcases Nat.lt_or_gt_of_ne other with less | less
      · exact apart m n boundX boundY less u inU v inV
      · exact (apart n m boundY boundX less v inV u inU).symm
    · have bound := (List.getElem?_eq_some_iff.mp here).1
      have long : lists.length = (terms stretch.events).length := by
        have := matching.length_eq
        rw [List.length_map, operations_terms, List.length_map] at this; exact this.symm
      have short : m < (terms stretch.events).length := by rwa [operations_terms, List.length_map] at bound
      have wide : flags.length = (terms stretch.events).length := by
        rw [← isFlags]
        cases decide (twin r = r)
        · rw [Bool.cond_false, shared_terms, List.length_map]
        · rw [Bool.cond_true, List.length_map, long]
      have entry : (lists.zip flags)[m]? = some (lists[m], flags[m]) := by
        rw [List.getElem?_eq_getElem (by rw [List.length_zip]; omega), List.getElem_zip]
      have shape : a = ((env r).start + ((terms stretch.events)[m]).1,
          ((terms stretch.events)[m]).2.denote (env r) stretch.last.regs.graph) := by
        rw [operations_terms, List.getElem?_map, List.getElem?_eq_getElem short] at here
        exact (Option.some.inj here).symm
      cases flag : flags[m] with
      | false =>
        left
        have cellIs : cell m = (lists[m].filter fun use => !use.bytes.beq 0).map (·.shift start) := by
          simp only [cell, entry, flag, Bool.cond_false]
        have one : Matches a (lists[m].map (·.shift start)) := by
          have := List.forall₂_iff_get.mp matching
          have := this.2 m bound (by rw [List.length_map]; omega)
          simp only [List.get_eq_getElem, List.getElem_map] at this
          rwa [(List.getElem?_eq_some_iff.mp here).2] at this
        have := one.lists (by rw [shape]; exact denote_placed ..)
        rw [cellIs]
        rw [List.filter_map] at this
        exact this
      | true =>
        right
        have moved : twin r ≠ r := by
          intro fixed
          subst isFlags
          simp only [fixed, decide_true, Bool.cond_true, List.getElem_map] at flag
          cases flag
        have flag : (isStore ((terms stretch.events)[m]).2 && ((terms stretch.events)[m]).2.ids.all fun id =>
            (value? (same stretch.common stretch.last.regs.graph ((stretch.facts r).values stretch.last.regs.graph)
              ((stretch.facts (twin r)).values stretch.last.regs.graph)) id).isSome) = true := by
          subst isFlags
          simp only [decide_eq_false moved, Bool.cond_false, shared_terms, List.getElem_map] at flag
          exact flag
        rw [Bool.and_eq_true, List.all_eq_true] at flag
        have equal := denote_env (env := env r) (env' := env (twin r)) (G := stretch.last.regs.graph)
          (op := ((terms stretch.events)[m]).2) fun id used =>
            same_correct fits.wf (correct r) (correct (twin r)) (common r)
              (terms_bounded fits.bounded _ (List.getElem_mem short) id used) (flag.2 id used)
        refine ⟨moved, by rw [shape]; exact denote_silent _ _ flag.1, ?_⟩
        rw [operations_terms, List.getElem?_map, List.getElem?_eq_getElem short, shape, starts, starts, equal]
        rfl
  -- the wave whose accesses stand for an operation
  have stands (i : Fin waves) (m : Nat) (a : Nat × Pending)
      (here : (operations (env i) stretch.last.regs.graph stretch.events)[m]? = some a) :
      ∃ r, (r = i ∨ r = twin i ∧ a.2.reads = []) ∧
        (operations (env r) stretch.last.regs.graph stretch.events)[m]? = some a ∧
        Lists ((slots r).choose m) a := by
    rcases (slots i).choose_spec.2.2 m a here with lists | ⟨-, silent, there⟩
    · exact ⟨i, .inl rfl, here, lists⟩
    · rcases (slots (twin i)).choose_spec.2.2 m a there with lists | ⟨moved, -⟩
      · exact ⟨twin i, .inr ⟨rfl, silent⟩, there, lists⟩
      · exact (moved (involution i)).elim
  refine ⟨fun i a member => ?_, fun i j m n a b hereA hereB interval meets => ?_, fun i => ?_⟩
  · obtain ⟨m, bound, rfl⟩ := List.getElem_of_mem member
    obtain ⟨r, -, -, lists⟩ := stands i m _ (List.getElem?_eq_getElem bound)
    refine lists.mono fun u inU => ?_
    rw [List.map_flatMap]
    exact List.mem_flatMap.mpr ⟨r, List.mem_finRange r, (slots r).choose_spec.1 m u inU⟩
  · obtain ⟨r, fromI, thereA, listsA⟩ := stands i m a hereA
    obtain ⟨r', fromJ, thereB, listsB⟩ := stands j n b hereB
    have waveSame : r = r' := by
      by_contra other
      exact listsA.apart listsB (fun u inU v inV => between other ((slots r).choose_spec.1 m u inU)
        ((slots r').choose_spec.1 n v inV)) interval meets
    subst waveSame
    have indexSame : m = n := by
      by_contra other
      exact listsA.apart listsB (fun u inU v inV => (slots r).choose_spec.2.1 m n other u inU v inV) interval meets
    subst indexSame
    refine ⟨rfl, ?_⟩
    by_cases one : i = j
    · exact .inl one
    have equal : a = b := Option.some.inj (thereA.symm.trans thereB)
    subst equal
    right
    refine ⟨rfl, ?_, ?_⟩
    · rcases fromI with rfl | ⟨rfl, -⟩ <;> rcases fromJ with same | ⟨same, -⟩
      · exact congrArg twin same
      · rw [same, involution]
      · rw [← same, involution]
      · exact same
    · rcases fromI with rfl | ⟨-, silent⟩
      · rcases fromJ with same | ⟨-, silent⟩
        · exact (one same).elim
        · exact silent
      · exact silent
  · obtain ⟨lists, found, -⟩ := Option.map_eq_some_iff.mp (fits.view i)
    exact (parts_correct (correct i) fits.bounded found).2.2

/-! ### Programs -/

variable {limit registers : Nat} {twin : Fin waves → Fin waves}

theorem iterate_start (last : SymPoint) (env : Env) (pass : Nat) :
    (last.iterate env pass).start = env.start + pass * last.interval := by
  induction pass with
  | zero => simp [SymPoint.iterate]
  | succ pass ih =>
    show (last.iterate env pass).start + last.interval = _
    rw [ih, Nat.succ_mul, Nat.add_assoc]

/-- What holds of the waves at the head of a run. -/
structure Ready (twin : Fin waves → Fin waves) (stretch : Stretch waves) (env : Fin waves → Env) (start : Nat) : Prop where
  starts : ∀ wave, (env wave).start = start
  facts : ∀ wave, (stretch.facts wave).Holds (env wave)
  common : ∀ wave, stretch.common.Holds (env wave) (env (twin wave))

theorem Ready.step {stretch after : Stretch waves} {next : Option (Stretch waves)} {uses : Fin waves → List (Use waves)}
    {env : Fin waves → Env} {start : Nat} (ready : Ready twin stretch env start)
    (fits : stretch.Fits limit registers twin next uses)
    (reaches : ∀ wave, stretch.reaches after registers twin
      (fun wave => (stretch.facts wave).values stretch.last.regs.graph) wave = true) :
    Ready twin after (fun wave => stretch.last.after (env wave)) (start + stretch.last.interval) := by
  have correct (wave : Fin waves) := facts_correct fits.wf (ready.facts wave)
  refine ⟨fun wave => congrArg (· + stretch.last.interval) (ready.starts wave), fun wave => ?_, fun wave => ?_⟩
  · exact leads_holds fits.wf fits.within (ready.facts wave) (correct wave) (Bool.and_eq_true_iff.mp (reaches wave)).1
  · exact keeps_holds fits.wf fits.within (correct wave) (correct (twin wave)) (ready.common wave)
      (Bool.and_eq_true_iff.mp (reaches wave)).2

theorem Ready.iterate {stretch : Stretch waves} {next : Option (Stretch waves)} {uses : Fin waves → List (Use waves)}
    {env : Fin waves → Env} {start : Nat} (ready : Ready twin stretch env start)
    (fits : stretch.Fits limit registers twin next uses) {count : Nat} (own : stretch.repeats = false → count = 1) :
    ∀ pass, (pass < count ∨ stretch.repeats = true) →
      Ready twin stretch (fun wave => stretch.last.iterate (env wave) pass) (start + pass * stretch.last.interval)
  | 0, _ => by simpa [SymPoint.iterate] using ready
  | pass + 1, small => by
    have again : stretch.repeats = true := by
      cases again : stretch.repeats with
      | true => rfl
      | false => have := own again; rw [again] at small; simp at small; omega
    have := (ready.iterate fits own pass (.inr again)).step fits (fits.again again)
    rwa [Nat.add_assoc, ← Nat.succ_mul] at this

theorem Ready.onward {stretch after : Stretch waves} {next : Option (Stretch waves)} {uses : Fin waves → List (Use waves)}
    {env : Fin waves → Env} {start : Nat} (ready : Ready twin stretch env start)
    (fits : stretch.Fits limit registers twin next uses) {count : Nat} (own : stretch.repeats = false → count = 1)
    (member : after ∈ next) :
    Ready twin after (fun wave => stretch.last.iterate (env wave) count) (start + count * stretch.last.interval) := by
  cases again : stretch.repeats with
  | true =>
    have := ready.iterate fits own count (.inr again)
    obtain ⟨facts, common⟩ := fits.left again after member
    exact ⟨this.starts, facts ▸ this.facts, common ▸ this.common⟩
  | false =>
    obtain rfl := own again
    have := ready.step fits (fits.onward again after member)
    rwa [Nat.one_mul]

theorem program_holds (involution : ∀ wave, twin (twin wave) = twin wave) :
    ∀ {program : List (Stretch waves × (Fin waves → List (Use waves)))} {counts : List Nat} {env : Fin waves → Env}
      {start : Nat}, Fit limit registers twin program → Runs (pieces program) counts →
      (∀ head ∈ program.head?, Ready twin head.1 env start) → (laid start (pieces program) counts).Pairwise Never →
      let issued := fun wave => issuedThrough (program.map Prod.fst) counts (env wave)
      (∀ i, ∀ entry ∈ issued i, Lists (laid start (pieces program) counts) entry) ∧
      (∀ i j, i ≠ j → ∀ a ∈ issued i, ∀ b ∈ issued j, a.1 = b.1 → Meet a.2 b.2 → Twins twin i j a.2 b.2) ∧
      (∀ i, (issued i).Pairwise fun a b => a.1 = b.1 → ¬Meet a.2 b.2) ∧
      ∀ i, ∀ entry ∈ issued i,
        (∀ read ∈ entry.2.reads, read.1 = .lds → read.2 % entry.2.size = 0 ∧ read.2 + entry.2.size ≤ limit) ∧
        ∀ store ∈ entry.2.stores .lds, store.1 % entry.2.size = 0 ∧ store.1 + entry.2.size ≤ limit
  | [], _, _, _, _, _, _, _ => by
    simp only [List.map_nil, issuedThrough]
    exact ⟨nofun, nofun, fun _ => .nil, nofun⟩
  | _ :: _, [], _, _, _, runs, _, _ => by cases runs
  | (stretch, uses) :: rest, count :: counts, env, start, fit, runs, ready, never => by
    obtain ⟨own, others⟩ := List.forall₂_cons.mp runs
    have ready : Ready twin stretch env start := ready (stretch, uses) rfl
    obtain ⟨here, there, across⟩ := List.pairwise_append.mp never
    obtain ⟨each, passes⟩ := List.pairwise_flatMap.mp here
    have later := program_holds involution (env := fun wave => stretch.last.iterate (env wave) count) fit.2 others
      (fun head member => ready.onward fit.1 own (by
        rw [Option.mem_def] at member ⊢; rw [member]; rfl)) there
    dsimp only at later
    obtain ⟨listsR, meetR, soloR, allowedR⟩ := later
    have pass (k : Nat) (small : k < count) := pass_holds involution fit.1
      (ready.iterate fit.1 own k (.inl small)).starts (ready.iterate fit.1 own k (.inl small)).facts
      (ready.iterate fit.1 own k (.inl small)).common (each k (List.mem_range.mpr small))
    -- an operation of this run
    have split {i : Fin waves} {a : Nat × Pending} (member : a ∈ (List.range count).flatMap fun pass =>
        operations (stretch.last.iterate (env i) pass) stretch.last.regs.graph stretch.events) :
        ∃ k < count, a ∈ operations (stretch.last.iterate (env i) k) stretch.last.regs.graph stretch.events := by
      obtain ⟨k, small, member⟩ := List.mem_flatMap.mp member
      exact ⟨k, List.mem_range.mp small, member⟩
    have listsH (i : Fin waves) (a : Nat × Pending) (member : a ∈ (List.range count).flatMap fun pass =>
        operations (stretch.last.iterate (env i) pass) stretch.last.regs.graph stretch.events) :
        Lists ((List.range count).flatMap fun pass => ((List.finRange waves).flatMap uses).map
          (·.shift (start + pass * stretch.last.interval))) a := by
      obtain ⟨k, small, member⟩ := split member
      exact ((pass k small).lists i a member).mono fun u inU =>
        List.mem_flatMap.mpr ⟨k, List.mem_range.mpr small, inU⟩
    have distinct {i j : Fin waves} {k k' : Nat} (small : k < count) (small' : k' < count) (other : k ≠ k')
        {a b : Nat × Pending} (inA : a ∈ operations (stretch.last.iterate (env i) k) stretch.last.regs.graph stretch.events)
        (inB : b ∈ operations (stretch.last.iterate (env j) k') stretch.last.regs.graph stretch.events)
        (interval : a.1 = b.1) : ¬Meet a.2 b.2 := by
      refine ((pass k small).lists i a inA).apart ((pass k' small').lists j b inB) (fun u inU v inV => ?_) interval
      have order := List.pairwise_iff_getElem.mp passes
      rcases Nat.lt_or_gt_of_ne other with less | less
      · exact order k k' (by simpa) (by simpa) less u (by simpa using inU) v (by simpa using inV)
      · exact (order k' k (by simpa) (by simpa) less v (by simpa using inV) u (by simpa using inU)).symm
    dsimp only
    simp only [List.map_cons, issuedThrough]
    refine ⟨fun i a member => ?_, fun i j other a inA b inB interval meets => ?_, fun i => ?_, fun i a member => ?_⟩
    · rcases List.mem_append.mp member with member | member
      · exact (listsH i a member).mono fun u inU => List.mem_append_left _ inU
      · exact (listsR i a member).mono fun u inU => List.mem_append_right _ inU
    · rcases List.mem_append.mp inA with inA | inA <;> rcases List.mem_append.mp inB with inB | inB
      · obtain ⟨k, small, inA⟩ := split inA
        obtain ⟨k', small', inB⟩ := split inB
        by_cases same : k = k'
        · subst same
          obtain ⟨m, boundA, rfl⟩ := List.getElem_of_mem inA
          obtain ⟨n, boundB, rfl⟩ := List.getElem_of_mem inB
          exact ((pass k small).meet i j m n _ _ (List.getElem?_eq_getElem boundA) (List.getElem?_eq_getElem boundB)
            interval meets).2.resolve_left other
        · exact (distinct small small' same inA inB interval meets).elim
      · exact ((listsH i a inA).apart (listsR j b inB) (fun u inU v inV => across u inU v inV) interval meets).elim
      · exact ((listsR i a inA).apart (listsH j b inB) (fun u inU v inV => (across v inV u inU).symm) interval
          meets).elim
      · exact meetR i j other a inA b inB interval meets
    · refine List.pairwise_append.mpr ⟨List.pairwise_flatMap.mpr ⟨fun k small => ?_, ?_⟩, soloR i,
        fun a inA b inB interval => (listsH i a inA).apart (listsR i b inB) (fun u inU v inV => across u inU v inV) interval⟩
      · refine List.pairwise_iff_getElem.mpr fun m n boundA boundB less interval meets => ?_
        have := ((pass k (List.mem_range.mp small)).meet i i m n _ _ (List.getElem?_eq_getElem boundA)
          (List.getElem?_eq_getElem boundB) interval meets).1
        omega
      · refine List.pairwise_lt_range.imp_of_mem fun {k k'} inK inK' less a inA b inB interval => ?_
        exact distinct (List.mem_range.mp inK) (List.mem_range.mp inK') (Nat.ne_of_lt less) inA inB interval
    · rcases List.mem_append.mp member with member | member
      · obtain ⟨k, small, member⟩ := split member
        exact (pass k small).allowed i a member
      · exact allowedR i a member

theorem looped_expected : LoopedExpected := by
  intro waves limit registers reach twin program env counts involution fit positive short few starts holds runs
  have all := (loops_expected waves reach (pieces program) positive short).mpr few counts runs
  have never := (check_laid short).mp all
  obtain ⟨-, meet, solo, allowed⟩ := program_holds involution fit runs
    (fun head member => ⟨starts, fun wave => (holds head member wave).1, fun wave => (holds head member wave).2⟩) never
  exact ⟨meet, solo, allowed⟩

/-! ### Conditions of a certificate -/

/-- A run from registers of which some are known gives a well-formed graph, in any environment. -/
theorem known_formed {code : Code} {stops : List Nat} {steps pc : Nat} {decisions : List Bool}
    {known : List (SReg × Word)} {olderVm olderLgkm : Bool} {result : SymPoint × List Event}
    (ran : run code stops steps decisions { regs := .launch known, pc, olderVm, olderLgkm } = .ok result)
    (agree : ∃ sgpr : SReg → Word, ∀ entry ∈ known, sgpr entry.1 = entry.2) :
    result.1.regs.graph.Wf ∧ (∀ index id, result.1.regs.sgpr.get index = some id ∨
      result.1.regs.vgpr.get index = some id → id < result.1.regs.graph.size) ∧
    Bounded result.1.regs.graph result.2 := by
  let P : Plan Unit 1 := ({ global := fun _ => [], lds := fun _ _ _ => [] } : Stores Unit 1).plan (fun _ => 0) fun _ _ => 0
  obtain ⟨sgpr, agree⟩ := agree
  let env : Env := { blank with
    regs := { blank.regs with sgpr }, global := P.globalStart, final := P.globalEnd, lds := P.ldsAt () }
  have first : SymPoint.Describes { regs := .launch known, pc, olderVm, olderLgkm } env { regs := env.regs, pc } :=
    { regs := launch_describes known agree, pc := rfl, interval := rfl, vm := ⟨[], [], rfl, .nil, fun _ => rfl, nofun⟩
      lgkm := ⟨[], [], rfl, .nil, fun _ => rfl, nofun⟩
      vm_global := fun op member => absurd member List.not_mem_nil, finished := rfl
      stores := fun entry member => absurd member List.not_mem_nil }
  obtain ⟨-, bounded, _, described⟩ := run_le (program := fun pc => (code.get pc).join) ⟨fun _ => False, fun _ => False, 0⟩ 0
    (code := code) (fun _ _ found => congrArg Option.join found) (P := P) (g := ()) (env := env) ⟨rfl, rfl, rfl⟩ steps first rfl ran
  refine ⟨described.regs.wf, fun index id used => ?_, bounded⟩
  rcases used with used | used
  · have := described.regs.sgpr index
    rw [used] at this; exact this.bound
  · have := described.regs.vgpr index
    rw [used] at this; exact this.bound

theorem run_formed {code : Code} {stops : List Nat} {steps pc : Nat} {decisions : List Bool} {result : SymPoint × List Event}
    (ran : run code stops steps decisions { regs := .launch [], pc } = .ok result) :
    result.1.regs.graph.Wf ∧ (∀ index id, result.1.regs.sgpr.get index = some id ∨
      result.1.regs.vgpr.get index = some id → id < result.1.regs.graph.size) ∧
    Bounded result.1.regs.graph result.2 := known_formed ran ⟨fun _ => 0, by simp⟩

/-- Registers that two waves have in common after any number of passes. -/
theorem common_iterate {last : SymPoint} {a b : Env} {common : Common} {factsA factsB : Facts} {registers : Nat}
    (wf : last.regs.graph.Wf)
    (inside : ∀ index id, last.regs.sgpr.get index = some id ∨ last.regs.vgpr.get index = some id →
      id < last.regs.graph.size) (holds : common.Holds a b) (isA : factsA.Holds a) (isB : factsB.Holds b)
    (keepA : leads last factsA factsA (factsA.values last.regs.graph) = true)
    (keepB : leads last factsB factsB (factsB.values last.regs.graph) = true)
    (kept : keeps last common common (same common last.regs.graph (factsA.values last.regs.graph)
      (factsB.values last.regs.graph)) registers = true) (pass : Nat) :
    common.Holds (last.iterate a pass) (last.iterate b pass) ∧ factsA.Holds (last.iterate a pass) ∧
      factsB.Holds (last.iterate b pass) := by
  induction pass with
  | zero => exact ⟨holds, isA, isB⟩
  | succ pass ih =>
    obtain ⟨holds, isA, isB⟩ := ih
    exact ⟨keeps_holds wf inside (facts_correct wf isA) (facts_correct wf isB) holds kept,
      leads_holds wf inside isA (facts_correct wf isA) keepA, leads_holds wf inside isB (facts_correct wf isB) keepB⟩

/-- The memory accesses among the events of a run. -/
def accesses (events : List Event) : List Event := events.filter fun
  | .check _ | .decided .. => false
  | _ => true

theorem parts_accesses (log : Log (Option Nat)) (limit : Nat) (wave : Fin waves) (events : List Event) :
    parts log limit wave (accesses events) = parts log limit wave events := by
  induction events with
  | nil => rfl
  | cons event rest ih => cases event <;> simp only [accesses, List.filter_cons, Bool.false_eq_true, if_false, if_true,
      parts] <;> simp only [← ih, accesses]

theorem shared_accesses (alike : Log (Option Nat)) (events : List Event) :
    shared alike (accesses events) = shared alike events := by
  induction events with
  | nil => rfl
  | cons event rest ih =>
    simp only [shared, accesses] at ih
    cases event <;> simp [shared, accesses, List.filter_cons, List.filterMap_cons, ih]

/-- Two runs with the same accesses, such as a pass of a loop and the run that leaves it, give the same list. -/
theorem view_same {stretch stretch' : Stretch waves} (graph : stretch.last.regs.graph = stretch'.last.regs.graph)
    (facts : stretch.facts = stretch'.facts) (common : stretch.common = stretch'.common)
    (events : accesses stretch.events = accesses stretch'.events) (limit : Nat) (twin : Fin waves → Fin waves)
    (wave : Fin waves) :
    stretch.view limit twin (fun wave => (stretch.facts wave).values stretch.last.regs.graph) wave =
      stretch'.view limit twin (fun wave => (stretch'.facts wave).values stretch'.last.regs.graph) wave := by
  unfold Stretch.view
  rw [← parts_accesses _ _ _ stretch.events, ← parts_accesses _ _ _ stretch'.events, ← shared_accesses _ stretch.events,
    ← shared_accesses _ stretch'.events, graph, facts, common, events]

end AMDGPU.Timeline
