import AMDGPU.AITER.AttnFwdShared.Memory

/-!
From a launch state to the main code. Preloading firmware starts there with the arguments in registers.
Plain firmware starts at the symbol, where the first instructions load the same registers.
-/

namespace AMDGPU.AITER.AttnFwdShared

open Symbolic Lowering AMDGPU.AITER.AttnFwd

set_option maxRecDepth 1000000

variable {object : Object} {L : Dispatch} {before : Memory} {B : ℕ} {input : Input object.share object.queries object.keys B}
  {launch : Launch L.Group 4}

/-- What the machine does, by the runs of its workgroups. -/
noncomputable abbrev Object.plan (object : Object) {L : Dispatch} (launch : Launch L.Group 4) : Plan L.Group 4 :=
  groupPlan launch (fun g => (object.runOf g).graph) fun g => (object.runOf g).events

/-- In every interval of a workgroup a word of LDS has one writer. -/
theorem one_lds (lds : object.LdsHolds) (launched : Launched L before object.queries object.keys B input)
    (place : Placement L before object.share object.queries object.keys object.divide B)
    (ready : Prepared object L before launch) (g : L.Group) (interval : ℕ) :
    OneWriter ((object.stores launch).lds g interval) :=
  (lds launched place ready g (access := ⟨fun _ => True, fun _ => True, 32768⟩) rfl).oneWriter interval

/-- From prepared registers, every execution of the grid is free of faults and races and ends, and it
leaves what the run stores. -/
theorem grid_correct (facts : object.Facts) (lds : object.LdsHolds)
    (launched : Launched L before object.queries object.keys B input)
    (place : Placement L before object.share object.queries object.keys object.divide B)
    (ready : Prepared object L before launch) {start : Machine L.Group 4}
    (enter : Entered (object.plan launch) (Decode.program object.entries) (object.spec.access ℝ L before) start
      launch 64 known) :
    ∃ bound, start.Correct (Decode.program object.entries) (object.spec.access ℝ L before)
      (landed (object.stores launch).global launch.global) bound := by
  have ends g := (runs_facts facts launched g).ends
  have safe := all_safe facts lds launched place ready
  have oneGlobal := oneGlobal facts launched place ready (history := object.settled launch)
  have oneLds := one_lds lds launched place ready
  generalize object.spec.access ℝ L before = access at safe enter ⊢
  exact grid_of_runs (last := fun g => (object.runOf g).last) (events := fun g => (object.runOf g).events)
    facts.code_of ends enter oneGlobal oneLds safe

/-! ### Registers at launch -/

/-- What both kinds of firmware set. -/
structure Fresh (L : Dispatch) (x y z i : ℕ) (regs : Regs) : Prop where
  base : (pair (regs.sgpr 0) (regs.sgpr 1)).toNat = L.kernargBase
  first : regs.sgpr 16 = BitVec.ofNat 32 x
  second : regs.sgpr 17 = BitVec.ofNat 32 y
  third : regs.sgpr 18 = BitVec.ofNat 32 z
  item : ∀ lane : Fin 64, (regs.vgpr 0)[lane] = BitVec.ofNat 32 (64 * i + lane)
  exec : ∀ entry ∈ known, regs.sgpr entry.1 = entry.2

theorem pair_words (base : ℕ) (small : base < 2 ^ 64) : (pair ((BitVec.ofNat 64 base).extractLsb' 0 32)
    ((BitVec.ofNat 64 base).extractLsb' 32 32)).toNat = base := by
  have whole : pair ((BitVec.ofNat 64 base).extractLsb' 0 32) ((BitVec.ofNat 64 base).extractLsb' 32 32) =
      BitVec.ofNat 64 base := by
    apply BitVec.eq_of_getLsbD_eq
    intro k inside
    simp only [pair, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
    by_cases low : k < 32
    · simp [low]
    · simp [low, show k - 32 < 32 by omega, show 32 + (k - 32) = k by omega]
  rw [whole, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]

theorem append_halves (high low : Word) :
    (high ++ low).extractLsb' 0 32 = low ∧ (high ++ low).extractLsb' 32 32 = high := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro k inside <;>
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  · simp [inside]
  · simp [inside]

theorem fresh_of (place : Placement L before object.share object.queries object.keys object.divide B) {firmware : Firmware}
    {g : L.Group} {i : Fin 4} {wave : Wave} (starts : L.WaveStarts abi firmware 0 g i wave) :
    Fresh L g.1 g.2.1 g.2.2 i wave.regs := by
  have size : L.groupSize.size = 256 := by rw [place.groupSize]; rfl
  have inside (lane : Fin 64) : Dispatch.workItem i lane < 256 := by
    simp only [Dispatch.workItem]
    omega
  have user (k : ℕ) (word : Word) (two : (halves (BitVec.ofNat 64 L.kernargBase))[k]? = some word) :
      wave.regs.sgpr k = word := by
    refine starts.user k word ?_
    have pointer : abi.pointerWords L = halves (BitVec.ofNat 64 L.kernargBase) := by
      simp [Abi.pointerWords, abi]
    cases firmware
    · simpa only [Abi.userWords, pointer] using two
    · simp only [Abi.userWords, pointer]
      exact List.getElem?_append_left (List.getElem?_eq_some_iff.mp two).1 ▸ two
  exact {
    base := by
      rw [user 0 _ rfl, user 1 _ rfl]
      have := place.legal.addressable
      change L.kernargBase + 168 ≤ 2 ^ 64 at this
      exact pair_words _ (by omega)
    first := starts.group 0 _ rfl
    second := starts.group 1 _ rfl
    third := starts.group 2 _ rfl
    item := fun lane => by
      rw [starts.item lane (size ▸ inside lane)]
      have small := inside lane
      simp only [Abi.workItemWord, abi, Dispatch.itemX, place.groupSize]
      rw [Nat.mod_eq_of_lt small]
      rfl
    exec := by
      have all : wave.regs.pair 126 = BitVec.allOnes 64 := by
        apply BitVec.eq_of_getLsbD_eq
        intro k inside'
        have lane := starts.exec ⟨k, inside'⟩
        rw [size, decide_eq_true (inside ⟨k, inside'⟩)] at lane
        simp only [Regs.exec, Fin.getElem_fin, Vector.getElem_ofFn] at lane
        rw [BitVec.getLsbD_allOnes, decide_eq_true inside']
        exact lane
      have low : wave.regs.sgpr 126 = (wave.regs.pair 126).extractLsb' 0 32 := by
        exact (append_halves _ _).1.symm
      have high : wave.regs.sgpr 127 = (wave.regs.pair 126).extractLsb' 32 32 := by
        exact (append_halves _ _).2.symm
      intro entry listed
      simp only [known, List.mem_cons, List.not_mem_nil, or_false] at listed
      rcases listed with rfl | rfl
      · rw [low, all]
        rfl
      · rw [high, all]
        rfl }

theorem ready_of {x y z i : ℕ} {env : Env} (fresh : Fresh L x y z i env.regs) (global : env.global = before)
    (args : ∀ k < 14, env.regs.sgpr (2 + k) = L.kernarg.read (4 * k)) : Ready L before x y z i env :=
  ⟨global, fresh.base, args, fresh.first, fresh.second, fresh.third, fresh.item⟩

/-! ### The loads of plain firmware -/

/-- An argument word is an atom, numbered by its offset. -/
def arguments (item : ℕ) : Known where
  sgpr _ := none
  item
  argument offset := if offset.ble 164 then some ⟨0, [(offset, 1)]⟩ else none
  product _ _ := none

theorem prologue_wf : prologue.1.regs.graph.Wf := Graph.check_sound (by kernel_rfl)

/-- Registers 2 to 15 hold the first 14 words of the kernarg segment. -/
theorem prologue_loads : ((List.range 4).all fun i => (List.range 14).all fun k => match prologue.1.regs.sgpr.get (2 + k) with
    | some id => id.blt 17 && match prologue.1.regs.graph.affine (arguments (64 * i)) 5 0 id with
      | some form => form.same ⟨0, [(4 * k, 1)]⟩
      | none => false
    | none => false) = true := by kernel_rfl

/-- The other registers that the main code reads keep their values. -/
theorem prologue_keeps : ([16, 17, 18, 126, 127].all fun index => (prologue.1.regs.sgpr.get index).isNone) &&
    ([0, 1].all fun index => match prologue.1.regs.sgpr.get index with
      | some id => prologue.1.regs.graph.isSgpr index id
      | none => true) && (prologue.1.regs.vgpr.get 0).isNone = true := by kernel_rfl

theorem prologue_arguments : prologue.2.all (Run.argumentOk prologue.1.regs.graph) = true := by kernel_rfl

/-- The registers after the first 64 instructions of a wave. -/
noncomputable def loaded (start : Machine L.Group 4) (g : L.Group) (i : Fin 4) : Regs :=
  prologue.1.regs.values (waveEnv start.global (start.wave g i).regs fun _ => start.lds g)

theorem loaded_fresh {start : Machine L.Group 4} {g : L.Group} {i : Fin 4} {x y z : ℕ}
    (fresh : Fresh L x y z i (start.wave g i).regs) : Fresh L x y z i (loaded start g i) := by
  have keeps := prologue_keeps
  simp only [Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true, Option.isNone_iff_eq_none] at keeps
  obtain ⟨⟨⟨k16, k17, k18, k126, k127⟩, first, second⟩, item⟩ := keeps
  have same (index : ℕ) (ok : (match prologue.1.regs.sgpr.get index with
      | some id => prologue.1.regs.graph.isSgpr index id
      | none => true) = true) : (loaded start g i).sgpr index = (start.wave g i).regs.sgpr index := by
    simp only [loaded, SymRegs.values]
    split
    · rename_i id found
      rw [found] at ok
      exact Graph.isSgpr_value _ prologue_wf ok 0
    · rfl
  have none (index : ℕ) (ok : prologue.1.regs.sgpr.get index = none) :
      (loaded start g i).sgpr index = (start.wave g i).regs.sgpr index := same index (by rw [ok])
  exact {
    base := by
      rw [same 0 first, same 1 second]
      exact fresh.base
    first := (none 16 k16).trans fresh.first
    second := (none 17 k17).trans fresh.second
    third := (none 18 k18).trans fresh.third
    item := fun lane => by
      simp only [loaded, SymRegs.values, item]
      exact fresh.item lane
    exec := fun entry listed => by
      have value := fresh.exec entry listed
      simp only [known, List.mem_cons, List.not_mem_nil, or_false] at listed
      rcases listed with rfl | rfl
      · exact (none 126 k126).trans value
      · exact (none 127 k127).trans value }

theorem loaded_args {start : Machine L.Group 4} {g : L.Group} {i : Fin 4} {x y z : ℕ}
    (kernarg : L.KernargIn abi start.global) (fresh : Fresh L x y z i (start.wave g i).regs) (k : ℕ) (small : k < 14) :
    (loaded start g i).sgpr (2 + k) = L.kernarg.read (4 * k) := by
  have here := List.all_eq_true.mp (List.all_eq_true.mp prologue_loads i (List.mem_range.mpr i.isLt)) k
    (List.mem_range.mpr small)
  simp only [loaded, SymRegs.values]
  split at here
  · rename_i id found
    rw [found]
    rw [Bool.and_eq_true] at here
    have here := here.2
    split at here
    · rename_i form value
      have holds : (arguments (64 * i)).Holds (fun offset => L.kernarg.read offset)
          (waveEnv start.global (start.wave g i).regs fun _ => start.lds g) := by
        refine ⟨fun _ _ h => (by cases h), fresh.item, fun offset form h => ?_, fun _ _ _ h => (by cases h)⟩
        simp only [arguments] at h
        split at h
        · rename_i inside
          cases h
          have inside := Nat.ble_eq.mp inside
          simp only [waveEnv]
          rw [fresh.base, read_kernarg kernarg (by omega)]
          simp [Affine.value]
        · cases h
      dsimp only
      rw [Graph.affine_sound prologue_wf holds 5 0 id form value, Affine.eq_of_same here]
      simp [Affine.value]
    · cases here
  · cases here

/-! ### Both entries -/

theorem prologue_settled : prologue.1.regs.graph.settledBy 0 prologue.1.regs.graph.size = true := by kernel_rfl

theorem prologue_inside : (prologue.1.regs.graph.size.beq 17) = true := by kernel_rfl

theorem values_congr {S : SymRegs} {env env' : Env} (regs : env.regs = env'.regs)
    (same : S.graph.value env = S.graph.value env') : S.values env = S.values env' := by
  simp only [SymRegs.values, regs, same]

/-- Evaluation of a graph whose nodes read no LDS after the first interval and no final memory. -/
theorem settled_value {G : Graph} (wf : G.Wf) (settled : G.settledBy 0 G.size = true) {env env' : Env}
    (same : env.SameUntil 0 env') : G.value env = G.value env' := by
  funext id
  by_cases inside : id < G.size
  · exact Graph.value_settled same wf settled id inside
  · have none : G.get id = none := by
      by_contra other
      obtain ⟨node, found⟩ := Option.ne_none_iff_exists'.mp other
      exact inside (Graph.lt_size_of_get found)
    rw [Graph.value, Graph.value, none]

theorem loads_store_nothing : prologue.2.all (fun event => match event with
    | .access 0 (.sload ..) => true
    | _ => false) = true := by kernel_rfl

section

variable (facts : object.Facts) (lds : object.LdsHolds) (launched : Launched L before object.queries object.keys B input)
  (place : Placement L before object.share object.queries object.keys object.divide B) {start : Machine L.Group 4}
  (coherent : ∀ cache group byte value, ¬start.stale cache group byte value) (global : start.global = before)

include place coherent global

omit coherent in
theorem preloading_prepared (starts : ∀ g (i : Fin 4), L.WaveStarts abi .preloading 0 g i (start.wave g i)) :
    Prepared object L before ⟨start.global, start.lds, fun g i => (start.wave g i).regs⟩ := by
  refine ⟨global, fun g i => ready_of (fresh_of place (starts g i)) global fun k small => ?_⟩
  refine (starts g i).user (2 + k) _ ?_
  have words : abi.userWords L .preloading = halves (BitVec.ofNat 64 L.kernargBase) ++
      (List.range 14).map fun k => L.kernarg.read (4 * (0 + k)) := by
    simp [Abi.userWords, Abi.pointerWords, Abi.preloadWords, abi]
  rw [words, List.getElem?_append_right (by simp [halves])]
  simp [halves, small]

omit coherent in
theorem plain_prepared (starts : ∀ g (i : Fin 4), L.WaveStarts abi .plain 0 g i (start.wave g i)) :
    Prepared object L before ⟨start.global, start.lds, loaded start⟩ :=
  ⟨global, fun g i => ready_of (loaded_fresh (fresh_of place (starts g i))) global
    (loaded_args (global.symm ▸ place.kernarg) (fresh_of place (starts g i)))⟩

omit place coherent global in
/-- At launch a wave has nothing but its registers. -/
theorem wave_fresh {firmware : Firmware} {g : L.Group} {i : Fin 4}
    (starts : L.WaveStarts abi firmware 0 g i (start.wave g i)) :
    start.wave g i = { regs := (start.wave g i).regs, pc := (start.wave g i).pc } := by
  obtain ⟨-, status, vm, lgkm, flat⟩ := starts.fresh
  cases h : start.wave g i
  rw [h] at status vm lgkm flat
  cases status; cases vm; cases lgkm; cases flat
  rfl

/-- With preloaded arguments the main code starts at once. -/
theorem preloading_enters (starts : ∀ g (i : Fin 4), L.WaveStarts abi .preloading 0 g i (start.wave g i)) :
    ∃ launch : Launch L.Group 4, Prepared object L before launch ∧
      Entered (object.plan launch) (Decode.program object.entries) (object.spec.access ℝ L before) start launch
        64 known := by
  refine ⟨_, preloading_prepared place global starts, Entered.at_once coherent (fun g i => ?_)
    fun g i => (fresh_of place (starts g i)).exec⟩
  have pc : (start.wave g i).pc = 64 := (starts g i).fresh.1
  exact pc ▸ wave_fresh (starts g i)

include facts lds launched in
/-- Plain firmware leaves the arguments to the first instructions. -/
theorem plain_enters (starts : ∀ g (i : Fin 4), L.WaveStarts abi .plain 0 g i (start.wave g i)) :
    ∃ launch : Launch L.Group 4, Prepared object L before launch ∧
      Entered (object.plan launch) (Decode.program object.entries) (object.spec.access ℝ L before) start launch
        64 known := by
  have fresh (g : L.Group) (i : Fin 4) := fresh_of place (starts g i)
  have pc (g : L.Group) (i : Fin 4) : (start.wave g i).pc = 0 := (starts g i).fresh.1
  let launch : Launch L.Group 4 := ⟨start.global, start.lds, loaded start⟩
  have ready : Prepared object L before launch := plain_prepared place global starts
  refine ⟨launch, ready, rfl, rfl, coherent, fun g i => wave_fresh (starts g i),
    fun g i => (loaded_fresh (fresh g i)).exec, fun g i => ?_⟩
  · have same : (prologue.1.after (launchEnv (object.plan launch) start g i)) =
        { launchEnv (object.plan launch) start g i with regs := launch.regs g i } := by
      have values : prologue.1.regs.values (launchEnv (object.plan launch) start g i) = loaded start g i :=
        values_congr rfl (settled_value prologue_wf prologue_settled
          ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, fun k zero => by cases Nat.le_zero.mp zero; rfl⟩)
      simp only [SymPoint.after, values]
      rfl
    have safe : ∀ event ∈ prologue.2, event.Holds (object.plan launch) (object.spec.access ℝ L before) g i
        (launchEnv (object.plan launch) start g i) prologue.1.regs.graph := by
      intro event listed
      have ok := argument_safe (stores := object.stores launch) (access := object.spec.access ℝ L before)
        (g := g) (env := launchEnv (object.plan launch) start g i) prologue_wf (fresh g i).base
        (by
          have := place.legal.aligned
          change L.kernargBase % 8 = 0 at this
          omega)
        (fun byte inside => ⟨place.readKernarg byte inside, fun w =>
          kernarg_unwritten facts launched place ready (history := object.settled launch) inside w⟩)
        (List.all_eq_true.mp prologue_arguments event listed)
      have kind := List.all_eq_true.mp loads_store_nothing event listed
      split at kind
      · change Plan.OpValid _ _ g i (0 + 0) _
        refine Stores.opValid (oneGlobal facts launched place ready (history := object.settled launch)) (one_lds lds launched place ready) ok.1 ok.2 ?_ ?_ ?_
        · intro entry stored
          cases stored
        · intro entry stored
          cases stored
        · exact SymOp.denote_plain rfl
      · cases kind
    rw [pc g i]
    refine ⟨_, ?_, same ▸ Reaches.segment (head := { regs := .launch known, pc := 64 }) facts.code_of ⟨rfl, rfl, rfl⟩
      facts.entry rfl safe rfl ?_⟩
    · intro entry listed space
      obtain ⟨event, member, eq⟩ := List.mem_filterMap.mp listed
      have kind := List.all_eq_true.mp loads_store_nothing event member
      split at kind
      · cases Option.some.inj eq
        cases space <;> rfl
      · cases kind
    · rw [same]
      have values : prologue.1.regs.values (launchEnv (object.plan launch) start g i) = loaded start g i :=
        values_congr rfl (settled_value prologue_wf prologue_settled
          ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, fun k zero => by cases Nat.le_zero.mp zero; rfl⟩)
      rw [values]
      exact launch_describes known (loaded_fresh (fresh g i)).exec

end

/-- From every launch state, on both firmwares and in every interleaving, the kernel is free of faults and
races, ends in a bounded number of steps and changes only bytes of the outputs. The memory at the end is what
the symbolic run stores, and it meets the contract if the stored numbers are right. -/
theorem Object.runs {object : Object} (facts : object.Facts) (lds : object.LdsHolds) {firmware : Firmware} {L : Dispatch} {before : Memory} (pre : object.spec.pre ℝ L before)
    {waves : ℕ} (start : Machine L.Group waves) (starts : L.Starts abi firmware 0 before start) :
    ∃ after bound, start.Correct (Decode.program object.entries) (object.spec.access ℝ L before) after bound ∧
      object.spec.frame ℝ L before after ∧
      ∃ launch : Launch L.Group 4, Prepared object L before launch ∧
        after = landed (object.stores launch).global launch.global := by
  obtain ⟨B, input, holds⟩ := launch_of_pre pre
  have launched := AttnFwdShared.launched holds
  have place := placement pre holds
  obtain rfl : waves = 4 := by
    rw [starts.count, Dispatch.waves, place.groupSize]
    rfl
  have enters : ∃ launch : Launch L.Group 4, Prepared object L before launch ∧
      Entered (object.plan launch) (Decode.program object.entries) (object.spec.access ℝ L before) start launch
        64 known := by
    cases firmware
    · exact plain_enters facts lds launched place starts.coherent starts.global starts.wave
    · exact preloading_enters place starts.coherent starts.global starts.wave
  obtain ⟨launch, ready, enter⟩ := enters
  obtain ⟨bound, correct⟩ := grid_correct facts lds launched place ready enter
  exact ⟨_, bound, correct, frame_kept facts launched place ready (history := object.settled launch), launch, ready, rfl⟩

end AMDGPU.AITER.AttnFwdShared
