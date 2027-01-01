import AMDGPU.Symbolic.LoadedEntry
import AMDGPU.Symbolic.MetaTheory.Checked

/-! The main code starts in the same state on either firmware, if `prologueOk` accepts the code before it. -/

namespace AMDGPU.Symbolic.Checked

variable {Group : Type} {waves : Nat} {start : Machine Group waves}

/-- What the loads need of a launch: the segment is at `base`, may be read and is not written. -/
structure Segment (access : Access) (base bytes : Nat) (regs : Regs) : Prop where
  pointer : (pair (regs.sgpr 0) (regs.sgpr 1)).toNat = base
  aligned : base % 4 = 0
  readable : ∀ byte < bytes, access.readable (base + byte)

/-- Registers at the main entry, seen from those at the launch. -/
structure Loads (memory : Memory) (base preloaded : Nat) (before after : Regs) : Prop where
  arguments : ∀ k < preloaded, after.sgpr (2 + k) = memory.read (base + 4 * k)
  same : ∀ index, index = 0 ∨ index = 1 ∨ index = 2 + preloaded ∨ index = 3 + preloaded ∨
    index = 4 + preloaded ∨ index = execReg ∨ index = execReg + 1 → after.sgpr index = before.sgpr index
  items : after.vgpr 0 = before.vgpr 0

/-- The registers after the code before the main entry. -/
noncomputable def loadedRegs (last : SymPoint) (start : Machine Group waves) (g : Group) (i : Fin waves) : Regs :=
  last.regs.values (waveEnv start.global (start.wave g i).regs fun _ => start.lds g)

theorem prologue_some {target : AMDGPU.Target} {mode : Decode.Mode} {words : List Nat} {entry : Nat}
    {result : SymPoint × List Event} (h : prologue target mode words entry = some result) :
    ∃ entries, Decode.codeInMode target mode words = .ok entries ∧
      run (Code.ofEntries entries) [entry] (words.length + 1) [] { regs := .launch [], pc := 0 } = .ok result := by
  unfold prologue at h
  split at h
  · cases h
  · rename_i entries decoded
    split at h
    · cases h
    · rename_i found ran
      cases h
      exact ⟨entries, decoded, ran⟩

theorem values_same {S : SymRegs} {env env' : Env} (regs : env.regs = env'.regs)
    (same : S.graph.value env = S.graph.value env') : S.values env = S.values env' := by
  simp only [SymRegs.values, regs, same]

theorem settled_same {G : Graph} (wf : G.Wf) (settled : G.settledBy 0 G.size = true) {env env' : Env}
    (same : env.SameUntil 0 env') : G.value env = G.value env' := by
  funext id
  by_cases inside : id < G.size
  · exact Graph.value_settled same wf settled id inside
  · have none : G.get id = none := by
      by_contra other
      obtain ⟨node, found⟩ := Option.ne_none_iff_exists'.mp other
      exact inside (Graph.lt_size_of_get found)
    rw [Graph.value, Graph.value, none]

theorem const_is {G : Graph} (wf : G.Wf) {id value : Nat} (h : (G.const? id == some value) = true) (env : Env)
    (lane : Fin 64) : G.value env id lane = BitVec.ofNat 32 value := by
  have h := eq_of_beq h
  unfold Graph.const? at h
  split at h
  · rename_i found; cases h; rw [Graph.value_of_get env wf found]; rfl
  · cases h

section

variable {last : SymPoint} {events : List Event} {entry preloaded bytes base : Nat}

theorem loads_of (ok : loadsArguments entry preloaded bytes last events = true) {access : Access} {g : Group}
    {i : Fin waves} (segment : Segment access base bytes (start.wave g i).regs) :
    Loads start.global base preloaded (start.wave g i).regs (loadedRegs last start g i) := by
  unfold loadsArguments at ok
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, List.mem_cons, List.not_mem_nil, or_false,
    Option.isNone_iff_eq_none] at ok
  obtain ⟨⟨⟨⟨⟨⟨-, -⟩, ordered⟩, -⟩, -⟩, arguments⟩, keeps, item⟩ := ok
  have wf := wf_of_ordered ordered
  refine ⟨fun k small => ?_, fun index listed => ?_, ?_⟩
  · have here := arguments k small
    split at here
    · rename_i id found
      have here := eq_of_beq here
      unfold loadedFrom at here
      split at here
      · rename_i delta low high offset node
        cases checks : last.regs.graph.isSgpr 0 low && (last.regs.graph.isSgpr 1 high &&
          last.regs.graph.const? offset == some 0) with
        | false => rw [checks] at here; cases here
        | true =>
        rw [checks] at here
        cases here
        rw [Bool.and_eq_true, Bool.and_eq_true] at checks
        simp only [loadedRegs, SymRegs.values, found]
        rw [Graph.value_of_get _ wf node]
        change start.global.read ((pair (last.regs.graph.value _ low 0) (last.regs.graph.value _ high 0)).toNat +
          (last.regs.graph.value _ offset 0).toNat + 4 * k) = _
        rw [Graph.isSgpr_value _ wf checks.1, Graph.isSgpr_value _ wf checks.2.1, const_is wf checks.2.2]
        exact congrArg start.global.read (by
          change (pair ((start.wave g i).regs.sgpr 0) ((start.wave g i).regs.sgpr 1)).toNat + 0 + 4 * k = _
          rw [segment.pointer, Nat.add_zero])
      · cases here
    · cases here
  · have here := keeps index listed
    unfold keepsSgpr at here
    simp only [loadedRegs, SymRegs.values]
    split
    · rename_i id found
      rw [found] at here
      exact Graph.isSgpr_value _ wf here 0
    · rfl
  · simp only [loadedRegs, SymRegs.values, item]
    rfl

/-- **Without preloading** every wave reaches the main entry with the arguments in registers. -/
theorem loaded_enters {program : Program} {access : Access} {code : Code} (of : code.Of program) {steps : Nat}
    (ran : run code [entry] steps [] { regs := .launch [], pc := 0 } = .ok (last, events))
    (ok : loadsArguments entry preloaded bytes last events = true)
    (fresh : ∀ g i, start.wave g i = { regs := (start.wave g i).regs, pc := 0 })
    (segment : ∀ g i, Segment access base bytes (start.wave g i).regs)
    (exec : ∀ g i, ∀ entry ∈ fullExec, (start.wave g i).regs.sgpr entry.1 = entry.2)
    {P : Plan Group waves} {C : Cells Group waves} (global : P.globalStart = start.global) (lds : ∀ g, P.ldsAt g 0 = start.lds g)
    (free : ∀ g, ∀ byte < bytes, P.Free g 0 .global (base + byte) ∧
      P.target g 0 .global (base + byte) = P.view g 0 .global (base + byte)) :
    EnteredWith P C program access start ⟨start.global, start.lds, loadedRegs last start⟩ entry fullExec steps := by
  refine ⟨fun g i => by rw [fresh g i], fun g i => ?_⟩
  have loads := loads_of ok (segment g i)
  unfold loadsArguments at ok
  simp only [Bool.and_eq_true, List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨continues, zero⟩, ordered⟩, settled⟩, reads⟩, -⟩, -⟩ := ok
  have wf := wf_of_ordered ordered
  let env := launchEnv P start g i
  have matched : env.Matches P g := ⟨rfl, rfl, rfl⟩
  have first : ({ regs := .launch [], pc := 0 } : SymPoint).Describes env
      { regs := (start.wave g i).regs, pc := (start.wave g i).pc } :=
    ⟨launch_describes [] (by simp), by rw [fresh g i], rfl, .nil, .nil, by simp, rfl, by simp⟩
  have inside : ∀ event ∈ events, ∃ dst low high delta count, event = .access 0 (.sload dst low high delta count) ∧
      last.regs.graph.isSgpr 0 low = true ∧ last.regs.graph.isSgpr 1 high = true ∧ delta % 4 = 0 ∧
        delta + 4 * count ≤ bytes := by
    intro event member
    have here := reads event member
    unfold argumentLoad at here
    split at here
    · simp only [Bool.and_eq_true] at here
      exact ⟨_, _, _, _, _, rfl, here.1, here.2.1, Nat.eq_of_beq_eq_true here.2.2.1, Nat.ble_eq.mp here.2.2.2⟩
    · cases here
  have holds : ∀ event ∈ events, event.HoldsWith P C access g i env last.regs.graph := by
    intro event member
    obtain ⟨dst, low, high, delta, count, rfl, isLow, isHigh, multiple, below⟩ := inside event member
    left
    have each : ∀ entry ∈ ((SymOp.sload dst low high delta count).denote env last.regs.graph).reads,
        ∃ k < count, entry = (.global, base + (delta + 4 * k)) := by
      intro entry member
      simp only [SymOp.denote, Pending.reads, List.map_map, List.mem_map, List.mem_range] at member
      obtain ⟨k, small, rfl⟩ := member
      refine ⟨k, small, ?_⟩
      simp only [Function.comp, Graph.isSgpr_value env wf isLow, Graph.isSgpr_value env wf isHigh]
      change (Space.global, (pair ((start.wave g i).regs.sgpr 0) ((start.wave g i).regs.sgpr 1)).toNat + _) = _
      rw [(segment g i).pointer]
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, rfl⟩
    · intro entry member
      obtain ⟨k, small, rfl⟩ := each entry member
      have := (segment g i).aligned
      refine ⟨show (base + (delta + 4 * k)) % 4 = 0 by omega, fun n less => ?_⟩
      have less : n < 4 := less
      rw [Nat.add_assoc]
      exact (segment g i).readable _ (by omega)
    · intro entry member; cases member
    · intro entry member; cases member
    · intro entry member n less
      obtain ⟨k, small, rfl⟩ := each entry member
      have less : n < 4 := less
      dsimp only
      rw [Nat.add_assoc]
      exact free g _ (by omega)
    · intro space entry member; cases space <;> cases member
  obtain ⟨count, few, y, steps, final⟩ := run_sound_with (C := C) (i := i) of matched _ first rfl ran holds
  have value : last.regs.values env = loadedRegs last start g i := by
    refine values_same rfl (settled_same wf settled ⟨rfl, rfl, rfl, global, ⟨rfl, rfl⟩, fun k zero => ?_⟩)
    cases Nat.le_zero.mp zero
    exact lds g
  have known : ∀ entry ∈ fullExec, (loadedRegs last start g i).sgpr entry.1 = entry.2 := by
    intro entry listed
    have value := exec g i entry listed
    simp only [fullExec, List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl
    · exact (loads.same _ (by simp)).trans value
    · exact (loads.same _ (by simp)).trans value
  refine ⟨count, few, _, y, ?_, steps, ?_⟩
  · intro entry listed
    obtain ⟨event, member, eq⟩ := List.mem_filterMap.mp listed
    obtain ⟨dst, low, high, delta, count, rfl, -⟩ := inside event member
    cases Option.some.inj eq
    refine ⟨fun space => by cases space <;> rfl, fun read inside => ?_⟩
    simp only [SymOp.denote, Pending.reads, List.mem_map] at inside
    obtain ⟨_, -, rfl⟩ := inside
    simp
  · unfold Checked.start at continues
    simp only [SymPoint.continuesAt, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at continues
    obtain ⟨⟨⟨⟨⟨pc, interval⟩, finished⟩, stores⟩, vm⟩, lgkm⟩ := continues
    have zero := Nat.eq_of_beq_eq_true zero
    refine ⟨?_, final.pc.trans pc, ?_, final.vm.continues vm, final.lgkm.continues lgkm, final.vm_global,
      final.finished.trans finished, by simp⟩
    · rw [final.regs.eq_values, value]
      exact launch_describes (env := planEnv P _ g i) fullExec known
    · rw [final.interval, zero]; rfl

/-- **With preloading** every wave starts at the main entry. -/
theorem preloaded_enters {program : Program} {access : Access}
    (fresh : ∀ g i, start.wave g i = { regs := (start.wave g i).regs, pc := entry })
    (exec : ∀ g i, ∀ entry ∈ fullExec, (start.wave g i).regs.sgpr entry.1 = entry.2) {P : Plan Group waves} {C : Cells Group waves}
    (steps : Nat) :
    EnteredWith P C program access start ⟨start.global, start.lds, fun g i => (start.wave g i).regs⟩ entry fullExec
      steps :=
  ⟨fun g i => by rw [fresh g i], fun g i => ⟨0, Nat.zero_le _, [], _, by simp, .nil,
    ⟨launch_describes (env := planEnv P _ g i) fullExec (exec g i), by rw [fresh g i], rfl, .nil, .nil, by simp, rfl,
      by simp⟩⟩⟩

end

end AMDGPU.Symbolic.Checked
