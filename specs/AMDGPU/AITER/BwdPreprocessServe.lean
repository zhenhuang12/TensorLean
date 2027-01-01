import AMDGPU.AITER.BwdPreprocessEntry
import AMDGPU.Reconstruct.Outcome
import AMDGPU.Semantics.WaitStatesNear
import AMDGPU.Symbolic.MetaTheory.Rounds

/-!
From the checks of a code object to `Shared.Serves`. A code object with one barrier needs its words and the
evaluations that `Checks` lists. Everything about launches, interleavings, orders of the stores to LDS, the
frame and the result is proved here once.
-/

namespace AMDGPU.AITER.BwdPreprocess.Addresses

open Symbolic Symbolic.Checked Symbolic.Wide
open AMDGPU.Lowering (Firmware)
open _root_.AMDGPU.AITER.BwdPreprocess.Shared (Launch Reduces Serves)
open _root_.AMDGPU.AITER.BwdPreprocess.Select

namespace Shape

/-- The path from an entry ends the program. -/
def pathOk (program : Program) (length pc : Nat) : Bool :=
  decide ((executed program length pc).getLast? = some .endpgm)

/-- The instructions met from an entry are a path of the control flow graph. -/
theorem executed_path (program : Program) : ∀ fuel pc, Instr.Path program pc (executed program fuel pc)
  | 0, pc => .nil pc
  | fuel + 1, pc => by
    unfold executed
    cases fetch : program pc with
    | none => exact .nil pc
    | some fetched =>
      obtain ⟨instr, size⟩ := fetched
      have rest := executed_path program fuel
      cases instr <;> first
        | exact .last fetch
        | exact .step fetch (by simp [Instr.successors]) (rest _)

/-- The check of every program counter covers the wait states of every path. -/
theorem path_spaced {target : Target} {program : Program} {length : Nat}
    (outside : ∀ pc, length ≤ pc → program pc = none) (unspaced : Instr.unspaced target program length = [])
    {pc : Nat} {path : List Instr} (met : Instr.Path program pc path) : Instr.wellSpaced target path = true := by
  refine Instr.wellSpaced_of_spacedAt (fun pc => ?_) met
  by_cases inside : pc < length
  · have kept := List.filter_eq_nil_iff.mp unspaced pc (List.mem_range.mpr inside)
    simpa using kept
  · unfold Instr.spacedAt; rw [outside pc (Nat.le_of_not_lt inside)]

/-- Control flow of the decoded words from both entries, and the wait states of the whole code. -/
def codeOk (target : Target) (words : List Nat) : Bool :=
  match Decode.codeInMode target .standard words with
  | .error _ => false
  | .ok entries =>
    let code := Code.ofEntries entries
    let program : Program := fun pc => (code.get pc).join
    pathOk program words.length 0 && (pathOk program words.length 64 &&
      Instr.spacedNear target program entries.length)

/-- What is evaluated for every code object, however it reduces. `last` and `events` are its symbolic run. -/
structure Common (s : Shape) (target : Target) (words descriptor : List Nat) (kernargs : List (Nat × Nat))
    (kernargBytes shared : Nat) (last : SymPoint) (events : List Event) (trees : Nat → DotTree) : Prop where
  abi : launchAbi descriptor shared = .ok (s.abi kernargBytes shared)
  arguments : ∃ hidden, kernargs = s.kernargs ++ hidden
  code : codeOk target words = true
  prologue : prologueOk target .standard words 64 s.preloaded kernargBytes = true
  preloads : 0 < s.preloaded
  finished : last.finished = true
  timely : ∃ bounds, timely last.regs.graph bounds events = true
  addresses : s.Covered target words last events
  scalar : events.all (s.scalarOk last.regs.graph kernargBytes) = true
  tree : ∀ m, Reduces (trees m)

/-- What is evaluated for a code object with one barrier. `tree` is the order of its reduction and `rows` names
the row of each word of LDS. -/
structure Checks (s : Shape) (target : Target) (words descriptor : List Nat) (kernargs : List (Nat × Nat))
    (kernargBytes shared share : Nat) (last : SymPoint) (events : List Event) (tree : DotTree)
    (rows : List Nat) : Prop where
  abi : launchAbi descriptor shared = .ok (s.abi kernargBytes shared)
  arguments : ∃ hidden, kernargs = s.kernargs ++ hidden
  code : codeOk target words = true
  prologue : prologueOk target .standard words 64 s.preloaded kernargBytes = true
  preloads : 0 < s.preloaded
  lds : checkWords target .standard { waves := s.waves, bytes := shared, share } words = true
  addresses : s.Covered target words last events
  scalar : events.all (s.scalarOk last.regs.graph kernargBytes) = true
  reduces : ∀ wave < s.waves, s.waveReduces last.regs.graph target shared tree rows events wave = true
  tree : Reduces tree

variable {s : Shape} {l : Launch} {g : Ids}

theorem afterH_lt : s.afterH < 100 := afterH_small.1

def idsOf {grid : Grid} (g : grid.Group) : Ids := ⟨g.1, g.2.1, g.2.2⟩

section Waves

variable {grid : Grid} {kernargs : List (Nat × Nat)} {kernargBytes shared : Nat}
  {start : Machine grid.Group s.waves} {launch : Symbolic.Launch grid.Group s.waves} {last : SymPoint}
  {target : Target} {words : List Nat} {events : List Event} {tree : DotTree} {trees : Nat → DotTree} {rows : List Nat}
  {joint : Shares} {places : Places}

/-- What holds of every wave of a prepared launch, whatever LDS holds. -/
structure Placed (s : Shape) (l : Launch) (kernargs : List (Nat × Nat)) (kernargBytes : Nat)
    (target : Target) (words : List Nat) (launch : Symbolic.Launch grid.Group s.waves) (last : SymPoint)
    (events : List Event) : Prop where
  pre : l.Pre kernargs kernargBytes
  headDim : s.headDim = l.call.headDim
  small : s.preloaded ≤ 16
  global : launch.global = l.memory
  seen : ∀ g : grid.Group, Seen s l (idsOf g)
  entry : ∀ (g : grid.Group) (i : Fin s.waves) (env : Env), env.regs = launch.regs g i → env.global = l.memory →
    s.AtEntry l (idsOf g) env i
  wf : last.regs.graph.Wf
  timely : ∃ bounds, timely last.regs.graph bounds events = true
  scalar : ∀ event ∈ events, s.scalarOk last.regs.graph kernargBytes event = true
  covered : s.Covered target words last events

/-- The same with the use of LDS. -/
structure Known (s : Shape) (l : Launch) (kernargs : List (Nat × Nat)) (kernargBytes shared : Nat)
    (target : Target) (words : List Nat) (joint : Shares) (places : Places)
    (launch : Symbolic.Launch grid.Group s.waves) (last : SymPoint) (events : List Event) : Prop
    extends Placed s l kernargs kernargBytes target words launch last events where
  histories : LdsHistories joint places last.regs.graph events launch (l.access kernargBytes shared)

theorem Placed.items (placed : Placed s l kernargs kernargBytes target words launch last events) (g : grid.Group)
    (i : Fin s.waves) (lane : Fin 64) : ((launch.regs g i).vgpr 0)[lane] = BitVec.ofNat 32 (64 * i.val + lane) :=
  (placed.entry g i ⟨launch.regs g i, fun _ => 0, fun _ _ => 0, l.memory, l.memory, fun _ => l.memory, 0⟩ rfl
    rfl).items lane

theorem Placed.atEntry (placed : Placed s l kernargs kernargBytes target words launch last events) (g : grid.Group)
    (i : Fin s.waves) (lds : Nat → Memory) : s.AtEntry l (idsOf g) (historyEnv launch g i lds) i :=
  placed.entry g i _ rfl placed.global

/-- What the reduction says of the words of LDS. `rows` names the row of each word when interval `final` begins. -/
structure Sums (s : Shape) (l : Launch) (target : Target) (trees : Nat → DotTree) (rows : List Nat) (bytes final : Nat)
    (joint : Shares) (launch : Symbolic.Launch grid.Group s.waves) (G : Graph) (events : List Event) :
    Prop where
  /-- Waves that store to one word store one number. -/
  same : ∀ (c : History launch G events) g interval address, joint interval address →
    ∀ i, ∀ a ∈ historyStores launch G events g (c.1 g) interval i, a.address = address →
    ∀ j, ∀ b ∈ historyStores launch G events g (c.1 g) interval j, b.address = address →
      F32.SameNumber a.value b.value
  reduced : ∀ (g : grid.Group) (lds : Nat → Memory), Lands launch G events g lds → ∀ word < bytes / 4,
    Active s l (idsOf g) (rows.getD word s.preBlock) →
      F32.decode ((lds final).read (4 * word)) = F32.decode ((trees (rows.getD word s.preBlock)).eval target
        (l.element (l.outAddress (rowOf (s := s) (g := idsOf g) (rows.getD word s.preBlock))))
        (l.element (l.dOutAddress (rowOf (s := s) (g := idsOf g) (rows.getD word s.preBlock)))))

variable (known : Known s l kernargs kernargBytes shared target words joint places launch last events)
include known

theorem Known.atEntry (g : grid.Group) (i : Fin s.waves) (lds : Nat → Memory) :
    s.AtEntry l (idsOf g) (historyEnv launch g i lds) i := known.toPlaced.atEntry g i lds

/-- The accesses of the waves of a workgroup. -/
theorem Known.accesses (g : grid.Group) (lds : Nat → Memory) : ∃ env : Nat → Env,
    (∀ i : Fin s.waves, env i = historyEnv launch g i lds) ∧ s.Accesses l (idsOf g) last.regs.graph events env := by
  classical
  let env (wave : Nat) : Env := if h : wave < s.waves then historyEnv launch g ⟨wave, h⟩ lds else
    ⟨⟨fun _ => 0, fun _ => Vector.replicate 64 0, false⟩, fun _ => 0, fun _ _ => 0, l.memory, l.memory,
      fun _ => l.memory, 0⟩
  have same (i : Fin s.waves) : env i = historyEnv launch g i lds := dite_eq_left i.isLt
  exact ⟨env, same, known.covered.sound (fun wave less => same ⟨wave, less⟩ ▸ known.atEntry g ⟨wave, less⟩ lds)
    (known.seen g).rows (known.seen g).after⟩

theorem Known.eventOk (g : grid.Group) (i : Fin s.waves) (lds : Nat → Memory) {event : Event}
    (member : event ∈ events) : s.EventOk l (idsOf g) last.regs.graph (historyEnv launch g i lds)
      (last.regs.graph.wides (s.uniform last.regs.graph i)) event := by
  obtain ⟨env, same, accesses⟩ := known.accesses g lds
  exact same i ▸ accesses.each i i.isLt event member

/-- A global store of a wave comes from a lane with the place of an active row. -/
theorem Known.stored {lds : grid.Group → Nat → Memory} {w : grid.Group × Fin s.waves} {entry : Symbolic.Stored}
    (member : entry ∈ historyGlobal launch last.regs.graph events lds w) :
    ∃ (n : Nat) (event : Event) (store : Load) (lane : Fin 64) (m : Nat) (data : Id), events[n]? = some event ∧ store? event = some store ∧
      (∃ (interval : Nat) (low high : Id), event = .access interval (.store low high
        (.buffer store.low store.high store.offset store.records) [(0, data)])) ∧
      s.storePlace last.regs.graph (last.regs.graph.wides (s.uniform last.regs.graph w.2)) store lane = some m ∧
      m < s.preBlock ∧ Active s l (idsOf w.1) m ∧
      entry = ⟨l.deltaAddress (rowOf (s := s) (g := idsOf w.1) m), 4,
        last.regs.graph.value (historyEnv launch w.1 w.2 (lds w.1)) data lane⟩ := by
  obtain ⟨bounds, time⟩ := known.timely
  obtain ⟨pending, listed, stored⟩ := List.mem_flatMap.mp member
  obtain ⟨interval, op, inEvents, rfl⟩ := (mem_operations time).mp listed
  have ok := known.eventOk w.1 w.2 (lds w.1) inEvents
  obtain ⟨n, found⟩ := List.mem_iff_getElem?.mp inEvents
  have plain := (timely_access time inEvents).1
  change entry ∈ entriesOf (op.denote (historyEnv launch w.1 w.2 (lds w.1)) last.regs.graph) .global at stored
  have none : ∀ op : SymOp, (∀ G env, (op.denote env G).stores .global = []) →
      entry ∉ entriesOf (op.denote (historyEnv launch w.1 w.2 (lds w.1)) last.regs.graph) .global := by
    intro op empty inside
    unfold entriesOf at inside
    rw [empty] at inside
    cases inside
  cases op with
  | store low high address data words =>
    cases address with
    | buffer low' high' offset records' =>
      have single : ∃ word, data = [(0, word)] ∧ words = 1 := by
        unfold EventOk at ok
        rcases data with _ | ⟨⟨_ | n, word⟩, _ | ⟨b, rest⟩⟩ <;> rcases words with _ | _ | words <;>
          first | exact ⟨_, rfl, rfl⟩ | exact ok.elim
      obtain ⟨word, rfl, rfl⟩ := single
      obtain ⟨lane, m, there, inside, active, same⟩ := store_entry (known.seen w.1)
        (store := ⟨low', high', offset, records', [0], 4⟩) rfl rfl ok stored
      exact ⟨n, _, _, lane, m, word, found, rfl, ⟨interval, low, high, rfl⟩, there, inside, active, same⟩
    | lds => exact absurd stored (none _ fun _ _ => rfl)
    | global =>
      unfold EventOk at ok
      rcases data with _ | ⟨⟨_ | n, word⟩, _ | ⟨b, rest⟩⟩ <;> exact ok.elim
  | rmw => cases plain
  | nstore => exact ok.elim
  | _ => exact absurd stored (none _ fun _ _ => rfl)

theorem Known.stored_written {lds : grid.Group → Nat → Memory} {w : grid.Group × Fin s.waves}
    {entry : Symbolic.Stored} (member : entry ∈ historyGlobal launch last.regs.graph events lds w) {byte : Nat}
    (covers : Symbolic.At entry byte) : l.Written byte := by
  obtain ⟨_, _, _, lane, m, _, -, -, -, -, inside, active, rfl⟩ := known.stored member
  exact ⟨_, ((known.seen w.1).active m inside).mp active, covers⟩

omit known in
/-- Rows of different workgroups or places are different. -/
theorem rowOf_same {g h : grid.Group} {m n : Nat} (first : m < s.preBlock) (second : n < s.preBlock)
    (same : rowOf (s := s) (g := idsOf g) m = rowOf (s := s) (g := idsOf h) n) : g = h ∧ m = n := by
  unfold rowOf idsOf at same
  simp only [Shared.Launch.Row.mk.injEq] at same
  obtain ⟨batch, head, query⟩ := same
  have query' : ((g.1.val : Int) * s.preBlock + m) = h.1.val * s.preBlock + n := by exact_mod_cast query
  obtain ⟨x, same⟩ := digits_same (L := s.preBlock) (by omega) (by omega) query'
  exact ⟨Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext batch) (Fin.ext head)), by omega⟩

/-- **Every entry of `Delta` has one writer.** -/
theorem Known.oneGlobal (lds : grid.Group → Nat → Memory) :
    OneWriter (historyGlobal launch last.regs.graph events lds) := by
  intro w w' a memberA b memberB byte coversA coversB
  obtain ⟨n, event, store, lane, m, data, found, isStore, ⟨interval, low, high, shape⟩, there, inside, active, rfl⟩ :=
    known.stored memberA
  obtain ⟨n', event', store', lane', m', data', found', isStore', ⟨interval', low', high', shape'⟩, there',
    inside', active', rfl⟩ := known.stored memberB
  have rows := delta_apart known.pre (((known.seen w.1).active m inside).mp active)
    (((known.seen w'.1).active m' inside').mp active') coversA coversB
  obtain ⟨g, i⟩ := w
  obtain ⟨h, j⟩ := w'
  obtain ⟨sameGroup, rfl⟩ := rowOf_same inside inside' rows
  dsimp only at sameGroup
  subst sameGroup
  obtain ⟨env, -, accesses⟩ := known.accesses g (lds g)
  obtain ⟨_, -, only⟩ := accesses.stored m inside
  have one := only (i.val, n, lane) ⟨i.isLt, event, found, store, isStore, there⟩
  have two := only (j.val, n', lane') ⟨j.isLt, event', found', store', isStore', there'⟩
  have same := one.trans two.symm
  simp only [Prod.mk.injEq] at same
  obtain ⟨wave, rfl, rfl⟩ := same
  obtain rfl := Fin.ext wave
  rw [found] at found'
  cases found'
  rw [isStore] at isStore'
  cases isStore'
  rw [shape] at shape'
  cases shape'
  exact ⟨rfl, rfl⟩

/-- **No fault and no race**, in every history of LDS. -/
theorem Known.mixed {bytes final : Nat}
    (sums : Sums s l target trees rows bytes final joint launch last.regs.graph events) :
    MixedFacts joint launch (l.access kernargBytes shared) last.regs.graph events where
  words := known.histories.words
  owner := known.histories.owner
  listed := known.histories.listed
  covered := known.histories.covered
  whole := known.histories.whole
  positive := known.histories.positive
  accesses := known.histories.accesses
  same := sums.same
  once := known.histories.once
  oneGlobal c := known.oneGlobal c.1
  safe c g i event member := by
    cases global : isGlobal event with
    | false => exact known.histories.safe c.1 g i event member global
    | true =>
      exact global_safe (known.seen g) known.pre known.headDim known.wf known.small (known.atEntry g i (c.1 g))
        (fun w entry listed byte covers => known.stored_written listed covers) (known.eventOk g i (c.1 g) member)
        (known.scalar event member) global
  waited g i _ _ _ _ member := (known.eventOk g i (fun _ => launch.lds g) member).elim

/-- **Result.** `Delta` holds the reduced sums, and every other byte has its first value. -/
theorem Known.result {bytes final : Nat}
    (sums : Sums s l target trees rows bytes final joint launch last.regs.graph events)
    (deltas : ∀ wave < s.waves, events.all (s.deltaOk last.regs.graph
      (last.regs.graph.wides (s.uniform last.regs.graph wave)) bytes rows places wave final) = true)
    (gridOf : ∀ t, l.Active t → ∃ (g : grid.Group) (m : Nat), m < s.preBlock ∧ t = rowOf (s := s) (g := idsOf g) m)
    (c : History launch last.regs.graph events) :
    l.IsResult target (fun query => trees (query % s.preBlock)) (landed (historyGlobal launch last.regs.graph events c.1) launch.global) := by
  refine ⟨fun t on => ?_, fun byte unwritten => ?_⟩
  swap
  · rw [landed_frame _ fun w entry member covers => unwritten (known.stored_written member covers), known.global]
  obtain ⟨g, m, inside, rfl⟩ := gridOf t on
  have active := ((known.seen g).active m inside).mpr on
  obtain ⟨env, same, accesses⟩ := known.accesses g (c.1 g)
  obtain ⟨⟨wave, n, lane⟩, ⟨less, event, found, store, isStore, there⟩, -⟩ := accesses.stored m inside
  let i : Fin s.waves := ⟨wave, less⟩
  have member := List.mem_iff_getElem?.mpr ⟨n, found⟩
  have ok := known.eventOk g i (c.1 g) member
  obtain ⟨interval, low, high, data, rfl, -⟩ : ∃ interval low high data, event = .access interval (.store low high
      (.buffer store.low store.high store.offset store.records) [(0, data)]) ∧ True := by
    unfold store? at isStore
    split at isStore
    · cases isStore; exact ⟨_, _, _, _, rfl, trivial⟩
    · cases isStore
  have stored := entry_stored (known.seen g) known.wf (known.scalar _ member) isStore ok there inside active
  have listed : (⟨l.deltaAddress (rowOf (s := s) (g := idsOf g) m), 4,
      last.regs.graph.value (historyEnv launch g i (c.1 g)) data lane⟩ : Symbolic.Stored) ∈
        historyGlobal launch last.regs.graph events c.1 (g, i) := by
    obtain ⟨bounds, time⟩ := known.timely
    exact List.mem_flatMap.mpr ⟨_, (mem_operations time).mpr ⟨interval, _, member, rfl⟩, stored⟩
  have final : (landed (historyGlobal launch last.regs.graph events c.1) launch.global).read
      (l.deltaAddress (rowOf (s := s) (g := idsOf g) m)) =
        last.regs.graph.value (historyEnv launch g i (c.1 g)) data lane :=
    Common.read_of_bytes fun k small => by
      rw [landed_written (known.oneGlobal c.1) _ listed ⟨Nat.le_add_right _ _, Nat.add_lt_add_left small _⟩]
      unfold byteOf
      rw [Nat.add_sub_cancel_left]
  rw [final]
  have position : (rowOf (s := s) (g := idsOf g) m).query % s.preBlock = m := by
    unfold rowOf
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt inside]
  dsimp only
  rw [position]
  -- The stored word is loaded from the LDS word of the row.
  have delta := List.all_eq_true.mp (deltas wave less) _ member
  unfold storePlace at there
  obtain ⟨masked, form, there⟩ := Option.bind_eq_some_iff.mp there
  obtain ⟨m', placed, there⟩ := Option.bind_eq_some_iff.mp there
  unfold lanePlace at there
  split at there
  · cases there
  rename_i holds
  cases there
  unfold deltaOk at delta
  dsimp only at form delta
  rw [form, Option.bind_some, placed, Option.map_some] at delta
  split at delta
  swap
  · cases delta
  rename_i pair word
  cases pair
  cases word
  split at delta
  · rename_i at_' distance address node
    rw [Bool.and_eq_true] at delta
    obtain ⟨now, delta⟩ := delta
    obtain rfl := Nat.eq_of_beq_eq_true now
    have delta := List.all_eq_true.mp delta lane.val (List.mem_range.mpr lane.isLt)
    rw [force_eq] at delta
    have off : (Lanes.lane masked.guard.on lane).beq 0 = false := by
      by_contra h
      exact holds (Nat.eq_of_beq_eq_true (by simpa using h))
    rw [off, Bool.cond_false] at delta
    split at delta
    · rename_i start at_
      rw [force_eq, Bool.and_eq_true, Bool.and_eq_true] at delta
      obtain ⟨aligned, below, row⟩ := delta
      have aligned := Nat.eq_of_beq_eq_true aligned
      have below := Nat.ble_eq.mp below
      have row := Nat.eq_of_beq_eq_true row
      have value : last.regs.graph.value (historyEnv launch g i (c.1 g)) data lane =
          ((c.1 g) at_').read (4 * ((start + distance) / 4)) := by
        rw [Graph.value_of_get _ known.wf node]
        change ((c.1 g) (0 + at_')).read ((last.regs.graph.value _ address lane).toNat + distance) = _
        rw [known.histories.hold g (c.1 g) i lane address start at_]
        rw [Nat.zero_add]
        exact congrArg ((c.1 g) at_').read (by omega)
      rw [value]
      refine Common.sameNumber_of_decode ?_
      have reduced := sums.reduced g (c.1 g) (c.2 g) ((start + distance) / 4) (by omega)
        (by rw [row]; exact active)
      rw [row] at reduced
      exact reduced
    · cases delta
  · cases delta

omit known in
theorem Placed.elements (placed : Placed s l kernargs kernargBytes target words launch last events) (base : Nat) :
    s.elementAt l base = l.element base := by
  funext d; unfold elementAt Shared.Launch.element; rw [placed.headDim]

omit known in
/-- One barrier: every word is one whole reduction of its row, and one wave stores it. -/
theorem Placed.sums {share : Nat} (placed : Placed s l kernargs kernargBytes target words launch last events)
    (histories : HistoryFacts { waves := s.waves, bytes := shared, share } last.regs.graph events launch
      (l.access kernargBytes shared))
    (reduces : ∀ wave < s.waves, s.waveReduces last.regs.graph target shared tree rows events wave = true) :
    Sums s l target (fun _ => tree) rows shared 1 ⟨fun _ _ => False, fun _ => 1⟩ launch last.regs.graph events := by
  refine ⟨fun _ _ _ _ joint => joint.elim, fun g lds lands word small active => ?_⟩
  obtain ⟨i, lane, store, inStores, stored, inStore, start, place, sum, read⟩ :=
    histories.read g lds lands word small
  have here := reduces i i.isLt
  unfold waveReduces at here
  rw [Bool.and_eq_true] at here
  have entry := placed.atEntry g i lds
  obtain ⟨start', place', inside, holds⟩ := treesOk_sound placed.wf placed.small entry (placed.seen g).rows
    (wides_known placed.wf (uniform_holds placed.wf placed.small entry)) here.1 inStores inStore lane
  have same := place.symm.trans place'
  cases same
  rw [sum, Nat.mul_div_cancel_left _ (by omega)] at inside holds
  obtain ⟨_, out⟩ := (placed.seen g).out _ inside active
  obtain ⟨_, dOut⟩ := (placed.seen g).dOut _ inside active
  rw [read, holds active _ _ _ _ out dOut, placed.elements, placed.elements]

end Waves

/-! ### The code object -/

theorem code_program (entries : List (Option (Instr × Nat))) :
    (fun pc => ((Code.ofEntries entries).get pc).join) = Decode.program entries := by
  funext pc
  rw [Code.get_entries]
  rfl

/-- The row of a launch belongs to a workgroup. -/
theorem group_of {kernargs : List (Nat × Nat)} {kernargBytes : Nat} (pre : l.Pre kernargs kernargBytes)
    (positive : 0 < s.preBlock) {t : Launch.Row} (active : l.Active t) :
    ∃ (g : (l.grid s.preBlock).Group) (m : Nat), m < s.preBlock ∧ t = rowOf (s := s) (g := idsOf g) m := by
  obtain ⟨batch, head, query⟩ := active
  have long := (length_fits pre batch).2.1
  refine ⟨⟨⟨t.query / s.preBlock, ?_⟩, ⟨t.batch, batch⟩, ⟨t.head, head⟩⟩, t.query % s.preBlock, Nat.mod_lt _ positive, ?_⟩
  · change t.query / s.preBlock < (l.call.longest + s.preBlock - 1) / s.preBlock
    rw [Nat.div_lt_iff_lt_mul positive]
    have := Nat.div_add_mod (l.call.longest + s.preBlock - 1) s.preBlock
    have := Nat.mod_lt (l.call.longest + s.preBlock - 1) positive
    rw [Nat.mul_comm]
    omega
  · obtain ⟨b, h, q⟩ := t
    simp only [rowOf, idsOf, Shared.Launch.Row.mk.injEq, true_and]
    rw [Nat.mul_comm]
    exact (Nat.div_add_mod q s.preBlock).symm

/-- **A code object whose reduction is known serves the calls of its variant.** -/
theorem Common.serves {variant : Variant} {config : Config} {preloaded wide : Nat} {target : Target}
    {words descriptor : List Nat} {kernargs : List (Nat × Nat)} {kernargBytes shared bytes final : Nat}
    {last : SymPoint} {events : List Event} {trees : Nat → DotTree} {rows : List Nat} {joint : Shares}
    {places : Places} (listed : config ∈ allConfigs target)
    (checks : (of variant config preloaded wide).Common target words descriptor kernargs kernargBytes shared last events trees)
    (sums : ∀ {grid : Grid} {l : Launch} {launch : Symbolic.Launch grid.Group (of variant config preloaded wide).waves},
      Placed (of variant config preloaded wide) l kernargs kernargBytes target words launch last events →
        LdsHistories joint places last.regs.graph events launch (l.access kernargBytes shared) ∧
          Sums (of variant config preloaded wide) l target trees rows bytes final joint launch last.regs.graph events)
    (deltas : ∀ wave < config.numWarps, events.all ((of variant config preloaded wide).deltaOk last.regs.graph
      (last.regs.graph.wides ((of variant config preloaded wide).uniform last.regs.graph wave)) bytes rows places wave
        final) = true) :
    Serves Launch.Within2GB variant config target words descriptor kernargs config.numWarps shared := by
  have block : 0 < config.preBlock := by
    cases target <;> simp only [allConfigs, List.mem_cons, List.not_mem_nil, or_false] at listed <;>
      rcases listed with rfl | rfl | rfl | rfl <;> decide
  obtain ⟨entries, decoded, ran⟩ := trace_some checks.addresses.traced
  have wf := wf_of_ordered checks.addresses.ordered
  have code := checks.code
  unfold codeOk at code
  rw [decoded] at code
  dsimp only at code
  rw [code_program, Bool.and_eq_true, Bool.and_eq_true] at code
  obtain ⟨plain, preloading, near⟩ := code
  refine ⟨rfl, entries, _, fun query => trees (query % config.preBlock), decoded, checks.abi, fun _ => checks.tree _, fun firmware => ?_⟩
  have outside : ∀ pc, entries.length ≤ pc → Decode.program entries pc = none :=
    fun _ out => by simp [Decode.program, List.getElem?_eq_none out]
  have unspaced := Instr.unspaced_of_near outside near
  have path : pathOk (Decode.program entries) words.length
      (((of variant config preloaded wide).abi kernargBytes shared).firstPc 0 firmware) = true := by
    cases firmware with
    | plain => exact plain
    | preloading =>
      have pc : ((of variant config preloaded wide).abi kernargBytes shared).firstPc 0 .preloading = 64 := by
        unfold Lowering.Abi.firstPc
        exact ite_eq_right (Nat.pos_iff_ne_zero.mp checks.preloads)
      rw [pc]; exact preloading
  unfold pathOk at path
  rw [decide_eq_true_eq] at path
  refine ⟨path, path_spaced outside unspaced (executed_path ..), fun l start selects pre limit global starts => ?_⟩
  obtain ⟨hidden, arguments⟩ := checks.arguments
  have seen (g : (l.grid config.preBlock).Group) : Seen (of variant config preloaded wide) l (idsOf g) :=
    seen_of_pre pre limit selects listed arguments g.1.isLt g.2.1.isLt g.2.2.isLt
  obtain ⟨launch, prepared, enters⟩ := prepared (s := of variant config preloaded wide) decoded checks.preloads
    checks.prologue pre seen global starts
  have placed : Placed (of variant config preloaded wide) l kernargs kernargBytes target words launch last events := {
    pre
    headDim := (flags_of selects pre.domain.grid.2).headDim
    small := Nat.le_of_ble_eq_true checks.addresses.preloaded
    global := prepared.global.trans global
    seen
    entry := prepared.entry
    wf
    timely := checks.timely
    scalar := List.all_eq_true.mp checks.scalar
    covered := checks.addresses }
  obtain ⟨histories, sums⟩ := sums placed
  have known : Known (of variant config preloaded wide) l kernargs kernargBytes shared target words joint places launch
      last events := { placed with histories }
  obtain ⟨bounds, time⟩ := checks.timely
  obtain ⟨path, short, family⟩ := mixed_choices (limit := words.length + 1) (Code.of_entries entries) ran
    checks.finished wf time (known.mixed sums) prepared.global.symm prepared.lds.symm starts.coherent fun c =>
      enters (historyPlan launch last.regs.graph events joint c.1)
        (historyCells launch last.regs.graph events joint c.1) prepared.global
        (fun g => (c.2 g).start.trans (congrFun prepared.lds g)) fun g byte readable => by
          have free : ∀ w, ∀ entry ∈ historyGlobal launch last.regs.graph events c.1 w, ¬Symbolic.At entry byte :=
            fun w entry inside covers => read_apart pre readable (known.stored_written inside covers)
          exact ⟨writer_free free, landed_frame _ free⟩
  have some : Nonempty (History launch last.regs.graph events) := history_nonempty wf time known.histories.words
  exact @Machine.meets_plans_expected _ _ _ _ some _ _ _ _ _ _ _ _ _ _ _ _
    outside unspaced
    short family (fun _ _ => rfl) (fun _ _ _ _ _ there => by obtain ⟨-, rfl⟩ := joint_iff.mp there; rfl) fun c => known.result sums deltas
      (fun t on => group_of (s := of variant config preloaded wide) pre block on) c

/-- **One barrier.** -/
theorem Checks.serves {variant : Variant} {config : Config} {preloaded wide : Nat} {target : Target}
    {words descriptor : List Nat} {kernargs : List (Nat × Nat)} {kernargBytes shared share : Nat}
    {last : SymPoint} {events : List Event} {tree : DotTree} {rows : List Nat} (listed : config ∈ allConfigs target)
    (checks : (of variant config preloaded wide).Checks target words descriptor kernargs kernargBytes shared share
      last events tree rows) :
    Serves Launch.Within2GB variant config target words descriptor kernargs config.numWarps shared := by
  obtain ⟨entries, last', events', facts⟩ := checkWords_sound checks.lds
  obtain ⟨entries', decoded', ran'⟩ := trace_some checks.addresses.traced
  have sameEntries := facts.decoded.symm.trans decoded'
  cases sameEntries
  have sameRun := facts.ran.symm.trans ran'
  cases sameRun
  have common : (of variant config preloaded wide).Common target words descriptor kernargs kernargBytes shared last events
      (fun _ => tree) := { checks with finished := facts.finished, timely := facts.timely, tree := fun _ => checks.tree }
  refine common.serves (bytes := shared) (final := 1) (rows := rows) (joint := ⟨fun _ _ => False, fun _ => 1⟩)
    (places := Checked.places last.regs.graph config.numWarps events) listed (fun {_ l launch} placed => ?_)
    fun wave less => ?_
  · have histories := facts.histories launch (l.access kernargBytes shared) rfl placed.items
    exact ⟨histories.ldsHistories, placed.sums histories checks.reduces⟩
  · have here := checks.reduces wave less
    unfold waveReduces at here
    exact (Bool.and_eq_true_iff.mp here).2

/-- A code object that serves every variant and config of its shape. -/
structure Accepted (s : Shape) (target : Target) (words descriptor : List Nat) (kernargs : List (Nat × Nat))
    (kernargBytes shared : Nat) : Prop where
  abi : launchAbi descriptor shared = .ok (s.abi kernargBytes shared)
  serves : ∀ {variant : Variant} {config : Config}, config ∈ allConfigs target → of variant config s.preloaded s.wide = s →
    Serves Launch.Within2GB variant config target words descriptor kernargs config.numWarps shared

theorem Checks.accepted {target : Target} {words descriptor : List Nat} {kernargs : List (Nat × Nat)}
    {kernargBytes shared share : Nat} {last : SymPoint} {events : List Event} {tree : DotTree} {rows : List Nat}
    (checks : s.Checks target words descriptor kernargs kernargBytes shared share last events tree rows) :
    s.Accepted target words descriptor kernargs kernargBytes shared :=
  ⟨checks.abi, fun {variant config} listed same => by
    rw [← same] at checks
    exact checks.serves listed⟩

end Shape

end AMDGPU.AITER.BwdPreprocess.Addresses
