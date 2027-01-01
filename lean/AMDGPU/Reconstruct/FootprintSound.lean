import AMDGPU.Reconstruct.FootprintDepends
import AMDGPU.Symbolic.MetaTheory.GridSoundVal

/-! The check of LDS accesses is sound. The plan is built interval by interval, since what a wave
stores in one interval may depend on what it loaded from LDS in the intervals before. -/

namespace AMDGPU.Footprint

open Symbolic Lanes

/-! ### What the check says about one wave -/

section Wave

variable {log : Log (Option Nat)} {env : Env} {G : Graph}

/-- The accesses of LDS that `gather` found are those of the operations in the interval. -/
theorem gather_spec (correct : Correct log env G) (start : env.start = 0) {interval : Nat} :
    ∀ {events : List Event} {touched : Touched}, Bounded G events →
      gather log interval events = some touched →
      (((operations env G events).filter fun entry => entry.1 == interval).flatMap fun entry =>
        (entriesOf entry.2 .lds).map range) = touched.writes ∧
      (∀ op, .access interval op ∈ events → (∀ entry ∈ (op.denote env G).reads, entry.1 = .lds →
        (entry.2, (op.denote env G).size) ∈ touched.reads) ∧
        ∃ own, touched? log op = some own)
  | [], _, _, found => by cases found; simp [operations]
  | event :: rest, touched, bounded, found => by
    have mine := bounded event (List.mem_cons_self ..)
    have others : Bounded G rest := fun event member => bounded event
        (List.mem_cons_of_mem _ member)
    have global {op : SymOp} (h : op.isGlobal = true) : entriesOf (op.denote env G) .lds = [] :=
      List.map_eq_nil_iff.mp (isGlobal_touches h).writes
    rw [operations_eq]
    cases event with
    | check | decided | unwaited =>
      obtain ⟨writes, reads⟩ := gather_spec correct start others found
      rw [operations_eq] at writes
      exact ⟨writes, fun op member => reads op (by simpa using member)⟩
    | readback t op stores | update t op =>
      rw [gather] at found
      cases easy : op.isGlobal with
      | false => rw [easy] at found; cases found
      | true =>
        rw [easy, Bool.cond_true] at found
        obtain ⟨writes, reads⟩ := gather_spec correct start others found
        rw [operations_eq] at writes
        refine ⟨?_, fun op member => reads op (by simpa using member)⟩
        rw [List.filterMap_cons_some (by rfl), List.filter_cons]
        split
        · rw [List.flatMap_cons, global easy, List.map_nil, List.nil_append, writes]
        · exact writes
    | access t op =>
      rw [gather] at found
      rw [List.filterMap_cons_some (by rfl), List.filter_cons]
      cases now : t.beq interval with
      | true =>
        have now := Nat.eq_of_beq_eq_true now
        subst now
        rw [Nat.beq_refl, Bool.cond_true] at found
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at found
        obtain ⟨own, foundOwn, more, foundMore, eq⟩ := found
        cases eq
        obtain ⟨writes, reads⟩ := gather_spec correct start others foundMore
        rw [operations_eq] at writes
        have touches := touched_spec correct mine foundOwn
        refine ⟨?_, fun other member => ?_⟩
        · rw [ite_eq_left (by simp [start]), List.flatMap_cons, writes, touches.writes]
        · rcases List.mem_cons.mp member with eq | member
          · cases eq
            exact ⟨fun entry member lds => List.mem_append_left _ (touches.reads entry member lds),
              own, foundOwn⟩
          · exact ⟨fun entry member' lds =>
              List.mem_append_right _ ((reads other member).1 entry member' lds),
                  (reads other member).2⟩
      | false =>
        have other : t ≠ interval := fun same => by rw [same, Nat.beq_refl] at now; cases now
        rw [now, Bool.cond_false] at found
        obtain ⟨writes, reads⟩ := gather_spec correct start others found
        rw [operations_eq] at writes
        refine ⟨?_, fun op' member => reads op' ?_⟩
        · rw [ite_eq_right (by simpa [start] using other)]; exact writes
        · rcases List.mem_cons.mp member with eq | member
          · cases eq; exact absurd rfl other
          · exact member

/-- An operation on LDS accesses no global memory. -/
theorem lds_shape {op : SymOp} (h : op.isGlobal = false) {touched : Touched}
    (found : touched? log op = some touched) :
    (∀ entry ∈ (op.denote env G).reads, entry.1 = .lds) ∧ (op.denote env G).stores .global = [] ∧
      (op.denote env G).written .global = [] ∧
      (op.denote env G).written .lds = (op.denote env G).stores .lds ∧
      (op.denote env G).isLate = false := by
  cases op with
  | sload | deliver => cases h
  | tload target dst offset delta | bload target dst offset delta =>
    refine ⟨fun entry member => ?_, rfl, rfl, rfl, rfl⟩
    obtain ⟨lane, -, member⟩ := List.mem_flatMap.mp member
    rcases List.mem_cons.mp member with rfl | member
    · rfl
    · cases List.mem_singleton.mp member; rfl
  | vload dst low high address deltas =>
    cases address with
    | global | buffer => cases h
    | lds =>
      refine ⟨fun entry member => ?_, rfl, rfl, rfl, rfl⟩
      obtain ⟨_, -, _, -, _, -, rfl⟩ := vload_reads member; rfl
  | nload form dst low high address delta old =>
    cases address with
    | global | buffer => cases h
    | lds =>
      refine ⟨fun entry member => ?_, rfl, rfl, rfl, rfl⟩
      obtain ⟨_, -, _, -, rfl⟩ := nload_reads member; rfl
  | store low high address data | nstore short low high address delta data =>
    cases address with
    | global | buffer => cases h
    | lds => exact ⟨fun entry member => absurd member List.not_mem_nil, rfl, rfl, rfl, rfl⟩
  | rmw kind low high address delta data =>
    cases address with
    | global | buffer => cases h
    | lds => cases found

/-- A check that the known values decide holds. -/
theorem closed_check (correct : Correct log env G) {check : Check}
    (inside : ∀ id ∈ check.ids, id < G.size)
    (h : closed log (.check check) = true) : check.Holds env G := by
  cases check with
  | full low high =>
    simp only [Check.ids, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at inside
    simp only [closed] at h
    split at h
    · rename_i a b foundLow foundHigh
      rw [Bool.and_eq_true] at h
      have allLow := (correct low inside.1 a foundLow).trans (Nat.eq_of_beq_eq_true h.1)
      have allHigh := (correct high inside.2 b foundHigh).trans (Nat.eq_of_beq_eq_true h.2)
      have all (id : Id) (eq : ofWords (G.value env id) = full) : G.value env id 0 = 0xffffffff :=
          by
        have := congrArg (Lanes.lane · 0) eq
        rw [show (0 : Nat) = ((0 : Fin 64) : Nat) from rfl, read_expected, full_words,
            read_expected] at this
        exact BitVec.eq_of_toNat_eq this
      show pair _ _ = _
      rw [all low allLow, all high allHigh]; decide
    · cases h
  | raw word1 word3 =>
    simp only [Check.ids, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at inside
    simp only [closed] at h
    split at h
    · rename_i a b found1 found3
      rw [Bool.and_eq_true] at h
      have one := Nat.eq_of_beq_eq_true h.1
      rw [← correct word1 inside.1 a found1, show (0 : Nat) = ((0 : Fin 64) : Nat) from rfl,
        read_expected] at one
      have three := h.2
      rw [← correct word3 inside.2 b found3, show (0 : Nat) = ((0 : Fin 64) : Nat) from rfl,
        read_expected, BitVec.ofNat_toNat, BitVec.setWidth_eq] at three
      refine ⟨BitVec.eq_of_toNat_eq ?_, three⟩
      rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
      change _ / 2 ^ 30 % 2 ^ 2 = 0
      change _ / 2 ^ 16 = 0 at one
      omega
    · cases h
  | aligned low high offset delta align =>
    simp only [Check.ids, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at inside
    simp only [closed] at h
    split at h
    · rename_i a b packed foundLow foundHigh foundOffset
      split at h
      · rename_i mask foundMask
        intro lane active
        rw [spread_eq _ _ _ _ _ _ (mask_lane correct inside.1 inside.2.1 foundLow foundHigh
            foundMask)
          (base_eq correct inside.2.2 foundOffset)] at h
        exact Nat.eq_of_beq_eq_true (List.all_eq_true.mp h _ (mem_spread
          (mask := laneMask env G low high) (base := fun lane => (G.value env offset lane).toNat)
          (size := align) (List.mem_singleton.mpr rfl) active))
      · cases h
    · cases h

theorem closed_decided (correct : Correct log env G) {condition : Id} {taken : Bool}
    (inside : condition < G.size) (h : closed log (.decided condition taken) = true) :
    (G.value env condition 0 != 0) = taken := by
  simp only [closed] at h
  split at h
  · rename_i value found
    rw [← correct condition inside value found, show (0 : Nat) = ((0 : Fin 64) : Nat) from rfl,
      read_expected] at h
    rw [← eq_of_beq h]
    generalize G.value env condition 0 = word
    by_cases zero : word = 0
    · subst zero; rfl
    · have : word.toNat ≠ 0 := fun eq => zero (BitVec.eq_of_toNat_eq eq)
      have beq : word.toNat.beq ((0 : Fin 64) : Nat) = false := by
        rw [Bool.eq_false_iff]; exact fun eq => this (Nat.eq_of_beq_eq_true eq)
      rw [beq]; simpa using zero
  · cases h

end Wave

/-! ### The plan -/

section Plan

variable {Group : Type} {waves : Nat} {start : Machine Group waves} {G : Graph}
    {events : List Event}

theorem ldsUpTo_eq (g : Group) : ∀ {t k : Nat}, k ≤ t →
    ldsUpTo start G events g t k = ldsAt start G events g k
  | 0, k, le => by cases Nat.le_zero.mp le; rfl
  | t + 1, k, le => by
    rcases Nat.lt_or_ge k (t + 1) with less | last
    · rw [ldsUpTo, ite_eq_left (Nat.le_of_lt_succ less), ldsUpTo_eq g (Nat.le_of_lt_succ less)]
    · cases Nat.le_antisymm le last; rfl

/-- The registers and memories with which a wave runs. -/
def envWith (start : Machine Group waves) (g : Group) (i : Fin waves) (lds : Nat → Memory)
    (final : Memory) : Env where
  regs := (start.wave g i).regs
  param _ := 0
  laneParam _ _ := 0
  global := start.global
  final := final
  lds := lds
  start := 0

variable (wf : G.Wf) (bounded : Bounded G events) {intervals : Nat}
  (ok : events.all (early (depends G) intervals) = true)

include wf bounded ok

theorem storesOf_congr (g : Group) {lds lds' : Nat → Memory} {t : Nat}
    (same : ∀ k ≤ t, lds k = lds' k) (i : Fin waves) :
    storesOf start G events g lds t i = storesOf start G events g lds' t i := by
  unfold storesOf
  split
  · refine congrArg (List.flatMap _) (filter_agree wf bounded ok ?_)
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun k less => same k (Nat.le_of_lt_succ less)⟩
  · rfl

theorem ldsAt_succ (g : Group) (t : Nat) : ldsAt start G events g (t + 1) =
    landed ((allStores start G events).lds g t) (ldsAt start G events g t) := by
  rw [ldsAt, ldsUpTo, ite_eq_right (Nat.not_succ_le_self t)]
  exact congrArg (landed · _) (funext (storesOf_congr wf bounded ok g fun k le => ldsUpTo_eq g le))

/-- LDS in the plan is the LDS that the stores were computed from. -/
theorem plan_lds (g : Group) : (planOf start G events).ldsAt g = ldsAt start G events g := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [ldsAt_succ wf bounded ok]
    exact congrArg (landed _) ih

/-- What a wave issues in the plan is what the stores were computed from. -/
theorem issued_eq (g : Group) (i : Fin waves) :
    operations (launchEnv (planOf start G events) start g i) G events =
      issuedWith start G events g (ldsAt start G events g) i :=
  operations_agree wf bounded ok fun _ =>
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun k _ => congrFun (plan_lds wf bounded ok g) k⟩

end Plan

/-! ### The grid -/

theorem inside_spec {limit : Nat} {entry : Nat × Nat} (h : inside limit entry = true) :
    entry.1 % entry.2 = 0 ∧ entry.1 + entry.2 ≤ limit := by
  rw [inside, Bool.and_eq_true] at h
  exact ⟨Nat.eq_of_beq_eq_true h.1, Nat.le_of_ble_eq_true h.2⟩

/-- What the check says about one interval. `bitmap` has the bytes that are written. -/
structure Interval {waves : Nat} (facts : Fin waves → Known) (G : Graph) (events : List Event)
    (limit : Nat) (twice : Bool) (t : Nat) (touched : Fin waves → Touched)
        (bitmap : Nat) : Prop where
  found : ∀ i, gather (values G (facts i)) t events = some (touched i)
  writes : ∀ i, ∀ entry ∈ (touched i).writes, inside limit entry = true ∧
    ∀ byte, Covers entry byte → bitmap.testBit byte = true
  once : twice = false → ∀ i, (touched i).writes.Pairwise Disjoint
  apart : ∀ i j, i ≠ j → ∀ x ∈ (touched i).writes, ∀ y ∈ (touched j).writes, Disjoint x y
  reads : ∀ i, ∀ entry ∈ (touched i).reads, inside limit entry = true ∧
    ∀ byte, Covers entry byte → bitmap.testBit byte = false

theorem interval_spec {waves : Nat} {facts : Fin waves → Known} {G : Graph} {events : List Event}
    {limit t : Nat} {twice : Bool} {list : List Touched}
    (found : all? (((List.ofFn facts).map (values G)).map
        fun log => gather log t events) = some list)
    (here : separate limit twice list = true) :
    ∃ touched bitmap, Interval facts G events limit twice t touched bitmap := by
  have same := all_some found
  have length : list.length = waves := by simpa using (congrArg List.length same).symm
  rw [separate] at here
  split at here
  · cases here
  · rename_i bitmap marked
    obtain ⟨-, all, apart⟩ := markAll_spec marked
    have at_ (i : Fin waves) : list[i.val]'(length ▸ i.isLt) ∈ list := List.getElem_mem _
    refine ⟨fun i => list[i.val]'(length ▸ i.isLt), bitmap, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      have := congrArg (·[i.val]?) same
      simpa [length] using this
    · intro i entry member
      have := (all _ (List.mem_map_of_mem (at_ i))).1 entry member
      exact ⟨this.1, fun byte covers => (this.2 byte covers).1⟩
    · intro single i
      exact (all _ (List.mem_map_of_mem (at_ i))).2 single
    · have order : ∀ i j : Fin waves, i.val < j.val →
          ∀ x ∈ (list[i.val]'(length ▸ i.isLt)).writes, ∀ y ∈
              (list[j.val]'(length ▸ j.isLt)).writes,
            Disjoint x y := by
        intro i j less
        have := List.pairwise_iff_getElem.mp apart i.val j.val (by simp [length])
            (by simp [length]) less
        simpa using this
      intro i j other x mx y my
      rcases Nat.lt_or_ge i.val j.val with less | le
      · exact order i j less x mx y my
      · have less : j.val < i.val := Nat.lt_of_le_of_ne le fun eq => other (Fin.ext eq.symm)
        exact fun byte both => order j i less y my x mx byte both.symm
    · intro i entry member
      have := List.all_eq_true.mp (List.all_eq_true.mp here _ (at_ i)) entry member
      rw [Bool.and_eq_true] at this
      exact ⟨this.1, fun byte covers => and_free this.2 covers.1 covers.2⟩

/-- The graph and the events of a run from the launch of a present wave are well formed. -/
theorem formed_of_run {Group : Type} [DecidableEq Group] {waves : Nat} {program : Program} (access : Access)
    {start : Machine Group waves} {code : Code} {known : List (SReg × Word)} {pc steps : Nat}
    {decisions : List Bool} {readbacks : List Nat} {last : SymPoint} {events : List Event}
    {P : Plan Group waves} (of : code.Of program)
    (ran : run code [] steps decisions { regs := .launch known, pc := pc } readbacks = .ok (last, events))
    (launch : Launched P start pc known) {g : Group} {i : Fin waves} (runs : Machine.Runs start g i) :
    last.regs.graph.Wf ∧ Bounded last.regs.graph events := by
  rcases launch.wave g i with absent | ⟨here, sgprs⟩
  · rw [Machine.Runs, absent] at runs; cases runs
  · have pcs : (start.wave g i).pc = pc := by rw [here]
    have first : SymPoint.Describes { regs := .launch known, pc := pc } (launchEnv P start g i)
        { regs := (start.wave g i).regs, pc := (start.wave g i).pc } :=
      { regs := launch_describes known sgprs, pc := pcs, interval := rfl, vm := .nil
        lgkm := .nil, vm_global := fun op member => absurd member List.not_mem_nil
        finished := rfl, stores := fun entry member => absurd member List.not_mem_nil }
    obtain ⟨-, bounded, _, described⟩ :=
      run_le access i of (P := P) (g := g) ⟨rfl, rfl, rfl⟩ steps first rfl ran
    exact ⟨described.regs.wf, bounded⟩

/-- `formed_of_run` for one wave. -/
theorem formed_of_wave {Group : Type} [DecidableEq Group] {waves : Nat} {program : Program} (access : Access)
    {start : Machine Group waves} {code : Code} {known : List (SReg × Word)} {pc steps : Nat}
    {decisions : List Bool} {readbacks : List Nat} {last : SymPoint} {events : List Event}
    {P : Plan Group waves} (of : code.Of program)
    (ran : run code [] steps decisions { regs := .launch known, pc := pc } readbacks = .ok (last, events))
    {g : Group} {i : Fin waves} (here : start.wave g i = { regs := (start.wave g i).regs, pc := pc })
    (sgprs : ∀ entry ∈ known, (start.wave g i).regs.sgpr entry.1 = entry.2) :
    last.regs.graph.Wf ∧ Bounded last.regs.graph events := by
  have pcs : (start.wave g i).pc = pc := by rw [here]
  have first : SymPoint.Describes { regs := .launch known, pc := pc } (launchEnv P start g i)
      { regs := (start.wave g i).regs, pc := (start.wave g i).pc } :=
    { regs := launch_describes known sgprs, pc := pcs, interval := rfl, vm := .nil
      lgkm := .nil, vm_global := fun op member => absurd member List.not_mem_nil
      finished := rfl, stores := fun entry member => absurd member List.not_mem_nil }
  obtain ⟨-, bounded, _, described⟩ :=
    run_le access i of (P := P) (g := g) ⟨rfl, rfl, rfl⟩ steps first rfl ran
  exact ⟨described.regs.wf, bounded⟩

open Classical in
/-- `grid_of_run` for workgroups that follow different runs. -/
theorem grid_of_routes {Group : Type} [Fintype Group] [DecidableEq Group] {waves : Nat} {program : Program}
    {access : Access} {P : Plan Group waves} {start : Machine Group waves} {code : Code} (of : code.Of program)
    {pc steps : Nat} (last : Group → SymPoint) (events : Group → List Event) (known : Group → List (SReg × Word))
    (decisions : Group → List Bool) (readbacks : Group → List Nat)
    (ran : ∀ g, run code [] steps (decisions g) { regs := .launch (known g), pc := pc } (readbacks g) =
      .ok (last g, events g))
    (finished : ∀ g, (last g).finished = true) (launch : Launched P start pc [])
    (sgprs : ∀ g i, Machine.Runs start g i → ∀ entry ∈ known g, (start.wave g i).regs.sgpr entry.1 = entry.2)
    (valid : ∀ g i, Machine.Runs start g i → ∀ event ∈ events g,
      event.Holds P access g i (launchEnv P start g i) (last g).regs.graph)
    (covered : Covered P (fun g i => if Machine.Runs start g i then
      operations (launchEnv P start g i) (last g).regs.graph (events g) else []) fun g => (last g).interval) :
    ∃ bound, start.Correct program access P.globalEnd bound := by
  refine grid_sound { launch with run := fun g i => ?_ } covered
  rcases launch.wave g i with absent | ⟨here, -⟩
  · refine .inl ⟨absent, ite_eq_right fun running => ?_⟩
    rw [Machine.Runs, absent] at running
    cases running
  · have running : Machine.Runs start g i := by rw [Machine.Runs, here]
    have pcs : (start.wave g i).pc = pc := by rw [here]
    refine .inr ⟨by rw [pcs]; exact here, { regs := .launch (known g), pc := pc }, last g, launchEnv P start g i,
      launchEnv P start g i, ?_, ?_, finished g, (Nat.zero_add _).le⟩
    · exact { regs := launch_describes (known g) (sgprs g i running), pc := pcs, interval := rfl, vm := .nil
              lgkm := .nil, vm_global := fun op member => absurd member List.not_mem_nil
              finished := rfl, stores := fun entry member => absurd member List.not_mem_nil }
    · rw [ite_eq_left running]
      exact Reaches.of_run of ⟨rfl, rfl, rfl⟩ (ran g) rfl (valid g i running)

theorem routes_expected : RoutesExpected := by
  intro Group _ _ waves program access start code pc steps take P of ran finished launch known holds ok equal
    oneGlobal rest
  have early (g : Group) : (take g).events.all
      (Footprint.early (depends (take g).last.regs.graph) (take g).last.interval) = true := by
    have := ok g
    rw [check, Bool.and_eq_true] at this
    exact this.1
  have launched (g : Group) (i : Fin waves) (runs : Machine.Runs start g i) :
      start.wave g i = { regs := (start.wave g i).regs, pc := pc } :=
    (launch.wave g i).elim (fun absent => by rw [Machine.Runs, absent] at runs; cases runs) (·.1)
  -- A present wave shows that the graph and the events are well formed.
  have formed (g : Group) (i : Fin waves) (runs : Machine.Runs start g i) :
      (take g).last.regs.graph.Wf ∧ Bounded (take g).last.regs.graph (take g).events :=
    formed_of_wave access of (ran g) (P := P) (launched g i runs) (known g i runs)
  have correct (g : Group) (i : Fin waves) (runs : Machine.Runs start g i) :
      Correct (values (take g).last.regs.graph ((take g).facts i)) (launchEnv P start g i) (take g).last.regs.graph :=
    fun id inside packed found => values_expected _ _ _ id packed (formed g i runs).1 inside (holds g i runs) found
  have issued (g : Group) (i : Fin waves) (runs : Machine.Runs start g i) :
      operations (launchEnv P start g i) (take g).last.regs.graph (take g).events =
        issuedWith start (take g).last.regs.graph (take g).events g
          (ldsAt start (take g).last.regs.graph (take g).events g) i :=
    operations_agree (formed g i runs).1 (formed g i runs).2 (early g) fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl,
      fun k _ => congrFun (plan_lds (start := start) (formed g i runs).1 (formed g i runs).2 (early g) g) k⟩
  have interval (g : Group) (t : Nat) (le : t ≤ (take g).last.interval) : ∃ touched bitmap,
      Interval (take g).facts (take g).last.regs.graph (take g).events access.ldsBytes ((take g).twice.contains t) t
        touched bitmap := by
    have := ok g
    rw [check, Bool.and_eq_true] at this
    have here := List.all_eq_true.mp this.2 t (List.mem_range.mpr (Nat.lt_succ_of_le le))
    split at here
    · cases here
    · rename_i list found; exact interval_spec found here
  -- The stores of a wave in one interval, as ranges.
  have ranges (g : Group) {t : Nat} {touched : Fin waves → Touched} {bitmap : Nat}
      (h : Interval (take g).facts (take g).last.regs.graph (take g).events access.ldsBytes ((take g).twice.contains t) t
        touched bitmap) (i : Fin waves) (runs : Machine.Runs start g i) :
      ((routeStores start take).lds g t i).map range = (touched i).writes := by
    have := (gather_spec (correct g i runs) rfl (formed g i runs).2 (h.found i)).1
    rw [← this, issued g i runs]
    simp only [routeStores, allStores, storesOf, ite_eq_left runs, List.map_flatMap]
  have late (g : Group) (t : Nat) (large : (take g).last.interval < t) (i : Fin waves) :
      (routeStores start take).lds g t i = [] := by
    simp only [routeStores, allStores, storesOf]
    split
    · refine List.flatMap_eq_nil_iff.mpr fun entry member => ?_
      obtain ⟨member, now⟩ := List.mem_filter.mp member
      rw [issuedWith, operations_eq] at member
      obtain ⟨event, listed, eq⟩ := List.mem_filterMap.mp member
      have ok := List.all_eq_true.mp (early g) event listed
      have now := eq_of_beq now
      exfalso
      cases event with
      | check | decided | unwaited => cases eq
      | access t' op | update t' op | readback t' op stores =>
        cases eq
        simp only [Footprint.early, Bool.and_eq_true, Nat.ble_eq] at ok
        dsimp only at now
        omega
    · rfl
  have oneLds (g : Group) (t : Nat) : OneWriter ((routeStores start take).lds g t) := by
    intro i j a ma b mb byte ca cb
    rcases Nat.lt_or_ge (take g).last.interval t with large | le
    · rw [late g t large i] at ma; cases ma
    obtain ⟨touched, bitmap, h⟩ := interval g t le
    have runs {k : Fin waves} {entry : Stored} (m : entry ∈ (routeStores start take).lds g t k) :
        Machine.Runs start g k := by
      by_contra absent
      simp only [routeStores, allStores, storesOf, ite_eq_right absent] at m
      cases m
    have ra : range a ∈ (touched i).writes := ranges g h i (runs ma) ▸ List.mem_map_of_mem ma
    have rb : range b ∈ (touched j).writes := ranges g h j (runs mb) ▸ List.mem_map_of_mem mb
    by_cases same : i = j
    · subst same
      refine ⟨rfl, ?_⟩
      cases doubled : (take g).twice.contains t with
      | true => exact equal g i (runs ma) t (List.contains_iff_mem.mp doubled) a ma b mb byte ca cb
      | false =>
        have apart := h.once doubled i
        rw [← ranges g h i (runs ma), List.pairwise_map] at apart
        by_contra other
        have symmetric : ∀ x y, Disjoint (range x) (range y) → Disjoint (range y) (range x) :=
          fun _ _ h byte both => h byte both.symm
        have : Std.Symm fun x y => Disjoint (range x) (range y) := ⟨symmetric⟩
        exact apart.forall ma mb (fun eq => other (congrArg (byteOf · byte) eq)) byte ⟨ca, cb⟩
    · exact absurd ⟨ca, cb⟩ (h.apart i j same _ ra _ rb byte)
  refine grid_of_routes of (fun g => (take g).last) (fun g => (take g).events) (fun g => (take g).known)
    (fun g => (take g).decisions) (fun g => (take g).readbacks) ran finished launch known (fun g i runs event member => ?_) ?_
  · have bounds := (formed g i runs).2 event member
    by_cases left : event ∈ remaining (List.ofFn (take g).facts) (take g).last.regs.graph (take g).events
    · exact rest g i runs event left
    have done : closed (values (take g).last.regs.graph ((take g).facts i)) event = true := by
      by_contra open_
      refine left (List.mem_filter.mpr ⟨member, ?_⟩)
      rw [Bool.not_eq_true', Bool.eq_false_iff]
      intro all
      exact open_ (List.all_eq_true.mp all _ (List.mem_map_of_mem (List.mem_ofFn.mpr ⟨i, rfl⟩)))
    cases event with
    | update | readback | unwaited => cases done
    | check required => exact closed_check (correct g i runs) bounds done
    | decided condition taken =>
      exact closed_decided (correct g i runs) (bounds condition (List.mem_singleton.mpr rfl)) done
    | access t op =>
      by_cases easy : op.isGlobal = true
      · cases op with
        | deliver dst low high values =>
          refine Stores.opValid oneGlobal oneLds ⟨?_, ?_, ?_⟩ ?_ ?_ ?_ rfl <;>
            exact fun entry member => absurd member List.not_mem_nil
        | _ =>
          rw [closed, easy] at done
          · cases done
          · exact fun _ _ _ _ eq => by cases eq
      · have easy := Bool.eq_false_iff.mpr easy
        have bound : t ≤ (take g).last.interval := by
          have := List.all_eq_true.mp (early g) _ member
          simp only [Footprint.early, Bool.and_eq_true, Nat.ble_eq] at this
          exact this.1
        obtain ⟨touched, bitmap, h⟩ := interval g t bound
        have spec := gather_spec (correct g i runs) rfl (formed g i runs).2 (h.found i)
        obtain ⟨reads, own, foundOwn⟩ := spec.2 op member
        obtain ⟨lds, noStore, noWrite, written, plain⟩ := lds_shape (env := launchEnv P start g i)
          (G := (take g).last.regs.graph) easy foundOwn
        have listed : ∀ entry ∈ entriesOf (op.denote (launchEnv P start g i) (take g).last.regs.graph) .lds,
            entry ∈ (routeStores start take).lds g t i := by
          intro entry stored
          simp only [routeStores, allStores, storesOf, ite_eq_left runs]
          rw [← issued g i runs]
          refine List.mem_flatMap.mpr ⟨(t, op.denote (launchEnv P start g i) (take g).last.regs.graph),
            List.mem_filter.mpr ⟨?_, beq_self_eq_true t⟩, stored⟩
          rw [operations_eq]
          refine List.mem_filterMap.mpr ⟨_, member, ?_⟩
          exact congrArg (fun k => some (k, _)) (Nat.zero_add t)
        show P.OpValid access g i (0 + t) _
        rw [Nat.zero_add]
        refine Stores.opValid oneGlobal oneLds ⟨?_, ?_, ?_⟩ ?_ ?_ listed plain
        · intro entry member'
          have space := lds entry member'
          have := inside_spec (h.reads i _ (reads entry member' space)).1
          refine ⟨this.1, ?_⟩
          rw [space]; exact this.2
        · rw [noWrite]; exact fun entry member => absurd member List.not_mem_nil
        · rw [written]
          intro entry member'
          have stored := listed _ (List.mem_map_of_mem member')
          have ranged := List.mem_map_of_mem (f := range) stored
          rw [ranges g h i runs] at ranged
          exact inside_spec (h.writes i _ ranged).1
        · intro entry member'
          have space := lds entry member'
          have free := (h.reads i _ (reads entry member' space)).2
          rw [space]
          intro j other stored k less covers
          have runs' : Machine.Runs start g j := by
            by_contra absent
            simp only [routeStores, allStores, storesOf, ite_eq_right absent] at stored
            cases stored
          have ranged := List.mem_map_of_mem (f := range) stored
          rw [ranges g h j runs'] at ranged
          have set := (h.writes j _ ranged).2 _ covers
          rw [free _ ⟨Nat.le_add_right _ _, Nat.add_lt_add_left less _⟩] at set
          cases set
        · rw [entriesOf, noStore]; exact fun entry member => absurd member List.not_mem_nil
  · refine Stores.covered (fun g i store member => ?_) fun g t i less store member => ?_
    · by_cases runs : Machine.Runs start g i
      · simp only [routeStores, allStores, ite_eq_left runs, List.mem_flatMap] at member
        rw [ite_eq_left runs, issued g i runs]
        exact member
      · simp only [routeStores, allStores, ite_eq_right runs] at member
        cases member
    · by_cases runs : Machine.Runs start g i
      · simp only [routeStores, allStores, storesOf, ite_eq_left runs, List.mem_flatMap,
            List.mem_filter] at member
        rw [ite_eq_left runs, issued g i runs]
        obtain ⟨entry, ⟨listed, now⟩, stored⟩ := member
        exact ⟨entry, listed, eq_of_beq now, stored⟩
      · simp only [routeStores, allStores, storesOf, ite_eq_right runs] at member
        cases member

theorem check_expected : CheckExpected := by
  intro Group _ _ waves program access start code known facts pc steps decisions readbacks last events twice G P
    of ran finished launch holds ok equal oneGlobal rest
  have plain : Launched P start pc [] :=
    { launch with wave := fun g i => (launch.wave g i).imp id fun ⟨here, _⟩ => ⟨here, fun _ member => (nomatch member)⟩ }
  exact routes_expected Group waves program access start code pc steps
    (fun _ => ⟨known, decisions, readbacks, last, events, facts, twice⟩) of (fun _ => ran) (fun _ => finished) plain
    (fun g i runs => (launch.wave g i).elim (fun absent => by rw [Machine.Runs, absent] at runs; cases runs) (·.2))
    holds (fun _ => ok) equal oneGlobal rest

end AMDGPU.Footprint
