import AMDGPU.Lowering.Instr.ClusterSync
import AMDGPU.Reconstruct.Course

/-! Code of one lane on words of LDS, of which a check of the list of instructions says what every run does. The check is `plain`. It asks that each
atomic operation stands between the instruction that sets its address, or has its address in a register that the code never writes, and a wait for it.
The runs of barriers in `NumberedRunEnds` and `CountRunEnds` use it. -/

namespace AMDGPU.Lowering.Rows.Plain

/-- The program of a list. Each instruction takes one unit of space. -/
def listed (code : List Instr) : Program := fun pc => code[pc]?.map (·, 1)

/-- What an instruction does, as far as it matters here. -/
inductive Shape
  | vector (dst : Nat)
  | scalar (dst : Nat)
  | flag
  | jump (offset : Int)
  | atom (op : AtomicOp) (dst : Option Nat) (addr data : Nat)
  | wait
  | stop
  deriving DecidableEq

def shape : Instr → Option Shape
  | .vop1 _ dst _ => some (.vector dst)
  | .readfirstlane dst _ => some (.scalar dst)
  | .smov dst _ => some (.scalar dst)
  | .sop2 _ dst _ _ => some (.scalar dst)
  | .scselect32 dst _ _ => some (.scalar dst)
  | .scmp _ _ _ => some .flag
  | .cbranch .scc1 offset => some (.jump offset)
  | .atomic op dst (.lds addr 0) data 0 => some (.atom op dst addr data)
  | .waitcnt (some 0) true => some .wait
  | .endpgm => some .stop
  | _ => none

/-- The register and the value of a move of a literal. -/
def literal : Instr → Option (Nat × Word)
  | .vop1 .mov dst (.scalar (.lit word)) => some (dst, word)
  | _ => none

/-- What the instruction before `pc` has written. -/
def aimed (code : List Instr) : Nat → Option (Nat × Word)
  | 0 => none
  | pc + 1 => code[pc]?.bind literal

/-- Values of the lane at `pc`. `held` are those of registers that the code never writes. -/
def known (code : List Instr) (held : List (Nat × Word)) (pc : Nat) : List (Nat × Word) := (aimed code pc).toList ++ held

/-- Where the wave may go from `pc`. -/
def leads (code : List Instr) (pc : Nat) : List Nat :=
  match code[pc]?.bind shape with
  | some (.jump offset) => [pc + 1, ((pc + 1 : Nat) + offset).toNat]
  | some .stop | none => []
  | some _ => [pc + 1]

def free (held : List (Nat × Word)) (register : Nat) : Bool := held.all fun entry => entry.1 ≠ register

def plain (code : List Instr) (held : List (Nat × Word)) (pc : Nat) : Bool :=
  match code[pc]? with
  | none => true
  | some instr => match shape instr with
    | none => false
    | some (.vector dst) => free held dst
    | some (.scalar dst) => dst < execReg
    | some .flag | some .wait | some .stop => true
    | some (.jump offset) => aimed code ((pc + 1 : Nat) + offset).toNat = none
    | some (.atom _ dst _ _) => dst.all (free held) && code[pc + 1]? = some waitAll

variable {Group : Type} [DecidableEq Group] {waves : Nat} {code : List Instr} {held : List (Nat × Word)} {lane : Fin 64}

/-- The values are in the lane. -/
def Has (r : Regs) (lane : Fin 64) (values : List (Nat × Word)) : Prop := ∀ entry ∈ values, (r.vgpr entry.1)[lane] = entry.2

/-- The operation of the atomic instruction at `pc` is outstanding, and nothing else. -/
def Pends (code : List Instr) (held : List (Nat × Word)) (lane : Fin 64) (w : Wave) (pc : Nat) : Prop :=
  ∃ op dst addr data pending queue, code[pc]? = some (.atomic op dst (.lds addr 0) data 0) ∧ code[pc + 1]? = some waitAll ∧ w.outstanding = [pending] ∧
    (∀ next, (Instr.atomic op dst (.lds addr 0) data 0).effect w.regs next = .memory queue pending) ∧ Has w.regs lane (known code held pc) ∧
    dst.all (free held) = true

/-- What holds of a wave that runs the code. -/
structure Fits (code : List Instr) (held : List (Nat × Word)) (lane : Fin 64) (w : Wave) : Prop where
  one : ∀ other : Fin 64, w.regs.exec[other] = decide (other = lane)
  fixed : Has w.regs lane held
  aimed : Has w.regs lane (aimed code w.pc).toList
  status : w.status = .running ∨ w.status = .done ∧ w.outstanding = [] ∧ code[w.pc]? = some .endpgm
  pending : w.outstanding = [] ∨ w.status = .running ∧ ∃ pc, w.pc = pc + 1 ∧ Pends code held lane w pc

/-- The atomic instruction at `pc` takes effect. -/
structure Hit (code : List Instr) (held : List (Nat × Word)) (lane : Fin 64) (g : Group) (i : Fin waves) (m m' : Machine Group waves) (pc : Nat)
    (op : AtomicOp) (dst : Option Nat) (addr data : Nat) : Prop where
  here : (m.wave g i).pc = pc + 1
  here' : (m'.wave g i).pc = pc + 1
  fetch : code[pc]? = some (.atomic op dst (.lds addr 0) data 0)
  has : Has (m.wave g i).regs lane (known code held pc)
  pending : (m.wave g i).outstanding ≠ []
  idle : (m'.wave g i).outstanding = []
  running : (m.wave g i).status = .running
  running' : (m'.wave g i).status = .running
  step : WordStep g .lds (((m.wave g i).regs.vgpr addr)[lane]).toNat (op.eval ((m.lds g).read (((m.wave g i).regs.vgpr addr)[lane]).toNat)
    (((m.wave g i).regs.vgpr data)[lane]) (AtomicOp.compared op (m.wave g i).regs 0 lane)) m m'

/-- What a step is for a wave. -/
inductive Turn (code : List Instr) (held : List (Nat × Word)) (lane : Fin 64) (g : Group) (i : Fin waves) (m m' : Machine Group waves) : Prop
  | same (same : m'.wave g i = m.wave g i)
  | moves (lds : m'.lds = m.lds) (running : (m.wave g i).status = .running) (running' : (m'.wave g i).status = .running)
      (idle : (m.wave g i).outstanding = []) (leads : (m'.wave g i).pc ∈ leads code (m.wave g i).pc)
      (idle' : (∀ op dst addr data, code[(m.wave g i).pc]? ≠ some (.atomic op dst (.lds addr 0) data 0)) → (m'.wave g i).outstanding = [])
      (issued : ∀ op dst addr data, code[(m.wave g i).pc]? = some (.atomic op dst (.lds addr 0) data 0) → (m'.wave g i).outstanding ≠ [])
  | ends (lds : m'.lds = m.lds) (stop : code[(m.wave g i).pc]? = some .endpgm) (idle : (m.wave g i).outstanding = [])
      (after : m'.wave g i = { m.wave g i with status := .done })
  | lands {pc op dst addr data} (hit : Hit code held lane g i m m' pc op dst addr data)

theorem Has.keep {r r' : Regs} {v s : List Nat} (has : Has r lane held) (keeps : Keeps r r' v s) (away : ∀ register ∈ v, free held register = true) :
    Has r' lane held := fun entry member => by
  rw [keeps.1 entry.1 fun inside => by
    have := List.all_eq_true.mp (away _ inside) entry member
    simp at this]
  exact has entry member

theorem keeps_scalar (r : Regs) (dst : Nat) (value : Word) (flag : Bool) : Keeps r (r.setAll [.s dst value, .scc flag]) [] [dst] :=
  ⟨fun _ _ => rfl, fun index out => by
    simp only [List.mem_singleton] at out
    simp [Regs.setAll, Regs.set, Function.update_of_ne out]⟩

theorem keeps_scalar' (r : Regs) (dst : Nat) (value : Word) : Keeps r (r.setAll [.s dst value]) [] [dst] :=
  ⟨fun _ _ => rfl, fun index out => by
    simp only [List.mem_singleton] at out
    simp [Regs.setAll, Regs.set, Function.update_of_ne out]⟩

/-- The instruction writes registers only, and none that matters. -/
def Shape.Line (held : List (Nat × Word)) : Shape → Prop
  | .vector dst => free held dst = true
  | .scalar dst => dst < execReg
  | .flag => True
  | _ => False

theorem writes_regs {instr : Instr} {sh : Shape} (found : shape instr = some sh) (check : sh.Line held) (r : Regs)
    (one : ∀ other : Fin 64, r.exec[other] = decide (other = lane)) :
    ∃ writes, (∀ next, instr.effect r next = .regs writes next) ∧ ∃ v s, Keeps r (r.setAll writes) v s ∧ (∀ register ∈ v, free held register = true) ∧
      (∀ register ∈ s, register < execReg) ∧ Has (r.setAll writes) lane (literal instr).toList := by
  unfold shape at found
  split at found <;> cases found <;> try exact check.elim
  · rename_i op dst source
    refine ⟨_, fun next => rfl, [dst], [], ⟨fun index out => ?_, fun _ _ => rfl⟩, by simpa [Shape.Line] using check, nofun, fun entry member => ?_⟩
    · simp only [List.mem_singleton] at out
      simp [Regs.setAll, Regs.set, Function.update_of_ne out]
    · unfold literal at member
      split at member
      · rename_i same
        cases same
        cases List.mem_singleton.mp member
        have active : r.exec[lane] = true := by rw [one]; simp
        simp only [Regs.setAll, List.foldl, Regs.set, Function.update_self, mergeLanes, Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta]
        exact ite_eq_left active
      · cases member
  · exact ⟨_, fun next => rfl, [], [_], keeps_scalar' .., nofun, by simpa [Shape.Line] using check, nofun⟩
  · exact ⟨_, fun next => rfl, [], [_], keeps_scalar' .., nofun, by simpa [Shape.Line] using check, nofun⟩
  · exact ⟨_, fun next => rfl, [], [_], keeps_scalar .., nofun, by simpa [Shape.Line] using check, nofun⟩
  · exact ⟨_, fun next => rfl, [], [_], keeps_scalar' .., nofun, by simpa [Shape.Line] using check, nofun⟩
  · exact ⟨_, fun next => rfl, [], [], ⟨fun _ _ => rfl, fun _ _ => rfl⟩, nofun, nofun, nofun⟩

theorem done_stays {program : Program} {m m' : Machine Group waves} {g : Group} {i : Fin waves} (step : m.Step program m')
    (ended : (m.wave g i).status = .done) (idle : (m.wave g i).outstanding = []) : m'.wave g i = m.wave g i := by
  cases step with
  | issue h j issue =>
    refine Machine.setWave_other _ _ fun same => ?_
    cases same
    exact absurd (issue.running.symm.trans ended) (by simp)
  | completeVm h j head =>
    refine Machine.complete_other _ _ _ _ fun same => ?_
    cases same
    simp [Wave.outstanding, head] at idle
  | completeLgkm h j split | completeFlat h j split =>
    refine Machine.complete_other _ _ _ _ fun same => ?_
    cases same
    simp [Wave.outstanding, split] at idle
  | release h =>
    by_cases same : g = h
    · subst same
      rw [Machine.openBarrier_self, ite_eq_right (by rw [ended]; decide)]
    · rw [Machine.openBarrier_other m same]

theorem fits_turn (checked : ∀ pc, plain code held pc = true) {run : Nat → Machine Group waves} (steps : Machine.Trace (listed code) run) {g : Group}
    {i : Fin waves} {n : Nat} (fits : Fits code held lane ((run n).wave g i)) :
    Fits code held lane ((run (n + 1)).wave g i) ∧ Turn code held lane g i (run n) (run (n + 1)) := by
  have stay (same : (run (n + 1)).wave g i = (run n).wave g i) :
      Fits code held lane ((run (n + 1)).wave g i) ∧ Turn code held lane g i (run n) (run (n + 1)) := ⟨same ▸ fits, .same same⟩
  rcases fits.status with running | ⟨ended, idle, -⟩
  swap
  · exact stay ((steps n).elim (fun same => by rw [same]) fun step => done_stays step ended idle)
  rcases wave_trace_memory (g := g) (i := i) steps n running with same | ⟨issued, lds, -⟩ | ⟨agent, acts, serves⟩
  · exact stay same
  · generalize after : (run (n + 1)).wave g i = w' at issued
    have idle : ((run n).wave g i).outstanding = [] := by
      rcases fits.pending with idle | ⟨-, pc, at_, _, _, _, _, _, _, _, wait, -⟩
      · exact idle
      · exact (waitAll_issue (size := 1) (by rw [at_, listed, wait]; rfl) issued).1
    have part : ∀ {instr size}, listed code ((run n).wave g i).pc = some (instr, size) → code[((run n).wave g i).pc]? = some instr ∧ size = 1 :=
      fun fetch => by
        obtain ⟨_, found, same⟩ := Option.map_eq_some_iff.mp fetch
        cases same
        exact ⟨found, rfl⟩
    have check := checked ((run n).wave g i).pc
    -- An instruction that writes registers only.
    have line : ∀ {instr sh}, code[((run n).wave g i).pc]? = some instr → shape instr = some sh → sh.Line held →
        Fits code held lane w' ∧ Turn code held lane g i (run n) (run (n + 1)) := by
      intro instr sh fetch form check
      obtain ⟨writes, effect, v, s, keeps, away, below, has⟩ := writes_regs form check _ fits.one
      have equal : w' = { (run n).wave g i with regs := ((run n).wave g i).regs.setAll writes, pc := ((run n).wave g i).pc + 1 } := by
        cases issued with
        | regs _ fetch' effect' =>
          obtain ⟨there, rfl⟩ := part fetch'
          cases fetch.symm.trans there
          cases (effect _).symm.trans effect'
          rfl
        | memory _ fetch' effect' | wait _ fetch' effect' | barrier _ fetch' effect' | exit _ fetch' effect' =>
          obtain ⟨there, rfl⟩ := part fetch'
          cases fetch.symm.trans there
          cases (effect _).symm.trans effect'
      subst equal
      refine ⟨⟨fun other => by rw [keeps.sameExec below]; exact fits.one other, fits.fixed.keep keeps away, ?_, .inl running, .inl idle⟩,
        .moves lds running (by rw [after]; exact running) idle (by rw [after, leads, fetch]; cases sh <;> first | exact check.elim | simp [form])
          (fun _ => by rw [after]; exact idle) fun op dst addr data same => by
            cases fetch.symm.trans same
            cases form
            exact check.elim⟩
      change Has _ lane (aimed code (_ + 1)).toList
      rw [aimed, fetch]
      exact has
    cases at_ : code[((run n).wave g i).pc]? with
    | none =>
      cases issued with
      | regs _ fetch | memory _ fetch | wait _ fetch | barrier _ fetch | exit _ fetch => rw [(part fetch).1] at at_; cases at_
    | some instr =>
      rw [plain, at_] at check
      cases form : shape instr with
      | none => simp [form] at check
      | some sh =>
        simp only [form] at check
        cases sh with
        | vector | scalar | flag => exact line at_ form (by simpa [Shape.Line] using check)
        | jump offset =>
          obtain rfl : instr = .cbranch .scc1 offset := by
            unfold shape at form
            split at form <;> cases form
            rfl
          cases issued with
          | regs _ fetch effect =>
            obtain ⟨there, rfl⟩ := part fetch
            cases at_.symm.trans there
            have effect' : (Instr.cbranch .scc1 offset).effect ((run n).wave g i).regs (((run n).wave g i).pc + 1) = .regs []
              (if ((run n).wave g i).regs.scc then ((((run n).wave g i).pc + 1 : Nat) + offset).toNat else ((run n).wave g i).pc + 1) := rfl
            cases effect'.symm.trans effect
            refine ⟨⟨fits.one, fits.fixed, ?_, .inl running, .inl idle⟩, .moves lds running (by rw [after]; exact running) idle ?_ (fun _ => by rw [after]; exact idle)
              fun _ _ _ _ same => by cases at_.symm.trans same⟩
            · change Has _ lane (aimed code (if _ then _ else _)).toList
              split_ifs
              · rw [of_decide_eq_true check]; nofun
              · rw [aimed, at_]; nofun
            · rw [after, leads, at_]
              change (if _ then _ else _) ∈ [_, _]
              split_ifs <;> simp
          | memory _ fetch effect | wait _ fetch effect | barrier _ fetch effect | exit _ fetch effect =>
            obtain ⟨there, rfl⟩ := part fetch
            cases at_.symm.trans there
            cases effect
        | wait =>
          obtain rfl : instr = waitAll := by
            unfold shape at form
            split at form <;> cases form
            rfl
          have equal := (waitAll_issue (size := 1) (by rw [listed, at_]; rfl) issued).2
          subst equal
          refine ⟨⟨fits.one, fits.fixed, ?_, .inl running, .inl idle⟩, .moves lds running (by rw [after]; exact running) idle
            (by rw [after, leads, at_]; simp [waitAll, shape]) (fun _ => by rw [after]; exact idle) fun _ _ _ _ same => by cases at_.symm.trans same⟩
          change Has _ lane (aimed code (_ + 1)).toList
          rw [aimed, at_]
          nofun
        | stop =>
          obtain rfl : instr = .endpgm := by
            unfold shape at form
            split at form <;> cases form
            rfl
          cases issued with
          | exit _ fetch effect idle =>
            exact ⟨⟨fits.one, fits.fixed, fits.aimed, .inr ⟨rfl, idle, at_⟩, .inl idle⟩, .ends lds at_ idle after⟩
          | memory _ fetch effect | wait _ fetch effect | barrier _ fetch effect | regs _ fetch effect =>
            obtain ⟨there, rfl⟩ := part fetch
            cases at_.symm.trans there
            cases effect
        | atom op dst addr data =>
          obtain rfl : instr = .atomic op dst (.lds addr 0) data 0 := by
            unfold shape at form
            split at form <;> cases form
            rfl
          rw [Bool.and_eq_true, decide_eq_true_eq] at check
          obtain ⟨queue, pending, always, calm, -⟩ := atom_lands Group waves (r := ((run n).wave g i).regs) (space := .lds) (lane := lane) (addr := addr)
            (data := data) (compare := 0) (op := op) (dst := dst) fits.one rfl
          cases issued with
          | @memory _ _ queue' op' _ fetch effect =>
            obtain ⟨there, rfl⟩ := part fetch
            cases at_.symm.trans there
            cases (always _).symm.trans effect
            have regs : ({ ((run n).wave g i).enqueue queue pending with pc := ((run n).wave g i).pc + 1 } : Wave).regs = ((run n).wave g i).regs :=
              Wave.enqueue_regs calm
            have running' : ({ ((run n).wave g i).enqueue queue pending with pc := ((run n).wave g i).pc + 1 } : Wave).status = .running := by
              cases queue <;> exact running
            have all : ({ ((run n).wave g i).enqueue queue pending with pc := ((run n).wave g i).pc + 1 } : Wave).outstanding = [pending] := by
              have := idle
              cases queue <;> simp_all [Wave.enqueue, Wave.outstanding]
            refine ⟨⟨by rw [regs]; exact fits.one, by rw [regs]; exact fits.fixed, ?_, .inl running',
              .inr ⟨running', _, rfl, op, dst, addr, data, pending, queue, at_, check.2, all, by rw [regs]; exact always, ?_, check.1⟩⟩,
              .moves lds running (by rw [after]; exact running') idle (by rw [after, leads, at_]; simp [shape]) (fun other => (other op dst addr data at_).elim)
              fun _ _ _ _ _ => by rw [after, all]; simp⟩
            · change Has _ lane (aimed code (_ + 1)).toList
              rw [aimed, at_]
              nofun
            · rw [regs]
              exact fun entry member => (List.mem_append.mp member).elim (fits.aimed entry) (fits.fixed entry)
          | regs _ fetch effect | wait _ fetch effect | barrier _ fetch effect | exit _ fetch effect =>
            obtain ⟨there, rfl⟩ := part fetch
            cases at_.symm.trans there
            cases (always _).symm.trans effect
  · obtain ⟨before, op', after, rest, result, member, left, regs, status, at_, allowed, equal⟩ := serves_takes acts serves
    rcases fits.pending with idle | ⟨-, pc, here, op, dst, addr, data, pending, queue, fetch, wait, all, effect, has, away⟩
    · rw [idle] at member; simp at member
    rw [all] at member
    obtain ⟨rfl, rfl, rfl⟩ : before = [] ∧ op' = pending ∧ after = [] := by
      cases before with
      | nil => obtain ⟨rfl, rfl⟩ := List.cons.inj member; exact ⟨rfl, rfl, rfl⟩
      | cons head tail => have := congrArg List.length member; simp at this
    obtain ⟨queue', pending', effect', calm, lands⟩ := atom_lands Group waves (r := ((run n).wave g i).regs) (space := .lds) (lane := lane) (addr := addr)
      (data := data) (compare := 0) (op := op) (dst := dst) fits.one rfl
    cases (effect 0).symm.trans (effect' 0)
    have landed := lands (run n) g i rest result allowed regs nofun
    have wave := complete_wave (run n) g i op' rest result
    rw [← equal] at wave landed
    have idle' : ((run (n + 1)).wave g i).outstanding = [] := by rw [wave]; exact left
    have running' : ((run (n + 1)).wave g i).status = .running := by rw [wave]; exact status.trans running
    have here' : ((run (n + 1)).wave g i).pc = pc + 1 := by rw [wave]; exact at_.trans here
    refine ⟨⟨fun other => by rw [landed.keeps.sameExec nofun]; exact fits.one other, fits.fixed.keep landed.keeps fun register member => ?_, ?_,
      .inl running', .inl idle'⟩, .lands ⟨here, here', fetch, has, by rw [all]; simp, idle', running, running', landed.step⟩⟩
    · cases dst with
      | none => cases member
      | some dst => cases List.mem_singleton.mp member; exact away
    · rw [here', aimed, fetch]
      nofun

/-! ### Runs -/

section Runs

variable {run : Nat → Machine Group waves} {g : Group} {i : Fin waves}

theorem fits_all (checked : ∀ pc, plain code held pc = true) (steps : Machine.Trace (listed code) run) (first : Fits code held lane ((run 0).wave g i)) (n : Nat) :
    Fits code held lane ((run n).wave g i) := by
  induction n with
  | zero => exact first
  | succ n before => exact (fits_turn checked steps before).1

/-- LDS changes only when an atomic instruction of a wave takes effect. -/
theorem lds_turn (checked : ∀ pc, plain code held pc = true) (steps : Machine.Trace (listed code) run) {n : Nat}
    (fits : ∀ i, Fits code held lane ((run n).wave g i)) : (run (n + 1)).lds g = (run n).lds g ∨
      ∃ i pc op dst addr data, Hit code held lane g i (run n) (run (n + 1)) pc op dst addr data := by
  rcases move_trace steps n with ⟨-, -, lds⟩ | ⟨_, _, _, _, -, -, -, -, -, -, lds⟩ | ⟨h, j, op, rest, result, allowed, after, taken, -⟩
  · exact .inl (by rw [lds])
  · exact .inl (by rw [lds])
  by_cases here : h = g
  swap
  · exact .inl (by rw [after, complete_lds, Function.update_of_ne (Ne.symm here)])
  subst here
  rcases (fits_turn checked steps (fits j)).2 with same | ⟨lds⟩ | ⟨lds⟩ | hit
  · have queue := (complete_queues (run n) h j op rest result).2
    rw [← after, same] at queue
    have size := taken.length_eq
    rw [queue, List.length_cons] at size
    omega
  · exact .inl (by rw [lds])
  · exact .inl (by rw [lds])
  · exact .inr ⟨j, _, _, _, _, _, hit⟩

/-- The wave stays inside of a set of addresses that no instruction of it leaves. -/
theorem stays_in (checked : ∀ pc, plain code held pc = true) (steps : Machine.Trace (listed code) run) (fits : ∀ n, Fits code held lane ((run n).wave g i))
    {inside : Nat → Prop} (closed : ∀ pc, inside pc → ∀ next ∈ leads code pc, inside next) {k n : Nat} (before : k ≤ n)
    (there : inside ((run k).wave g i).pc) : inside ((run n).wave g i).pc := by
  induction n, before using Nat.le_induction with
  | base => exact there
  | succ n _ step =>
    rcases (fits_turn checked steps (fits n)).2 with same | ⟨-, -, -, -, next, -⟩ | ⟨-, -, -, after⟩ | hit
    · rw [same]; exact step
    · exact closed _ step _ next
    · rw [after]; exact step
    · rw [hit.here', ← hit.here]; exact step

def isAtom (code : List Instr) (pc : Nat) : Bool :=
  match code[pc]?.bind shape with
  | some (.atom _ _ _ _) => true
  | _ => false

/-- The piece of code from `first` to `stop` is entered only at `first`, and not from an atomic instruction. -/
def Entered (code : List Instr) (first stop : Nat) : Prop :=
  ∀ pc < code.length, ∀ next ∈ leads code pc, first ≤ next → next < stop → first ≤ pc ∧ pc < stop ∨ next = first ∧ isAtom code pc = false

instance (first stop : Nat) : Decidable (Entered code first stop) := by unfold Entered; infer_instance

theorem leads_inside {pc next : Nat} (member : next ∈ leads code pc) : pc < code.length := by
  by_contra out
  rw [leads, List.getElem?_eq_none (by omega)] at member
  cases member

/-- A wave in such a piece has come to its first instruction before, and has been in it since. -/
theorem visit (checked : ∀ pc, plain code held pc = true) (steps : Machine.Trace (listed code) run) (fits : ∀ n, Fits code held lane ((run n).wave g i))
    {first stop : Nat} (entered : Entered code first stop)
    (start : first ≤ ((run 0).wave g i).pc → ((run 0).wave g i).pc < stop → Rests g i first (run 0)) (n : Nat)
    (low : first ≤ ((run n).wave g i).pc) (high : ((run n).wave g i).pc < stop) :
    ∃ from' ≤ n, Rests g i first (run from') ∧ ∀ m, from' ≤ m → m ≤ n → first ≤ ((run m).wave g i).pc ∧ ((run m).wave g i).pc < stop := by
  induction n with
  | zero => exact ⟨0, le_rfl, start low high, fun m _ last => by rw [Nat.le_zero.mp last]; exact ⟨low, high⟩⟩
  | succ n before =>
    have more (low' : first ≤ ((run n).wave g i).pc) (high' : ((run n).wave g i).pc < stop) : ∃ from' ≤ n + 1, Rests g i first (run from') ∧
        ∀ m, from' ≤ m → m ≤ n + 1 → first ≤ ((run m).wave g i).pc ∧ ((run m).wave g i).pc < stop := by
      obtain ⟨from', early, rests, all⟩ := before low' high'
      refine ⟨from', by omega, rests, fun m after last => ?_⟩
      rcases Nat.lt_or_ge n m with new | old
      · rw [show m = n + 1 by omega]
        exact ⟨low, high⟩
      · exact all m after old
    rcases (fits_turn checked steps (fits n)).2 with same | ⟨-, -, running', -, next, idle'⟩ | ⟨-, -, -, after⟩ | hit
    · rw [same] at low high; exact more low high
    · rcases entered _ (leads_inside next) _ next low high with ⟨low', high'⟩ | ⟨equal, calm⟩
      · exact more low' high'
      · refine ⟨n + 1, le_rfl, ⟨running', equal, idle' fun op dst addr data fetch => ?_⟩, fun m after last => by rw [show m = n + 1 by omega]; exact ⟨low, high⟩⟩
        rw [isAtom, fetch] at calm
        cases calm
    · rw [after] at low high; exact more low high
    · rw [hit.here', ← hit.here] at low high; exact more low high

theorem placed_get {part : List Instr} {pc stop : Nat} (placed : PlacedAt (listed code) pc part stop) :
    ∀ k instr, part[k]? = some instr → code[pc + k]? = some instr := by
  induction placed with
  | nil => exact fun _ _ found => by simp at found
  | @cons pc first size rest stop fetch _ ih =>
    intro k instr found
    obtain ⟨_, here, same⟩ := Option.map_eq_some_iff.mp fetch
    cases same
    cases k with
    | zero => simpa using here.trans (by simpa using found)
    | succ k => rw [show pc + (k + 1) = pc + 1 + k by omega]; exact ih k instr (by simpa using found)

theorem get_placed : ∀ {part : List Instr} {pc : Nat}, (∀ k < part.length, code[pc + k]? = part[k]?) → PlacedAt (listed code) pc part (pc + part.length)
  | [], pc, _ => .nil pc
  | instr :: part, pc, same => by
    have rest : PlacedAt (listed code) (pc + 1) part (pc + 1 + part.length) := get_placed fun k small => by
      have := same (k + 1) (by simp; omega)
      rw [show pc + 1 + k = pc + (k + 1) by omega, this]
      simp
    rw [List.length_cons, show pc + (part.length + 1) = pc + 1 + part.length by omega]
    exact .cons (size := 1) (by rw [listed, show code[pc]? = some instr by simpa using same 0 (by simp)]; rfl) rest

theorem listed_positive : Positive (listed code) := fun _ _ fetch => by
  obtain ⟨_, -, same⟩ := Option.map_eq_some_iff.mp fetch
  cases same
  exact Nat.one_pos

/-- A wave at the end of its code ends in a fair run. -/
theorem comes_to_end (checked : ∀ pc, plain code held pc = true) (steps : Machine.Trace (listed code) run) (fits : ∀ n, Fits code held lane ((run n).wave g i))
    (fair : Machine.Fair (listed code) run) {k pc : Nat} (stop : code[pc]? = some .endpgm) (rests : Rests g i pc (run k)) :
    ∃ n, ((run n).wave g i).status = .done := by
  have next : ∀ n, k ≤ n → Rests g i pc (run n) → Rests g i pc (run (n + 1)) ∨ ((run (n + 1)).wave g i).status = .done := fun n _ here => by
    rcases (fits_turn checked steps (fits n)).2 with same | ⟨-, -, -, -, next, -⟩ | ⟨-, -, -, after⟩ | hit
    · exact .inl ⟨by rw [same]; exact here.running, by rw [same]; exact here.pc, by rw [same]; exact here.idle⟩
    · rw [here.pc, leads, stop] at next; cases next
    · exact .inr (by rw [after])
    · exact (hit.pending here.idle).elim
  suffices all : ∃ n, k < n ∧ ((run n).wave g i).status = .done from let ⟨n, _, ended⟩ := all; ⟨n, ended⟩
  refine eventually fair (.issue g i) k (fun n => Rests g i pc (run n)) (fun n => ((run n).wave g i).status = .done) rests next
    (fun n _ here => ⟨_, _, .exit (instr := .endpgm) (size := 1) here.running (by rw [here.pc, listed, stop]; rfl) rfl here.idle, rfl⟩)
    fun n _ here acts => ?_
  obtain ⟨w, issue, equal⟩ := acts
  rw [equal, setWave_wave]
  cases issue with
  | exit => rfl
  | regs _ fetch effect | memory _ fetch effect | wait _ fetch effect | barrier _ fetch effect =>
    rw [here.pc, listed, stop] at fetch
    cases fetch
    cases effect

/-- Once all waves have ended, nothing changes. -/
theorem ended_for_good {run : Nat → Machine Unit waves} (steps : Machine.Trace (listed code) run)
    (fits : ∀ n i, Fits code held lane ((run n).wave () i)) (all : ∀ i, ∃ n, ((run n).wave () i).status = .done) :
    ∃ last, ∀ n, last ≤ n → run n = run last ∧ (run n).Finished ∧ ∀ m, ¬(run n).Step (listed code) m := by
  have idle {n i} (ended : ((run n).wave () i).status = .done) : ((run n).wave () i).outstanding = [] := by
    rcases (fits n i).status with running | ⟨-, idle, -⟩
    · rw [ended] at running; cases running
    · exact idle
  have stays {k n i} (before : k ≤ n) (ended : ((run k).wave () i).status = .done) : ((run n).wave () i).status = .done := by
    induction n, before using Nat.le_induction with
    | base => exact ended
    | succ n _ step => exact (steps n).elim (fun same => by rw [same]; exact step) fun next => by rw [done_stays next step (idle step)]; exact step
  choose when ended using all
  let last := Finset.univ.sup when
  have finished (n : Nat) (after : last ≤ n) : (run n).Finished := fun _ i => stays ((Finset.le_sup (Finset.mem_univ i)).trans after) (ended i)
  have stuck (n : Nat) (after : last ≤ n) (m : Machine Unit waves) : ¬(run n).Step (listed code) m := fun step => by
    have over := finished n after ()
    cases step with
    | issue g i issue =>
      have := issue.running
      rw [over i] at this
      cases this
    | completeVm g i head => have := idle (over i); simp [Wave.outstanding, head] at this
    | completeLgkm g i member | completeFlat g i member => have := idle (over i); simp [Wave.outstanding, member] at this
    | release g waiting => obtain ⟨i, waiting⟩ := waiting; rw [over i] at waiting; cases waiting
  refine ⟨last, fun n after => ⟨?_, finished n after, stuck n after⟩⟩
  induction n, after using Nat.le_induction with
  | base => rfl
  | succ n after same => exact ((steps n).resolve_right (stuck n after _)).trans same

end Runs

end AMDGPU.Lowering.Rows.Plain
