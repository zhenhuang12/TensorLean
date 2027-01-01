import AMDGPU.Reconstruct.NumberedRun
import AMDGPU.Reconstruct.PipelineRun

/-! A run that ends and meets the premises of `NumberedRunExpected`. -/

namespace AMDGPU.Lowering.Rows

namespace BarEnds

def words : WarpRegs := someRegs 0

def code : List Instr := words.leave 0 ++ [.endpgm]

def program : Program := fun pc => code[pc]?.map (·, 1)

/-- Lane 0 is active, and all VGPRs hold 0. -/
def regs : Regs where
  sgpr index := if index = execReg then 1 else 0
  vgpr _ := Vector.replicate 64 0
  scc := false

def launch : Machine Unit 1 where
  global _ := 0
  lds _ _ := 0
  wave _ _ := { regs, pc := 0 }

theorem placed : PlacedAt program 0 (words.leave 0) 4 :=
  .cons (size := 1) rfl (.cons (size := 1) rfl (.cons (size := 1) rfl (.cons (size := 1) rfl (.nil _))))

theorem ready : words.toWordRegs.Ready regs 0 := ⟨by decide, rfl⟩

/-- Each instruction of placed code is one of the program. -/
theorem fetched {whole list : List Instr} {pc stop : Nat} (placed : PlacedAt (fun pc => whole[pc]?.map (·, 1)) pc list stop) :
    ∀ instr ∈ list, instr ∈ whole := by
  generalize same : (fun pc : Nat => whole[pc]?.map (·, 1)) = program at placed
  induction placed with
  | nil => exact fun _ member => absurd member List.not_mem_nil
  | cons fetch _ ih =>
    intro other member
    rcases List.mem_cons.mp member with equal | member
    · rw [← same] at fetch
      obtain ⟨x, found, pair⟩ := Option.map_eq_some_iff.mp fetch
      have first : x = _ := congrArg Prod.fst pair
      subst equal first
      exact List.mem_of_getElem? found
    · exact ih other member

/-- The program has no arrival, whose first atomic operation adds 0. -/
theorem no_arrival {c : WarpRegs} {pc stop : Nat} (space : c.space = .lds) : ¬PlacedAt program pc (c.arrive 1 0) stop := fun placed => by
  have := fetched (whole := code) placed (.atomic .add (some c.value) (wordAddress .lds c.addr) c.blank 0) (by
    unfold WarpRegs.arrive WordRegs.load
    rw [space]
    simp)
  simp [code, words, someRegs, WarpRegs.leave, WordRegs.aim, waitAll] at this

/-- The code for the end stands only at the beginning. -/
theorem only_first {c : WarpRegs} {pc stop : Nat} (space : c.space = .lds) (placed : PlacedAt program pc (c.leave 0) stop) : pc = 0 := by
  unfold WarpRegs.leave WordRegs.aim at placed
  rw [space] at placed
  cases placed with
  | cons first rest =>
  cases rest with
  | cons second rest =>
  unfold program code at first second
  match pc with
  | 0 => rfl
  | 1 =>
    simp [words, someRegs, WarpRegs.leave, WordRegs.aim, waitAll] at first
    obtain ⟨-, rfl⟩ := first
    simp [words, someRegs, WarpRegs.leave, WordRegs.aim, waitAll] at second
  | 2 | 3 | 4 => simp [words, someRegs, WarpRegs.leave, WordRegs.aim, waitAll] at first
  | n + 5 => simp [words, someRegs, WarpRegs.leave, WordRegs.aim, waitAll] at first

/-- The word of the warp. -/
def word (m : Machine Unit 1) : Nat := ((m.lds ()).read 0).toNat

theorem launch_word : word launch = 0 := by
  simp [word, launch, Memory.read]

/-- The steps of the run. -/
theorem course : ∃ m₁ m₂ m₃ m₄ m₅ m₆ : Machine Unit 1, launch.Step program m₁ ∧ m₁.Step program m₂ ∧ m₂.Step program m₃ ∧ m₃.Step program m₄ ∧
    m₄.Step program m₅ ∧ m₅.Step program m₆ ∧ ((m₁.wave () 0).pc = 1 ∧ (m₁.wave () 0).outstanding = [] ∧ word m₁ = 0) ∧
    ((m₂.wave () 0).pc = 2 ∧ (m₂.wave () 0).outstanding = [] ∧ word m₂ = 0) ∧ ((m₃.wave () 0).pc = 3 ∧ word m₃ = 0) ∧
    ((m₄.wave () 0).pc = 3 ∧ (m₄.wave () 0).outstanding = []) ∧ ((m₅.wave () 0).pc = 4 ∧ (m₅.wave () 0).outstanding = []) ∧
    ((m₆.wave () 0).status = .done ∧ (m₆.wave () 0).outstanding = []) ∧
    (∀ m ∈ [m₁, m₂, m₃, m₄, m₅], (m.wave () 0).status = .running) := by
  obtain ⟨r₁, run₁, -, keeps₁⟩ := mov_literal words.value 1 regs
  obtain ⟨r₂, run₂, -, keeps₂⟩ := mov_literal words.addr (BitVec.ofNat 32 (words.place 0)) r₁
  cases run₁ with | @cons _ _ _ _ writes₁ effect₁ rest₁ =>
  cases rest₁
  cases run₂ with | @cons _ _ _ _ writes₂ effect₂ rest₂ =>
  cases rest₂
  let m₁ := launch.setWave () 0 { launch.wave () 0 with regs := regs.setAll writes₁, pc := 1 }
  have w₁ : m₁.wave () 0 = _ := setWave_wave ..
  have s₁ : launch.Step program m₁ := .issue () 0 (.regs (size := 1) rfl rfl (effect₁ _))
  let m₂ := m₁.setWave () 0 { m₁.wave () 0 with regs := (regs.setAll writes₁).setAll writes₂, pc := 2 }
  have w₂ : m₂.wave () 0 = _ := setWave_wave ..
  have s₂ : m₁.Step program m₂ := .issue () 0 (by
    have := Machine.Issue.regs (program := program) (w := m₁.wave () 0) (size := 1) (by rw [w₁]; rfl) (by rw [w₁]; rfl) (by rw [w₁]; exact effect₂ _)
    rwa [w₁] at this)
  have idle₂ : (m₂.wave () 0).outstanding = [] := by rw [w₂, w₁]; rfl
  obtain ⟨queue, op, effect₃, calm, -⟩ := atom_lands Unit 1 (r := (m₂.wave () 0).regs) (space := .lds) (lane := 0) (addr := words.addr) (data := words.value)
    (compare := 0) (op := .or) (dst := none) (fun other => by
      rw [w₂, keeps₂.sameExec (by simp), keeps₁.sameExec (by simp)]
      exact ready.one other) rfl
  let m₃ := m₂.setWave () 0 { (m₂.wave () 0).enqueue queue op with pc := 3 }
  have w₃ : m₃.wave () 0 = _ := setWave_wave ..
  have s₃ : m₂.Step program m₃ := .issue () 0 (by
    have := Machine.Issue.memory (program := program) (w := m₂.wave () 0) (size := 1) (by rw [w₂, w₁]; rfl) (by rw [w₂]; rfl) (effect₃ _)
    rwa [show (m₂.wave () 0).pc + 1 = 3 by rw [w₂]] at this)
  have out₃ : (m₃.wave () 0).outstanding = [op] := by
    have := idle₂
    rw [w₃]
    cases queue <;> simp_all [Wave.enqueue, Wave.outstanding]
  have run₃ : (m₃.wave () 0).status = .running := by
    rw [w₃]
    have : (m₂.wave () 0).status = .running := by rw [w₂, w₁]; rfl
    cases queue <;> exact this
  obtain ⟨agent, serves, can⟩ := Pipeline.serving (program := program) (w := m₃.wave () 0) (by rw [out₃]; simp) () (0 : Fin 1)
  obtain ⟨m₄, acts⟩ := can m₃ rfl
  have s₄ : m₃.Step program m₄ := serves_step acts serves
  obtain ⟨before, op', after, rest, result, all, left, -, status, pc, -, equal⟩ := serves_takes acts serves
  have w₄ : (m₄.wave () 0).pc = 3 ∧ (m₄.wave () 0).status = .running ∧ (m₄.wave () 0).outstanding = [] := by
    rw [equal, complete_wave]
    refine ⟨pc.trans (by rw [w₃]), status.trans run₃, left.trans ?_⟩
    have := congrArg List.length (out₃.symm.trans all)
    rw [List.length_append, List.length_cons, List.length_cons, List.length_nil] at this
    exact List.eq_nil_of_length_eq_zero (by rw [List.length_append]; omega)
  let m₅ := m₄.setWave () 0 { m₄.wave () 0 with pc := 4 }
  have w₅ : m₅.wave () 0 = _ := setWave_wave ..
  have empty {w : Wave} (idle : w.outstanding = []) : w.vm = [] ∧ w.lgkm = [] ∧ w.flat = [] := by
    simpa [Wave.outstanding, and_assoc] using idle
  have s₅ : m₄.Step program m₅ := .issue () 0 (by
    obtain ⟨vm, lgkm, flat⟩ := empty w₄.2.2
    have := Machine.Issue.wait (program := program) (w := m₄.wave () 0) (instr := waitAll) (size := 1) (vm := some 0) (lgkm := some 0) w₄.2.1 (by rw [w₄.1]; rfl) rfl
      (by simp [Wave.waited, vm, lgkm, flat])
    rwa [w₄.1] at this)
  let m₆ := m₅.setWave () 0 { m₅.wave () 0 with status := .done }
  have w₆ : m₆.wave () 0 = _ := setWave_wave ..
  have idle₅ : (m₅.wave () 0).outstanding = [] := by rw [w₅]; exact w₄.2.2
  have s₆ : m₅.Step program m₆ := .issue () 0 (.exit (instr := .endpgm) (size := 1) (by rw [w₅]; exact w₄.2.1) (by rw [w₅]; rfl) rfl idle₅)
  refine ⟨m₁, m₂, m₃, m₄, m₅, m₆, s₁, s₂, s₃, s₄, s₅, s₆, ⟨by rw [w₁], by rw [w₁]; rfl, launch_word⟩, ⟨by rw [w₂], idle₂, launch_word⟩, ⟨by rw [w₃], launch_word⟩,
    ⟨w₄.1, w₄.2.2⟩, ⟨by rw [w₅], idle₅⟩, ⟨by rw [w₆], by rw [w₆]; exact idle₅⟩, ?_⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨by rw [w₁]; rfl, by rw [w₂, w₁]; rfl, run₃, w₄.2.1, by rw [w₅]; exact w₄.2.1⟩

end BarEnds

open BarEnds in
theorem numbered_run_ends_expected : NumberedRunEndsExpected := by
  obtain ⟨m₁, m₂, m₃, m₄, m₅, m₆, s₁, s₂, s₃, s₄, s₅, s₆, ⟨pc₁, idle₁, word₁⟩, ⟨pc₂, idle₂, word₂⟩, ⟨pc₃, word₃⟩, ⟨pc₄, idle₄⟩, ⟨pc₅, idle₅⟩,
    ⟨done₆, idle₆⟩, running⟩ := course
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at running
  obtain ⟨run₁, run₂, run₃, run₄, run₅⟩ := running
  let run (n : Nat) : Machine Unit 1 := match n with
    | 0 => launch | 1 => m₁ | 2 => m₂ | 3 => m₃ | 4 => m₄ | 5 => m₅ | _ + 6 => m₆
  have at_ : words.At 0 := someRegs_at 0
  have rests : Rests () 0 0 (run 0) := ⟨rfl, rfl, rfl⟩
  have one : ∀ warp < 1, warp = 0 := fun warp small => by omega
  have stuck : ∀ m, ¬m₆.Step program m := fun m step => by
    have idle : ∀ i, (m₆.wave () i).status = .done ∧ (m₆.wave () i).outstanding = [] := fun i => by rw [Subsingleton.elim i 0]; exact ⟨done₆, idle₆⟩
    cases step with
    | issue g i issue =>
      have : (m₆.wave g i).status = .running := by cases issue <;> assumption
      rw [(idle i).1] at this
      cases this
    | completeVm g i head => have := (idle i).2; simp [Wave.outstanding, head] at this
    | completeLgkm g i member | completeFlat g i member => have := (idle i).2; simp [Wave.outstanding, member] at this
    | release g waiting => obtain ⟨i, waiting⟩ := waiting; rw [(idle i).1] at waiting; cases waiting
  have steps : Machine.Trace program run := fun k => match k with
    | 0 => .inr s₁ | 1 => .inr s₂ | 2 => .inr s₃ | 3 => .inr s₄ | 4 => .inr s₅ | 5 => .inr s₆ | _ + 6 => .inl rfl
  have inside : InCode program run () 0 0 (·.leave 0) 0 3 := by
    refine ⟨words, 0, 4, 0, at_, placed, rests, ready, by omega, fun b low high there => ?_⟩
    have := there.pc
    match b with
    | 1 => exact absurd (pc₁.symm.trans this) (by decide)
    | 2 => exact absurd (pc₂.symm.trans this) (by decide)
    | 3 => exact absurd (pc₃.symm.trans this) (by decide)
    | 0 | _ + 4 => omega
  refine ⟨program, run, fun _ => 0, ⟨steps, ?_, by decide, by decide, fun a small b small' _ => (one a small).trans (one b small').symm, ?_, ?_, ?_, ?_⟩,
    ⟨fun _ _ => nofun, fun _ _ => rfl, fun _ _ _ _ => nofun⟩, ?_, 6, ?_⟩
  · intro pc entry fetch
    obtain ⟨_, -, same⟩ := Option.map_eq_some_iff.mp fetch
    cases same
    exact Nat.one_pos
  · intro warp small
    cases one warp small
    exact launch_word
  · intro n i op member warp small
    cases one warp small
    cases Subsingleton.elim i 0
    match n with
    | 3 => exact .inr ⟨rfl, 0, .inr inside⟩
    | 0 => cases member
    | 1 => rw [show run 1 = m₁ from rfl, idle₁] at member; cases member
    | 2 => rw [show run 2 = m₂ from rfl, idle₂] at member; cases member
    | 4 => rw [show run 4 = m₄ from rfl, idle₄] at member; cases member
    | 5 => rw [show run 5 = m₅ from rfl, idle₅] at member; cases member
    | _ + 6 => change op ∈ (m₆.wave () 0).outstanding at member; rw [idle₆] at member; cases member
  · intro n warp small visit
    cases one warp small
    rcases visit with ⟨c, pc, stop, lane, at', here, rests', -⟩ | ⟨c, pc, stop, lane, at', here, rests', -⟩
    · exact (no_arrival at'.space here).elim
    have first := only_first at'.space here
    have := rests'.pc
    match n with
    | 0 => exact congrArg (· % 2) launch_word
    | 1 => exact absurd (pc₁.symm.trans (this.trans first)) (by decide)
    | 2 => exact absurd (pc₂.symm.trans (this.trans first)) (by decide)
    | 3 => exact absurd (pc₃.symm.trans (this.trans first)) (by decide)
    | 4 => exact absurd (pc₄.symm.trans (this.trans first)) (by decide)
    | 5 => exact absurd (pc₅.symm.trans (this.trans first)) (by decide)
    | _ + 6 => exact absurd (done₆.symm.trans rests'.running) (by decide)
  · intro n warp small _
    cases one warp small
    exact ⟨words, 0, 4, 1, 0, 0, at_, placed, rfl, Nat.zero_le _, rests, ready⟩
  · intro agent from' able
    obtain ⟨m, acts⟩ := able (from' + 6) (by omega)
    exact (stuck m ((Machine.agent_expected _ _ _ _ _).mpr ⟨agent, acts⟩)).elim
  · intro n late
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' late
    exact ⟨rfl, fun g i => by rw [Subsingleton.elim i 0]; exact done₆, stuck⟩

end AMDGPU.Lowering.Rows
