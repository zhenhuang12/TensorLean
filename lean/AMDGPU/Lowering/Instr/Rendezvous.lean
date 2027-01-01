import AMDGPU.Lowering.Instr.RendezvousSpec
import AMDGPU.Lowering.Instr.Sites
import AMDGPU.Lowering.Instr.ReturnRow
import AMDGPU.Lowering.Instr.WarpWords
import AMDGPU.Lowering.Instr.ArriveRow
import AMDGPU.Lowering.Instr.SiteRows

/-! Proofs for the meeting of a `.sync` collective. -/

namespace AMDGPU.Lowering.Rows

open Instr (wellSpaced maxStates)

theorem collect_go {Op : Type} [DecidableEq Op] (elect : Bool) (op : Op) (members : Word) (lanes : Fin 32 → LaneAt Op) :
    ∀ (rest before found : List (Fin 32)), Verdict.collect elect op members lanes rest before = .go found ↔
      (∀ other ∈ rest, members.getLsbD other = true → lanes other = .waiting op members ∨ lanes other = .exited ∧ elect = false) ∧
      found = before ++ rest.filter fun other : Fin 32 => members.getLsbD other && decide (lanes other = .waiting op members) := by
  intro rest
  induction rest with
  | nil => intro before found; simp [Verdict.collect, eq_comm (a := found)]
  | cons lane rest ih =>
    intro before found
    unfold Verdict.collect
    cases named : members.getLsbD lane with
    | false => simp [ih, named, -BitVec.getLsbD_eq_getElem]
    | true =>
      cases state : lanes lane with
      | absent => simp [-BitVec.getLsbD_eq_getElem, named, state]
      | busy => simp [-BitVec.getLsbD_eq_getElem, named, state]
      | exited => cases elect <;> simp [-BitVec.getLsbD_eq_getElem, ih, named, state]
      | waiting op' members' =>
        by_cases same : op' = op
        · by_cases same' : members' = members
          · subst same same'
            simp [-BitVec.getLsbD_eq_getElem, ih, named, state]
          · simp [-BitVec.getLsbD_eq_getElem, named, state, same, same']
        · simp [-BitVec.getLsbD_eq_getElem, named, state, same]

theorem verdict_expected : VerdictExpected := by
  intro Op _ elect lanes lane op members waits found
  unfold verdict
  rw [waits]
  dsimp only
  cases named : members.getLsbD lane <;> simp [collect_go, -BitVec.getLsbD_eq_getElem]

/-! ### The gate -/

theorem bits_low (r : Regs) (low : Nat) (lane : Fin 64) (half : lane.val < 32) : r.mask low lane = (r.sgpr low).getLsbD lane :=
  (mask_low r low ⟨lane, half⟩).symm

theorem bits_high (r : Regs) (low : Nat) (lane : Fin 64) (half : ¬lane.val < 32) : r.mask low lane = (r.sgpr (low + 1)).getLsbD (lane.val - 32) := by
  rw [show (r.sgpr (low + 1)).getLsbD (lane.val - 32) = _ from mask_high r low ⟨lane.val - 32, by omega⟩]
  congr 1; exact Fin.ext (by simp only; omega)

/-- All bits of `dst` say whether `src` is zero. -/
theorem zero_word (r : Regs) (dst src : Nat) : ∃ r', Run [.scmpEqU32 (.reg src) (.lit 0), .scselect32 dst (.lit (-1)) (.lit 0)] r r' ∧
    (∀ bit < 32, (r'.sgpr dst).getLsbD bit = decide (r.sgpr src = 0)) ∧ Keeps r r' [] [dst] := by
  refine ⟨_, .cons (fun _ => rfl) (run_single fun _ => rfl), fun bit small => ?_, fun _ _ => rfl, fun index outside => ?_⟩
  · simp only [setAll_cons, setAll_nil, sgpr_set_s, scc_set_scc, ite_eq_left, Regs.ssrc]
    by_cases zero : r.sgpr src = 0
    · have ones : ∀ bit < 32, (BitVec.allOnes 32).getLsbD bit = true := by decide
      simpa [zero] using ones bit small
    · have other : r.sgpr src ≠ 0#32 := zero
      simp [other]
  · simp only [List.mem_singleton] at outside
    simp [outside]

/-- A half of a pair is zero if it has no lane of this warp. -/
theorem half_zero (r : Regs) (low : Nat) (lane : Fin 64) : r.sgpr (if lane.val < 32 then low else low + 1) = 0 ↔
    ∀ other : Fin 64, other.val / 32 = lane.val / 32 → r.mask low other = false := by
  constructor
  · intro zero other near
    by_cases half : other.val < 32
    · rw [bits_low r low other half]
      rw [ite_eq_left (by omega)] at zero
      simp [zero]
    · rw [bits_high r low other half]
      rw [ite_eq_right (by omega)] at zero
      simp [zero]
  · intro none
    refine BitVec.eq_of_getLsbD_eq fun bit small => ?_
    rw [show BitVec.getLsbD (0 : Word) bit = false from BitVec.getLsbD_zero]
    split
    · rename_i half
      rw [← none ⟨bit, by omega⟩ (by simp only; omega), bits_low r low _ small]
    · rename_i half
      rw [← none ⟨bit + 32, by omega⟩ (by simp only; omega), bits_high r low _ (by simp only; omega)]
      simp

theorem mem_gateRegs (t index : Nat) : index ∈ gateRegs t ↔ t ≤ index ∧ index < t + 6 := by
  simp only [gateRegs, List.mem_map, List.mem_range]
  exact ⟨by rintro ⟨offset, small, rfl⟩; omega, fun bounds => ⟨index - t, by omega, by omega⟩⟩

theorem Keeps.both {a b c : Regs} {list : List Nat} (first : Keeps a b [] list) (second : Keeps b c [] list) : Keeps a c [] list :=
  ⟨fun index outside => (second.1 index outside).trans (first.1 index outside), fun index outside => (second.2 index outside).trans (first.2 index outside)⟩

theorem Keeps.temporary {a b : Regs} {t : Nat} {list : List Nat} (keeps : Keeps a b [] list) (inside : ∀ index ∈ list, t ≤ index ∧ index < t + 6) :
    Keeps a b [] (gateRegs t) := keeps.mono (by simp) fun index member => (mem_gateRegs t index).mpr (inside index member)

theorem Keeps.gate {a b : Regs} {t low : Nat} (keeps : Keeps a b [] (gateRegs t)) (apart : low + 1 < t ∨ t + 6 ≤ low) (lane : Fin 64) :
    b.mask low lane = a.mask low lane := by
  refine keeps.sameMask low (fun member => ?_) (fun member => ?_) lane <;> have := (mem_gateRegs t _).mp member <;> omega

local macro "in_gate" : term => `(by
  intro index member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  omega)

/-- The lanes that are missing, or too many. -/
theorem gate_missing (r : Regs) (t key passed : Nat) (some_ : ∃ lane : Fin 64, r.exec[lane] = true) (below : t + 6 ≤ execReg)
    (apart : passed + 1 < t ∨ t + 6 ≤ passed) :
    ∃ (r' : Regs) (first : Fin 64), Run [.readfirstlane t key, .smov (t + 1) (.reg t), .sop64 .andn2 (t + 2) (.reg t) (.reg passed),
        .sop64 .xor (t + 2) (.reg (t + 2)) (.reg execReg)] r r' ∧ r.exec[first] = true ∧
      (∀ other, r'.mask (t + 2) other = ((((r.vgpr key)[first]).getLsbD (other.val % 32) && !r.mask passed other) != r.exec[other])) ∧ Keeps r r' [] (gateRegs t) := by
  obtain ⟨r₁, first, run₁, firstOn, word₁, keeps₁⟩ := first_lane r t key some_
  have word₂ : (r₁.setAll [.s (t + 1) (r₁.sgpr t)]).sgpr t = r₁.sgpr t ∧ (r₁.setAll [.s (t + 1) (r₁.sgpr t)]).sgpr (t + 1) = r₁.sgpr t := by simp
  have run₂ : Run [.smov (t + 1) (.reg t)] r₁ (r₁.setAll [.s (t + 1) (r₁.sgpr t)]) := run_single fun _ => rfl
  have keeps₂ : Keeps r₁ (r₁.setAll [.s (t + 1) (r₁.sgpr t)]) [] [t + 1] := ⟨fun _ _ => rfl, fun index outside => by
    simp only [List.mem_singleton] at outside; simp [outside]⟩
  generalize r₁.setAll [.s (t + 1) (r₁.sgpr t)] = r₂ at word₂ run₂ keeps₂
  obtain ⟨r₃, run₃, mask₃, keeps₃⟩ := mask_pair r₂ .andn2 (t + 2) t passed
  obtain ⟨r₄, run₄, mask₄, keeps₄⟩ := mask_pair r₃ .xor (t + 2) (t + 2) execReg
  have near₂ : Keeps r r₂ [] (gateRegs t) := (keeps₁.temporary in_gate).both (keeps₂.temporary in_gate)
  have near₃ : Keeps r r₃ [] (gateRegs t) := near₂.both (keeps₃.temporary in_gate)
  refine ⟨r₄, first, ((run₁.append run₂).append run₃).append run₄, firstOn, fun other => ?_, near₃.both (keeps₄.temporary in_gate)⟩
  have all : r₂.mask t other = ((r.vgpr key)[first]).getLsbD (other.val % 32) := by
    by_cases half : other.val < 32
    · rw [bits_low r₂ t other half, word₂.1, word₁, Nat.mod_eq_of_lt half]
    · rw [bits_high r₂ t other half, word₂.2, word₁, show other.val - 32 = other.val % 32 by omega]
  have named : r₃.mask (t + 2) other = (r₂.mask t other && !r₂.mask passed other) := by
    rw [mask₃]
    simp only [SOp64.eval, Regs.mask, BitVec.getLsbD_and, BitVec.getLsbD_not, other.isLt, decide_true, Bool.true_and]
  have last : r₄.mask (t + 2) other = (r₃.mask (t + 2) other != r₃.mask execReg other) := by
    rw [mask₄]
    simp only [SOp64.eval, Ops.sXorB64, Regs.mask, BitVec.getLsbD_xor]
  rw [last, named, all, near₂.gate apart, near₃.gate (low := execReg) (.inr below), exec_mask]

/-- Whole warps of a pair without lanes. -/
theorem gate_whole (r : Regs) (t : Nat) : ∃ r', Run [.scmpEqU32 (.reg (t + 2)) (.lit 0), .scselect32 (t + 4) (.lit (-1)) (.lit 0),
      .scmpEqU32 (.reg (t + 2 + 1)) (.lit 0), .scselect32 (t + 4 + 1) (.lit (-1)) (.lit 0)] r r' ∧
    (∀ lane : Fin 64, r'.mask (t + 4) lane = decide (∀ other : Fin 64, other.val / 32 = lane.val / 32 → r.mask (t + 2) other = false)) ∧
    Keeps r r' [] (gateRegs t) := by
  obtain ⟨r₁, run₁, word₁, keeps₁⟩ := zero_word r (t + 4) (t + 2)
  obtain ⟨r₂, run₂, word₂, keeps₂⟩ := zero_word r₁ (t + 4 + 1) (t + 2 + 1)
  refine ⟨r₂, run₁.append run₂, fun lane => ?_, (keeps₁.temporary in_gate).both (keeps₂.temporary in_gate)⟩
  have zero := half_zero r (t + 2) lane
  by_cases half : lane.val < 32
  · rw [ite_eq_left half] at zero
    rw [bits_low r₂ _ lane half, keeps₂.2 (t + 4) (by simp), word₁ _ half]
    exact decide_eq_decide.mpr zero
  · rw [ite_eq_right half] at zero
    rw [bits_high r₂ _ lane half, word₂ _ (by omega), keeps₁.2 (t + 2 + 1) (by simp)]
    exact decide_eq_decide.mpr zero

/-- Put the lanes of `t + 4` into `open_`, for the active lanes. -/
theorem gate_merge (r : Regs) (t open_ : Nat) (below : t + 6 ≤ execReg) (openLow : open_ + 1 < execReg) (apart : open_ + 1 < t ∨ t + 6 ≤ open_) :
    ∃ r', Run [.sop64 .andn2 open_ (.reg open_) (.reg execReg), .sop64 .andn2 (t + 2) (.reg execReg) (.reg (t + 4)),
      .sop64 .andn2 (t + 2) (.reg execReg) (.reg (t + 2)), .sop64 .or open_ (.reg open_) (.reg (t + 2))] r r' ∧
    (∀ lane : Fin 64, r'.mask open_ lane = if r.exec[lane] then r.mask (t + 4) lane else r.mask open_ lane) ∧
    Keeps r r' [] (open_ :: (open_ + 1) :: gateRegs t) := by
  obtain ⟨r₁, run₁, mask₁, -, keeps₁⟩ := without_lanes r open_ open_ execReg
  obtain ⟨r₂, run₂, mask₂, -, keeps₂⟩ := without_lanes r₁ (t + 2) execReg (t + 4)
  obtain ⟨r₃, run₃, mask₃, -, keeps₃⟩ := without_lanes r₂ (t + 2) execReg (t + 2)
  obtain ⟨r₄, run₄, mask₄, keeps₄⟩ := mask_pair r₃ .or open_ open_ (t + 2)
  have near₂ := keeps₂.temporary (t := t) in_gate
  have near₃ := near₂.both (keeps₃.temporary (t := t) in_gate)
  have out (low : Nat) (away : low + 1 < open_ ∨ open_ + 1 < low) (lane : Fin 64) : r₁.mask low lane = r.mask low lane := by
    refine keeps₁.sameMask low ?_ ?_ lane <;> simp only [List.mem_cons, List.not_mem_nil, or_false] <;> omega
  refine ⟨r₄, ((run₁.append run₂).append run₃).append run₄, fun lane => ?_, ?_⟩
  · have last : r₄.mask open_ lane = (r₃.mask open_ lane || r₃.mask (t + 2) lane) := by
      rw [mask₄]
      simp only [SOp64.eval, Regs.mask, BitVec.getLsbD_or]
    rw [last, mask₃, mask₂, near₃.gate apart, near₂.gate (low := execReg) (.inr below), mask₁, out execReg (.inr openLow), out (t + 4) (by omega), ← exec_mask]
    cases r.exec[lane] <;> simp
  · refine ((keeps₁.append near₃).append keeps₄).mono (by simp) fun index member => ?_
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member ⊢
    tauto

theorem gate_lanes (r : Regs) (t key passed open_ : Nat) (some_ : ∃ lane : Fin 64, r.exec[lane] = true) (below : t + 6 ≤ execReg)
    (openLow : open_ + 1 < execReg) (apart₁ : passed + 1 < t ∨ t + 6 ≤ passed) (apart₂ : open_ + 1 < t ∨ t + 6 ≤ open_) :
    ∃ (r' : Regs) (first : Fin 64), Run (gateCode t key passed open_) r r' ∧ r.exec[first] = true ∧
      (∀ lane : Fin 64, r'.mask open_ lane = if r.exec[lane] then
        decide (∀ other : Fin 64, other.val / 32 = lane.val / 32 → r.exec[other] = (((r.vgpr key)[first]).getLsbD (other.val % 32) && !r.mask passed other))
        else r.mask open_ lane) ∧ Keeps r r' [] (open_ :: (open_ + 1) :: gateRegs t) := by
  obtain ⟨r₁, first, run₁, firstOn, missing, keeps₁⟩ := gate_missing r t key passed some_ below apart₁
  obtain ⟨r₂, run₂, whole, keeps₂⟩ := gate_whole r₁ t
  obtain ⟨r₃, run₃, merged, keeps₃⟩ := gate_merge r₂ t open_ below openLow apart₂
  have near := keeps₁.both keeps₂
  have run : Run (gateCode t key passed open_) r r₃ := (run₁.append run₂).append run₃
  refine ⟨r₃, first, run, firstOn, fun lane => ?_, (near.append keeps₃).mono (by simp) (by simp)⟩
  rw [merged, whole, near.gate apart₂, exec_mask r₂, near.gate (low := execReg) (.inr below), ← exec_mask]
  cases r.exec[lane] with
  | false => simp only [Bool.false_eq_true, ite_false]
  | true =>
    simp only [ite_true]
    refine decide_eq_decide.mpr (forall_congr' fun other => imp_congr_right fun _ => ?_)
    rw [missing, bne_eq_false_iff_eq]
    exact ⟨Eq.symm, Eq.symm⟩

theorem gate_expected : GateExpected := by
  intro s t key passed open_ members over free below apart passedLoop passedLow passedApart openLoop openLow openApart pairs
  refine ⟨fun r ready some_ => ?_, by simp, fun index member => ?_, fun r r' keeps ready => ⟨fun lane => ?_, fun lane => ?_⟩, fun r r' keeps => funext fun lane => ?_⟩
  · obtain ⟨r', first, run, firstOn, result, keeps⟩ := gate_lanes r t key passed open_ some_ below openLow passedApart openApart
    refine ⟨r', run, ⟨fun lane => ?_, fun lane => ?_⟩, fun lane on uniform => ?_, fun lane off => ?_, keeps⟩
    · rw [keeps.1 key (by simp)]; exact ready.1 lane
    · rw [← ready.2 lane]
      refine keeps.sameMask passed ?_ ?_ lane <;> simp only [List.mem_cons, mem_gateRegs] <;> omega
    · dsimp only at on uniform ⊢
      rw [result lane, ite_eq_left on, decide_eq_true_iff, ready.1 first, uniform first firstOn]
      simp only [ready.2]
      exact Iff.rfl
    · rw [result lane, off]; rfl
  · have := (mem_controlRegs s index).mp member
    unfold pairApart at openLoop
    simp only [List.mem_cons, mem_gateRegs, not_or]
    omega
  · rw [keeps.1 key (by simp)]; exact ready.1 lane
  · rw [control_mask s passed passedLoop passedLow r r' keeps]; exact ready.2 lane
  · exact control_mask s open_ openLoop openLow r r' keeps lane

/-! ### Walks in an execution -/

section Execution

variable {Group : Type} [DecidableEq Group] {waves : Nat} {program : Program} {g : Group} {i : Fin waves} {own : Space → Nat → Prop}

theorem same_idle_wave {a b : Wave} (regs : a.regs = b.regs) (pc : a.pc = b.pc) (status : a.status = b.status) (idle : a.outstanding = []) (idle' : b.outstanding = []) :
    a = b := by
  obtain ⟨_, _, _, vm, lgkm, flat⟩ := a
  obtain ⟨_, _, _, vm', lgkm', flat'⟩ := b
  simp only [Wave.outstanding, List.append_eq_nil_iff] at idle idle'
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := idle
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := idle'
  cases regs; cases pc; cases status
  rfl

/-- A wave that does not run issues nothing. -/
theorem Walk.stopped {w w' : Wave} {list : List Instr} (walk : Walk program w list w') (stopped : w.status ≠ .running) : w' = w := by
  cases walk with
  | nil => rfl
  | cons _ issue _ => exact absurd issue.running stopped

/-- Operations stay outstanding in a walk. -/
theorem Walk.outstanding {w w' : Wave} {list : List Instr} (walk : Walk program w list w') (none : w'.outstanding = []) : w.outstanding = [] := by
  induction walk with
  | nil => exact none
  | cons _ issue _ ih =>
    have := ih none
    cases issue with
    | regs | wait | barrier | exit => exact this
    | @memory _ _ queue op =>
      cases queue <;> simp [Wave.enqueue, Wave.outstanding] at this

theorem Reaches.wait {start : Machine Group waves} {pc size : Nat} {instr : Instr} {vm lgkm : Option Nat} (rests : Rests g i pc start)
    (fetch : program pc = some (instr, size)) (effect : instr.effect (start.wave g i).regs (pc + size) = .wait vm lgkm) :
    Reaches program g i own start 1 (pc + size) fun m => (m.wave g i).regs = (start.wave g i).regs := by
  have quiet := fun {m} (run : Among program g i own start 0 m) => run.quiet rfl rests.running rests.idle
  have waited : (start.wave g i).waited vm lgkm := by
    obtain ⟨⟨none, none'⟩, none''⟩ : ((start.wave g i).vm = [] ∧ (start.wave g i).lgkm = []) ∧ (start.wave g i).flat = [] := by
      simpa [Wave.outstanding, and_assoc] using rests.idle
    exact ⟨fun count _ => by simp [none], fun count _ => by simp [none'], fun _ _ => none''⟩
  refine ⟨fun issued m run enough => ?_, fun issued m run few => ?_⟩
  · obtain ⟨mid, w, before, issue, rest⟩ := run.first enough
    obtain ⟨wave, same⟩ := quiet before
    have w_eq : w = { start.wave g i with pc := pc + size } := by
      rw [wave] at issue
      cases issue with
      | wait _ fetch' effect' =>
        rw [rests.pc] at fetch' ⊢
        cases fetch.symm.trans fetch'
        rfl
      | memory _ fetch' effect' | regs _ fetch' effect' | barrier _ fetch' effect' | exit _ fetch' effect' =>
        rw [rests.pc] at fetch' effect'
        cases fetch.symm.trans fetch'
        cases effect.symm.trans effect'
    subst w_eq
    refine ⟨_, before.issue issue, rest, ⟨?_, ?_, ?_⟩, ?_⟩ <;> rw [setWave_wave]
    · exact rests.running
    · exact rests.idle
  · cases Nat.lt_one_iff.mp few
    obtain ⟨wave, -⟩ := quiet run
    exact ⟨_, .issue .start (.wait (wave ▸ rests.running) (by rw [wave, rests.pc]; exact fetch)
      (by rw [wave, rests.pc]; exact effect) (wave ▸ waited))⟩

theorem walk_reaches_expected : WalkReachesExpected Group waves := by
  intro program g i own start list w rests walk
  generalize here : start.wave g i = first at rests walk
  induction walk generalizing start with
  | nil first =>
    rintro - -
    exact .stay rests (by rw [here])
  | @cons first second last instr size list fetch issue rest ih =>
    intro running idle
    have idle' := rest.outstanding idle
    rw [List.length_cons, Nat.add_comm]
    cases issue with
    | regs _ fetch' effect =>
      cases fetch.symm.trans fetch'
      refine (Reaches.regs rests fetch (by rw [here]; exact effect)).append fun mid _ rests' after => ?_
      have wave := same_idle_wave (after.regs.trans (by rw [here])) rests'.pc (rests'.running.trans (here ▸ rests.running).symm) rests'.idle idle'
      exact ih mid wave rests' running idle
    | wait _ fetch' effect =>
      cases fetch.symm.trans fetch'
      refine (Reaches.wait rests fetch (by rw [here]; exact effect)).append fun mid _ rests' regs => ?_
      have wave := same_idle_wave (regs.trans (by rw [here])) rests'.pc (rests'.running.trans (here ▸ rests.running).symm) rests'.idle idle'
      exact ih mid wave rests' running idle
    | memory _ _ _ => rename_i queue op _ _ _; cases queue <;> simp [Wave.enqueue, Wave.outstanding] at idle'
    | barrier | exit =>
      rw [rest.stopped (by simp)] at running
      cases running

/-! ### The row -/

/-- The rule of PTX at a lane of the wave. -/
theorem verdict_at {Op : Type} [DecidableEq Op] (elect : Bool) (state : Fin 64 → LaneAt Op) (lane : Fin 64) (op : Op) (members : Word)
    (waits : state lane = .waiting op members) (found : List (Fin 32)) : verdictAt elect state lane = .go found ↔ members.getLsbD (lane.val % 32) = true ∧
      (∀ other : Fin 64, other.val / 32 = lane.val / 32 → members.getLsbD (other.val % 32) = true → state other = .waiting op members ∨ state other = .exited ∧ elect = false) ∧
      found = (List.finRange 32).filter fun l : Fin 32 => members.getLsbD l && decide (state ⟨lane.val / 32 * 32 + l.val, by omega⟩ = .waiting op members) := by
  have self : (⟨lane.val / 32 * 32 + lane.val % 32, by omega⟩ : Fin 64) = lane := Fin.ext (by simp only; omega)
  unfold verdictAt
  rw [verdict_expected Op elect _ _ op members (by rw [self]; exact waits)]
  refine and_congr Iff.rfl (and_congr ⟨fun all other near named => ?_, fun all l named => ?_⟩ Iff.rfl)
  · have := all ⟨other.val % 32, by omega⟩ named
    rwa [show (⟨lane.val / 32 * 32 + other.val % 32, by omega⟩ : Fin 64) = other from Fin.ext (by simp only; omega)] at this
  · refine all ⟨lane.val / 32 * 32 + l.val, by omega⟩ (by simp only; omega) ?_
    rw [show (lane.val / 32 * 32 + l.val) % 32 = l.val by omega]
    exact named

/-- What the gate finds is the rule of PTX. -/
theorem complete_go {Op : Type} [DecidableEq Op] {elect : Bool} {op : Op} {state : Fin 64 → LaneAt Op} {active over : Fin 64 → Bool} {lane : Fin 64} {members : Word}
    (waits : state lane = .waiting op members) (acts : ∀ other, active other = true ↔ state other = .waiting op members)
    (passes : ∀ other, over other = true ↔ state other = .exited ∧ elect = false) :
    Complete active over members lane ↔
      ∀ other : Fin 64, other.val / 32 = lane.val / 32 → state other = state lane → ∃ found, verdictAt elect state other = .go found := by
  constructor
  · intro complete other near same
    rw [waits] at same
    refine ⟨_, (verdict_at elect state other op members same _).mpr ⟨?_, fun third close named => ?_, rfl⟩⟩
    · have := complete other near
      rw [(acts other).mpr same] at this
      exact (Bool.and_eq_true_iff.mp this.symm).1
    · have := complete third (close.trans near)
      rw [named, Bool.true_and] at this
      cases passed : over third with
      | true => exact .inr ((passes third).mp passed)
      | false => rw [passed] at this; exact .inl ((acts third).mp this)
  · intro go other near
    cases on : active other with
    | true =>
      have same := (acts other).mp on
      obtain ⟨found, goes⟩ := go other near (same.trans waits.symm)
      have out : over other = false := by
        by_contra set
        have := ((passes other).mp (by simpa using set)).1
        rw [same] at this; cases this
      rw [((verdict_at elect state other op members same found).mp goes).1, out]; rfl
    | false =>
      obtain ⟨found, goes⟩ := go lane rfl rfl
      cases named : members.getLsbD (other.val % 32) with
      | false => rfl
      | true =>
        rcases ((verdict_at elect state lane op members waits found).mp goes).2.1 other near named with same | gone
        · rw [(acts other).mpr same] at on; cases on
        · rw [(passes other).mpr gone]; rfl

theorem gate_family {sites : List SyncSite} {regs : MeetingRegs} {t passed open_ : Nat} (fits : RendezvousFits sites regs t passed open_) :
    RowFamily (Value := (Fin 64 → Word) × (Fin 64 → Bool)) regs.s regs.c (gateCode t regs.c passed (regs.q + 2)) [] (gateSregs regs t)
      (fun value r => (∀ lane : Fin 64, (r.vgpr regs.c)[lane] = value.1 lane) ∧ ∀ lane, r.mask passed lane = value.2 lane) (fun r lane => r.mask (regs.q + 2) lane)
      fun value => gateResult value.1 value.2 :=
  ⟨fun value => gate_expected regs.s t regs.c passed (regs.q + 2) value.1 value.2 fits.low.1 fits.low.2.1 fits.temporary fits.passed.1 fits.low.2.2.2 fits.passed.2.1
    fits.result.1 (by have := fits.low.2.2.1; omega) (by have := fits.result.2; omega) (by have := fits.passed.2.2.1; omega),
    fun r => ⟨(fun lane => (r.vgpr regs.c)[lane], fun lane => r.mask passed lane), fun _ => rfl, fun _ => rfl⟩⟩

theorem gate_moved {sites : List SyncSite} {regs : MeetingRegs} {open_ index : Nat}
    (member : index ∈ movedRegs ((gateSites sites regs open_).map Site.gather ++ (gateSites sites regs open_).map Site.scatter) regs.scratch) :
    index ∈ [open_, open_ + 1, regs.scratch, regs.scratch + 1, execReg, execReg + 1] := by
  rcases movedRegs_mem.mp member with ⟨moves, inside, pair⟩ | rest
  · rcases List.mem_append.mp inside with inside | inside <;> obtain ⟨_, known, rfl⟩ := List.mem_map.mp inside <;> obtain ⟨sync, -, rfl⟩ := List.mem_map.mp known
    · simp [SyncSite.gate, SyncSite.site, Moves.pairs, pairRegs] at pair
    · simp only [SyncSite.gate, SyncSite.site, Moves.pairs, pairRegs, Option.toList_some, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_cons, List.not_mem_nil, or_false] at pair ⊢
      omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at rest ⊢
    omega

theorem rendezvous_expected : RendezvousExpected Group waves := by
  intro program target g i own start sites regs t passed open_ pc gate go hold fits placed running here
  obtain ⟨size, loop, top, bottom, leave, check, branch, width, offset, fetch, rfl, meeting, test, jump, rfl, rfl⟩ := placed
  refine (settle_expected program g i own start (fun _ => True) pc size fetch running here trivial fun _ _ _ _ _ => trivial).weaken fun m _ rests _ => ?_
  unfold Gated
  intro r arrived some_
  obtain ⟨list, gathered, done, final, value, walk, spaced, before, ready, holds, after, exec, vkeep, skeep, gkeep⟩ :=
    sites_expected program target (gateSites sites regs open_) regs.s regs.c regs.entered regs.scratch (pc + size) loop top bottom leave check
      (gateCode t regs.c passed (regs.q + 2)) [] (gateSregs regs t) _ _ _ fits.low.1 fits.fit (gate_family fits) meeting (m.wave g i) rests.running rests.pc arrived some_
  have place : ∀ lane : Fin 64, r.exec[lane] = true → ∃ site, WaitsAt sites r lane site := fun lane on => by
    obtain ⟨site, inside, there⟩ := (arrived.1 lane).mp on
    obtain ⟨sync, member, rfl⟩ := List.mem_map.mp inside
    exact ⟨sync, member, there⟩
  have inside {site : SyncSite} (member : site ∈ sites) : (site.gate open_).site regs.c regs.q ∈ gateSites sites regs open_ := List.mem_map_of_mem member
  have active {lane : Fin 64} {site : SyncSite} (waits : WaitsAt sites r lane site) : r.exec[lane] = true :=
    (arrived.1 lane).mpr ⟨_, inside waits.1, waits.2⟩
  -- The pair with the result.
  obtain ⟨first, firstOn⟩ := some_
  obtain ⟨one, oneWaits⟩ := place first firstOn
  have openBit : (open_, regs.q + 2) ∈ ((one.gate open_).site regs.c regs.q).scatter.bits := by simp [SyncSite.gate, SyncSite.site]
  have openEven := (fits.fit.scatter _ (inside oneWaits.1)).even _ openBit
  have openScratch := (fits.fit.scatter _ (inside oneWaits.1)).noScratch _ openBit
  dsimp only at openEven openScratch
  have scratch := fits.fit.pair
  have big : @Eq Nat execReg 126 := rfl
  obtain ⟨r', clear, shut, flag, keeps⟩ := without_lanes final regs.scratch execReg open_
  have openSame : ∀ lane, r'.mask open_ lane = final.mask open_ lane := by
    refine keeps.sameMask open_ ?_ ?_ <;> simp only [List.mem_cons, List.not_mem_nil, or_false] <;> omega
  have execSame : r'.exec = r.exec := (keeps.sameExec (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)).trans exec
  have all : r'.scc = true ↔ ¬∀ lane : Fin 64, r.exec[lane] = true → r'.mask open_ lane = true := by
    rw [flag]
    simp only [← exec_mask, exec, openSame, not_forall, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true, exists_prop]
    exact Iff.rfl
  have tested := ((run_idle maxStates final).append clear).append (run_idle maxStates r')
  have walk' := (walk.append (tested.walk test _ rests.running rfl rfl)).append
    (walk_cbranch { m.wave g i with regs := r', pc := branch } rests.running jump)
  have wellSpaced_ : wellSpaced target (list ++ (idle maxStates ++ [.sop64 .andn2 regs.scratch (.reg execReg) (.reg open_)] ++ idle maxStates) ++ [.cbranch .scc1 offset]) = true := by
    have last := joined_expected target [.sop64 .andn2 regs.scratch (.reg execReg) (.reg open_)] [.cbranch .scc1 offset] rfl rfl
    simpa only [List.append_assoc] using joined_expected target list _ spaced last
  have reaches := walk_reaches_expected program g i own m _ _ (by rw [rests.pc]; exact rests) walk' rests.running rests.idle
  have sgprs : ∀ index : Nat, index ∉ gateSregs regs t ++ groupRegs regs.s ++ [regs.entered, regs.entered + 1, open_, open_ + 1, regs.scratch, regs.scratch + 1, execReg, execReg + 1] →
      r'.sgpr index = r.sgpr index := fun index outside => by
    simp only [List.mem_append, not_or] at outside
    obtain ⟨⟨row, group⟩, rest⟩ := outside
    rw [keeps.2 index fun member => rest (by simp only [List.mem_cons, List.not_mem_nil, or_false] at member ⊢; omega)]
    refine skeep index ?_
    simp only [List.mem_append, not_or]
    exact ⟨⟨⟨row, group⟩, fun member => rest (by simp only [List.mem_cons, List.not_mem_nil, or_false] at member ⊢; omega)⟩, fun member => rest (by
      have := gate_moved (by simpa only [movedRegs, List.mem_append] using member)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
      omega)⟩
  have arrivedSame : ∀ site ∈ gateSites sites regs open_, ∀ lane, r'.mask site.arrived lane = r.mask site.arrived lane := fun site member lane => by
    have row := fits.fit.row site.arrived (List.mem_cons_of_mem _ (List.mem_map_of_mem member))
    have keep := (fits.fit.gather site member).kept site.arrived (List.mem_cons_of_mem _ (List.mem_map_of_mem member))
    have entered := fits.fit.lanes
    have apartEntered : site.arrived ≠ regs.entered := fun same => entered.2.2.2 (same ▸ List.mem_map_of_mem member)
    have apartOpen : site.arrived ≠ open_ := by
      obtain ⟨sync, known, rfl⟩ := List.mem_map.mp member
      exact fits.kept sync known
    refine mask_eq _ _ _ _ (sgprs _ ?_) (sgprs _ ?_) <;> rw [List.mem_append, not_or]
    · exact ⟨row.1, by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega⟩
    · exact ⟨row.2, by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega⟩
  refine ⟨_, r', wellSpaced_, fun go => ?_, fun stay => ?_, execSame, ⟨fun lane => ?_, ?_⟩, fun index other => ?_, fun index outside => ?_, fun Op _ elect op state shows lane on => ?_⟩
  · have unset : r'.scc = false := by
      by_contra set
      exact all.mp (by simpa using set) go
    simpa only [Cond.eval, unset, Bool.false_eq_true, ite_false] using reaches
  · have set := all.mpr stay
    simpa only [Cond.eval, set, ite_true] using reaches
  · rw [execSame, arrived.1 lane]
    exact exists_congr fun site => and_congr_right fun member => by rw [arrivedSame site member]
  · refine arrived.2.imp_of_mem fun {a b} inA inB split lane on => ?_
    rw [arrivedSame a inA] at on
    rw [arrivedSame b inB]
    exact split lane on
  · rw [keeps.1 index List.not_mem_nil]
    refine Vector.ext fun lane small => ?_
    refine vkeep ⟨lane, small⟩ index (fun member => ?_) fun site member _ => ?_
    · simp only [List.nil_append, List.mem_flatMap, List.mem_map, gateSites] at member
      obtain ⟨_, ⟨_, ⟨sync, -, rfl⟩, rfl⟩, there⟩ := member
      simp [SyncSite.gate, SyncSite.site, Moves.vregs] at there
      exact other there
    · obtain ⟨sync, -, rfl⟩ := List.mem_map.mp member
      simp [SyncSite.gate, SyncSite.site, Moves.vregs]
  · exact sgprs index outside
  · obtain ⟨site, waits⟩ := place lane on
    have named {other : Fin 64} {site : SyncSite} (waits : WaitsAt sites r other site) : value.1 other = r.vsrc other site.members := by
      rw [← ready.1 other]
      exact (before _ (inside waits.1) other waits.2).1 (regs.c, site.members) List.mem_cons_self
    have bit : r'.mask open_ lane = done.mask (regs.q + 2) lane := by
      rw [openSame]
      exact (after _ (inside waits.1) lane waits.2).2 (open_, regs.q + 2) (by simp [SyncSite.gate, SyncSite.site])
    have over : ∀ other, value.2 other = r.mask passed other := fun other => by
      rw [← ready.2 other]
      have apart := fits.passed
      have low := fits.low
      refine mask_eq _ _ _ _ (gkeep _ ?_) (gkeep _ ?_) <;> rw [List.mem_append, not_or]
      all_goals
        refine ⟨by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega, fun member => ?_⟩
        rcases movedRegs_mem.mp member with ⟨moves, inside, pair⟩ | rest
        · obtain ⟨_, known, rfl⟩ := List.mem_map.mp inside
          obtain ⟨sync, -, rfl⟩ := List.mem_map.mp known
          simp [SyncSite.gate, SyncSite.site, Moves.pairs, pairRegs] at pair
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at rest
          omega
    have stateLane : state lane = .waiting op (value.1 lane) := (shows.waits lane _).mpr ⟨site, waits, named waits⟩
    have acts : ∀ other, (r.exec[other] && decide (value.1 other = value.1 lane)) = true ↔ state other = .waiting op (value.1 lane) := fun other => by
      rw [Bool.and_eq_true, decide_eq_true_eq, shows.waits]
      constructor
      · rintro ⟨on', same⟩
        obtain ⟨site', waits'⟩ := place other on'
        exact ⟨site', waits', by rw [← same, named waits']⟩
      · rintro ⟨site', waits', same⟩
        exact ⟨active waits', by rw [same, named waits']⟩
    have groupSame : (fun other : Fin 64 => r.exec[other] && decide ((gathered.vgpr regs.c)[other] = (gathered.vgpr regs.c)[lane])) =
        fun other => r.exec[other] && decide (value.1 other = value.1 lane) := funext fun other => by rw [ready.1, ready.1]
    have result := holds lane on
    rw [groupSame] at result
    have decided := result lane (by simp [on]) fun other member => by
      have := (Bool.and_eq_true_iff.mp member).2
      exact of_decide_eq_true this
    dsimp only at decided
    have rule := complete_go (elect := elect) (lane := lane) stateLane acts (over := value.2) fun other => by rw [over]; exact shows.passed other
    refine ⟨by rw [bit]; exact decided.trans rule, fun set found goes members given other => ?_⟩
    have complete := decided.mp (by rw [← bit]; exact set)
    obtain ⟨-, -, rfl⟩ := (verdict_at elect state lane op _ stateLane found).mp goes
    have memberLane : members lane = value.1 lane := by rw [given lane site waits, named waits]
    have inTogether : other ∈ together r members lane ↔ other.val / 32 = lane.val / 32 ∧ state other = .waiting op (value.1 lane) := by
      rw [← acts other]
      unfold together membersOf
      simp only [List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨⟨on', same⟩, near⟩
        obtain ⟨site', waits'⟩ := place other on'
        exact ⟨near, on', by rw [named waits', ← given other site' waits', same, memberLane]⟩
      · rintro ⟨near, on', same⟩
        obtain ⟨site', waits'⟩ := place other on'
        exact ⟨⟨on', by rw [given other site' waits', ← named waits', same, memberLane]⟩, near⟩
    rw [inTogether]
    refine and_congr_right fun near => ?_
    simp only [List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true, decide_eq_true_eq]
    rw [show (⟨lane.val / 32 * 32 + other.val % 32, by omega⟩ : Fin 64) = other from Fin.ext (by simp only; omega)]
    refine ⟨fun same => ⟨?_, same⟩, And.right⟩
    have := complete other near
    dsimp only at this
    rw [(acts other).mpr same] at this
    exact (Bool.and_eq_true_iff.mp this.symm).1

end Execution

end AMDGPU.Lowering.Rows
