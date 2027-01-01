import AMDGPU.Lowering.Instr.Among
import AMDGPU.Lowering.Instr.Diverge
import AMDGPU.Lowering.Instr.ReturnRowSpec
import AMDGPU.Lowering.Instr.Spaced

/-! Proofs for `ret` with its branch to `s_endpgm`. -/

namespace AMDGPU.Lowering.Rows

variable {Group : Type} [DecidableEq Group] {waves : Nat} {program : Program} {g : Group} {i : Fin waves} {own : Space → Nat → Prop}

theorem idle_after (target : Target) {code : List Instr} {r r' : Regs} (run : Run code r r') (states : Nat) : Run (padded target code ++ idle states) r r' :=
  (padded_expected target code r r' run).1.append (run_idle states r')

theorem idle_spaced (target : Target) (code : List Instr) (r r' : Regs) (run : Run code r r') : Instr.wellSpaced target (padded target code ++ idle Instr.maxStates) = true := by
  have := joined_expected target (padded target code) [] (padded_expected target code r r' run).2.1 rfl
  rwa [List.append_nil] at this

/-- The branch on a clear `SCC`. -/
theorem Reaches.branch_clear {start : Machine Group waves} {branch size : Nat} {offset : Int} (rests : Rests g i branch start)
    (fetch : program branch = some (.cbranch .scc0 offset, size)) :
    Reaches program g i own start 1 (if (start.wave g i).regs.scc then branch + size else ((branch + size : Nat) + offset).toNat) fun m =>
      (m.wave g i).regs = (start.wave g i).regs := by
  refine (Reaches.regs (writes := []) rests fetch ?_).weaken fun m _ _ after => after.regs
  cases flag : (start.wave g i).regs.scc <;> simp [Instr.effect, Cond.eval, flag]

/-- The row for its two ends at once. -/
theorem return_reaches {target : Target} {start : Machine Group waves} {temp live p pc stop finish : Nat}
    (placed : ReturnAt program target temp live p pc stop finish) (tempLow : temp + 1 < execReg) (liveLow : live + 1 < execReg)
    (apart : temp + 1 < live ∨ live + 1 < temp) (rests : Rests g i pc start) :
    let r := (start.wave g i).regs
    ∃ r', Run (endLanes temp live p) r r' ∧ (∀ lane : Fin 64, r'.exec[lane] = (r.exec[lane] && !r.mask p lane)) ∧
      (∀ lane : Fin 64, r'.mask live lane = Stays live p r lane) ∧ (r'.scc = true ↔ ∃ lane : Fin 64, Stays live p r lane = true) ∧
      Keeps r r' [] [temp, temp + 1, live, live + 1, execReg, execReg + 1] ∧
      Reaches program g i own start ((returnCode target temp live p).length + 1) (if r'.scc then stop else finish) fun m => (m.wave g i).regs = r' := by
  intro r
  obtain ⟨branch, offset, size, last, code, fetch, rfl, rfl, -⟩ := placed
  obtain ⟨r', run, active, lives, flag, keeps⟩ := end_lanes_expected temp live p r tempLow liveLow apart
  refine ⟨r', run, active, lives, flag.trans (exists_congr fun lane => by rw [lives]; rfl), keeps, ?_⟩
  refine (Reaches.run (idle_after target run _) code rests rfl).append fun mid _ there after => ?_
  have := Reaches.branch_clear (own := own) there fetch
  rw [after.regs] at this
  exact this

theorem return_row_expected : ReturnRowExpected Group waves := by
  intro program target g i own start temp live p pc stop finish placed tempLow liveLow apart rests r after
  obtain ⟨r', run, active, lives, flag, keeps, reaches⟩ := return_reaches (own := own) placed tempLow liveLow apart rests
  obtain ⟨_, _, _, last, -, -, -, -, ended⟩ := placed
  have holds {m : Machine Group waves} (regs : (m.wave g i).regs = r') : after m := by
    dsimp only [after]
    rw [regs]
    exact ⟨active, lives, keeps⟩
  refine ⟨idle_spaced target _ _ _ run, fun some_ => ?_, fun none => ?_⟩
  · rw [if_pos (flag.mpr some_)] at reaches
    exact reaches.weaken fun m _ _ regs => holds regs
  · have clear : ¬r'.scc = true := fun set => by
      obtain ⟨lane, stays⟩ := flag.mp set
      rw [none lane] at stays
      cases stays
    rw [if_neg clear] at reaches
    refine reaches.weaken fun m _ there regs => ⟨holds regs, fun w => ?_⟩
    rw [(return_expected program m g i).1 last w there.running (by rw [there.pc]; exact ended)]
    exact and_iff_right there.idle

theorem return_on_side_expected : ReturnOnSideExpected Group waves := by
  intro program target g i own start saved temp live p q pc side behind other finish first row second savedLow tempLow liveLow pLow qLow tempLive tempSaved tempP
    liveSaved liveP pSaved qSaved rests r returns alive
  obtain ⟨b, runB, copied, keepsB⟩ := copy_exec r saved
  obtain ⟨a, runC, both, keepsC⟩ := and_pair b execReg saved p
  have toSide := Reaches.run (own := own) (idle_after target (runB.append runC) Instr.maxStates) first rests rfl
  have away (low : Nat) (below : low + 1 < execReg) (apart : low + 1 < saved ∨ saved + 1 < low) (lane : Fin 64) : a.mask low lane = r.mask low lane := by
    rw [keepsC.sameMask low (away_from execReg low (by omega)).1 (away_from execReg low (by omega)).2,
      keepsB.sameMask low (away_from saved low (by omega)).1 (away_from saved low (by omega)).2]
  have saved₁ (lane : Fin 64) : a.mask saved lane = r.exec[lane] := by
    rw [keepsC.sameMask saved (away_from execReg saved (by omega)).1 (away_from execReg saved (by omega)).2, copied, exec_mask]
  have onSide (lane : Fin 64) : a.exec[lane] = (r.exec[lane] && r.mask p lane) := by
    rw [exec_mask a, both, copied, ← exec_mask, keepsB.sameMask p (away_from saved p (by omega)).1 (away_from saved p (by omega)).2]
  have stays (lane : Fin 64) : Stays live q a lane = (r.mask live lane && !returns lane) := by
    simp only [Stays, returns, away live liveLow (by omega), onSide, away q qLow (by omega)]
  obtain ⟨c, runEnd, -, lives, flag, keepsEnd⟩ := end_lanes_expected temp live q a tempLow liveLow tempLive
  have lives' (lane : Fin 64) : c.mask live lane = (r.mask live lane && !returns lane) := (lives lane).trans (stays lane)
  have flag' : c.scc = true ↔ ∃ lane : Fin 64, (r.mask live lane && !returns lane) = true := flag.trans (exists_congr fun lane => by rw [lives'])
  obtain ⟨branch, offset, size, last, code, fetch, rfl, rfl, ended⟩ := row
  have jumped : Reaches program g i own start ((sideCode target saved p true).length + ((returnCode target temp live q).length + 1))
      (if c.scc then branch + size else ((branch + size : Nat) + offset).toNat) fun m => (m.wave g i).regs = c := by
    refine toSide.append fun mid _ there after => ?_
    refine (Reaches.run (own := own) (idle_after target runEnd Instr.maxStates) code there after.regs).append fun mid' _ there' after' => ?_
    have := Reaches.branch_clear (own := own) there' fetch
    rwa [after'.regs] at this
  refine ⟨fun some_ => ?_, fun none => ?_⟩
  · rw [if_pos (flag'.mpr some_)] at jumped
    have same (low : Nat) (below : low + 1 < execReg) (fromTemp : temp + 1 < low ∨ low + 1 < temp) (fromLive : live + 1 < low ∨ low + 1 < live) (lane : Fin 64) :
        c.mask low lane = a.mask low lane :=
      keepsEnd.sameMask low (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) lane
    obtain ⟨d, runD, rest, keepsD⟩ := without_pair c execReg saved p
    have active (lane : Fin 64) : d.exec[lane] = (r.exec[lane] && !r.mask p lane) := by
      rw [exec_mask, rest, same saved savedLow tempSaved liveSaved, same p pLow tempP liveP, saved₁, away p pLow pSaved]
    have liveD (lane : Fin 64) : d.mask live lane = (r.mask live lane && !returns lane) := by
      rw [keepsD.sameMask live (away_from execReg live (by omega)).1 (away_from execReg live (by omega)).2, lives']
    obtain ⟨e, runE, joined, -⟩ := and_pair d execReg saved live
    refine ⟨_, jumped.append fun mid _ there regs => (Reaches.run (own := own) (idle_after target runD Instr.maxStates) second there regs).weaken fun m _ _ after => ?_⟩
    rw [after.regs]
    refine ⟨active, fun lane on => ?_, liveD, ?_, e, runE, fun lane => ?_⟩
    · rw [active] at on
      have entered : r.exec[lane] = true := by revert on; cases r.exec[lane] <;> simp
      have other_ : r.mask p lane = false := by revert on; cases r.mask p lane <;> simp
      rw [liveD, alive lane entered]
      simp [returns, other_]
    · funext index
      rw [keepsD.1 index (by simp), keepsEnd.1 index (by simp), keepsC.1 index (by simp), keepsB.1 index (by simp)]
    · rw [exec_mask, joined, liveD, keepsD.sameMask saved (away_from execReg saved (by omega)).1 (away_from execReg saved (by omega)).2,
        same saved savedLow tempSaved liveSaved, saved₁]
      cases entered : r.exec[lane] with
      | false => rw [Bool.false_and, Bool.false_and]
      | true => rw [alive lane entered, Bool.true_and, Bool.true_and]
  · have clear : ¬c.scc = true := fun set => by
      obtain ⟨lane, stay⟩ := flag'.mp set
      rw [none lane] at stay
      cases stay
    rw [if_neg clear] at jumped
    refine ⟨_, jumped.weaken fun m _ there _ w => ?_⟩
    rw [(return_expected program m g i).1 last w there.running (by rw [there.pc]; exact ended)]
    exact and_iff_right there.idle

end AMDGPU.Lowering.Rows
