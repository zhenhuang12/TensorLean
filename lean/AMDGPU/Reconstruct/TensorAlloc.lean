import AMDGPU.Reconstruct.Course
import AMDGPU.Reconstruct.TensorAllocBits

/-! Proofs for the code of the tensor memory allocator. -/

namespace AMDGPU.Lowering.Rows

variable {Group : Type} [DecidableEq Group] {waves : Nat} {program : Program} {g : Group} {i : Fin waves}
  {own : Space → Nat → Prop} {c : AllocRegs} {which : Option Bool} {lane : Fin 64} {start : Machine Group waves}

namespace AllocRegs

theorem Apart.scalar (apart : c.Apart) : (c.n ≠ c.best ∧ c.n ≠ c.w ∧ c.n ≠ c.m ∧ c.n ≠ c.low ∧ c.n ≠ c.t ∧ c.n ≠ c.u) ∧
    (c.best ≠ c.w ∧ c.best ≠ c.m ∧ c.best ≠ c.low ∧ c.best ≠ c.t ∧ c.best ≠ c.u) ∧ (c.w ≠ c.m ∧ c.w ≠ c.low ∧ c.w ≠ c.t ∧ c.w ≠ c.u) ∧
    (c.m ≠ c.low ∧ c.m ≠ c.t ∧ c.m ≠ c.u) ∧ (c.low ≠ c.t ∧ c.low ≠ c.u) ∧ c.t ≠ c.u := by
  have := apart.scalars
  simp only [AllocRegs.scalar, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true,
    and_true] at this
  tauto

theorem Apart.lanes (apart : c.Apart) : c.seen ≠ c.fresh ∧ c.seen ≠ c.old ∧ c.fresh ≠ c.old := by
  have := apart.temporaries
  simp only [AllocRegs.vector, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true] at this
  tauto

theorem shift_eq (word : Word) {p : Nat} (small : p < 32) : SOp2.lshlB32.eval word (BitVec.ofNat 32 p) = word <<< p := by
  change word <<< ((BitVec.ofNat 32 p).toNat % 32) = _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : p < 2 ^ 32), Nat.mod_eq_of_lt small]

theorem shape_run (apart : c.Apart) (r : Regs) {units : Nat} (known : units ∈ unitCounts) (count : (r.sgpr c.n).toNat = 32 * units) :
    ∃ r', Run (c.shape which) r r' ∧ r'.sgpr c.m = shapeWord which units ∧ r'.sgpr c.low = BitVec.ofNat 32 (units - 1) ∧
      Keeps r r' [] [c.m, c.low, c.t, c.u] := by
  obtain ⟨⟨nb, nw, nm, nl, nt, nu⟩, -, -, ⟨ml, mt, mu⟩, ⟨lt, lu⟩, tu⟩ := apart.scalar
  have word : r.sgpr c.n = BitVec.ofNat 32 (32 * units) := by rw [← count, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  obtain ⟨r₁, run₁, value₁, keeps₁⟩ := scalar_step .lshrB32 c.u (.reg c.n) (.lit 5) r
  obtain ⟨r₂, run₂, value₂, keeps₂⟩ := scalar_step .subU32 c.low (.reg c.u) (.lit 1) r₁
  obtain ⟨r₃, run₃, value₃, keeps₃⟩ := scalar_step .lshlB32 c.m (.lit 1) (.reg c.u) r₂
  obtain ⟨r₄, run₄, value₄, keeps₄⟩ := scalar_step .subU32 c.m (.reg c.m) (.lit 1) r₃
  change r₁.sgpr c.u = SOp2.lshrB32.eval (r.sgpr c.n) 5 at value₁
  change r₂.sgpr c.low = SOp2.subU32.eval (r₁.sgpr c.u) 1 at value₂
  change r₃.sgpr c.m = SOp2.lshlB32.eval 1 (r₂.sgpr c.u) at value₃
  change r₄.sgpr c.m = SOp2.subU32.eval (r₃.sgpr c.m) 1 at value₄
  rw [keeps₂.2 _ (by simp [lu.symm]), value₁, word] at value₃
  rw [value₃] at value₄
  rw [value₁, word] at value₂
  have low₄ : r₄.sgpr c.low = BitVec.ofNat 32 (units - 1) := by
    rw [keeps₄.2 _ (by simp [ml.symm]), keeps₃.2 _ (by simp [ml.symm]), value₂]
    clear * - known
    revert known
    revert units
    decide +kernel
  have start : Run [.sop2 .lshrB32 c.u (.reg c.n) (.lit 5), .sop2 .subU32 c.low (.reg c.u) (.lit 1), .sop2 .lshlB32 c.m (.lit 1) (.reg c.u),
      .sop2 .subU32 c.m (.reg c.m) (.lit 1)] r r₄ := ((run₁.append run₂).append run₃).append run₄
  have keeps := ((keeps₁.append keeps₂).append keeps₃).append keeps₄
  cases which with
  | some rank =>
    obtain ⟨r₅, run₅, value₅, keeps₅⟩ := scalar_step .lshlB32 c.m (.reg c.m) (.lit (if rank then 16 else 0)) r₄
    change r₅.sgpr c.m = SOp2.lshlB32.eval (r₄.sgpr c.m) (if rank then 16 else 0) at value₅
    refine ⟨r₅, start.append run₅, ?_, by rw [keeps₅.2 _ (by simp [ml.symm]), low₄], (keeps.append keeps₅).mono (by simp) (by intro x; simp; tauto)⟩
    rw [value₅, value₄]
    clear * - known
    cases rank <;> revert known <;> revert units <;> decide +kernel
  | none =>
    obtain ⟨r₅, run₅, value₅, keeps₅⟩ := scalar_step .lshlB32 c.t (.reg c.m) (.lit 16) r₄
    obtain ⟨r₆, run₆, value₆, keeps₆⟩ := scalar_step .orB32 c.m (.reg c.m) (.reg c.t) r₅
    change r₅.sgpr c.t = SOp2.lshlB32.eval (r₄.sgpr c.m) 16 at value₅
    change r₆.sgpr c.m = SOp2.orB32.eval (r₅.sgpr c.m) (r₅.sgpr c.t) at value₆
    refine ⟨r₆, start.append (run₅.append run₆), ?_, by rw [keeps₆.2 _ (by simp [ml.symm]), keeps₅.2 _ (by simp [lt]), low₄],
      (keeps.append (keeps₅.append keeps₆)).mono (by simp) (by intro x; simp; tauto)⟩
    rw [value₆, value₅, keeps₅.2 _ (by simp [mt]), value₄]
    clear * - known
    revert known
    revert units
    decide +kernel

theorem equal_step (a b : SSrc) (r : Regs) :
    ∃ r', Run [.scmpEqU32 a b] r r' ∧ r'.scc = (r.ssrc a == r.ssrc b) ∧ Keeps r r' [] [] :=
  ⟨_, run_single fun _ => rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem try_run (apart : c.Apart) (r : Regs) {units p : Nat} (small : p < 16) (shape : r.sgpr c.m = shapeWord which units)
    (low : r.sgpr c.low = BitVec.ofNat 32 (units - 1)) :
    ∃ r', Run (c.try' p) r r' ∧ r'.sgpr c.best = (if Fits which units (r.sgpr c.w) p then BitVec.ofNat 32 p else r.sgpr c.best) ∧
      Keeps r r' [] [c.best, c.t, c.u] := by
  obtain ⟨-, ⟨bw, bm, bl, bt, bu⟩, ⟨wm, wl, wt, wu⟩, ⟨ml, mt, mu⟩, ⟨lt, lu⟩, tu⟩ := apart.scalar
  obtain ⟨r₁, run₁, value₁, keeps₁⟩ := scalar_step .lshlB32 c.t (.reg c.m) (.lit (BitVec.ofNat 32 p)) r
  obtain ⟨r₂, run₂, value₂, keeps₂⟩ := scalar_step .andB32 c.t (.reg c.t) (.reg c.w) r₁
  obtain ⟨r₃, run₃, value₃, keeps₃⟩ := scalar_step .andB32 c.u (.reg c.low) (.lit (BitVec.ofNat 32 p)) r₂
  obtain ⟨r₄, run₄, value₄, keeps₄⟩ := scalar_step .orB32 c.t (.reg c.t) (.reg c.u) r₃
  obtain ⟨r₅, run₅, value₅, keeps₅⟩ := equal_step (.reg c.t) (.lit 0) r₄
  obtain ⟨r₆, run₆, value₆, keeps₆⟩ := scalar_select c.best (.lit (BitVec.ofNat 32 p)) (.reg c.best) r₅
  change r₁.sgpr c.t = SOp2.lshlB32.eval (r.sgpr c.m) (BitVec.ofNat 32 p) at value₁
  change r₂.sgpr c.t = r₁.sgpr c.t &&& r₁.sgpr c.w at value₂
  change r₃.sgpr c.u = r₂.sgpr c.low &&& BitVec.ofNat 32 p at value₃
  change r₄.sgpr c.t = r₃.sgpr c.t ||| r₃.sgpr c.u at value₄
  change r₅.scc = (r₄.sgpr c.t == 0#32) at value₅
  change r₆.sgpr c.best = if r₅.scc then BitVec.ofNat 32 p else r₅.sgpr c.best at value₆
  refine ⟨r₆, ((((run₁.append run₂).append run₃).append run₄).append run₅).append run₆, ?_,
    (((((keeps₁.append keeps₂).append keeps₃).append keeps₄).append keeps₅).append keeps₆).mono (by simp) (by intro x; simp; tauto)⟩
  rw [value₆, value₅, value₄, value₃, keeps₃.2 _ (by simp [tu]), value₂, value₁, shift_eq _ (by omega), keeps₁.2 _ (by simp [wt]),
    keeps₂.2 _ (by simp [lt]), keeps₁.2 _ (by simp [lt]), keeps₅.2 _ (by simp), keeps₄.2 _ (by simp [bt]), keeps₃.2 _ (by simp [bu]),
    keeps₂.2 _ (by simp [bt]), keeps₁.2 _ (by simp [bt]), shape, low]
  simp only [beq_iff_eq]
  rfl

theorem search_run (apart : c.Apart) {units : Nat} : ∀ (q : Nat) (r : Regs), q ≤ 16 → r.sgpr c.m = shapeWord which units →
    r.sgpr c.low = BitVec.ofNat 32 (units - 1) → ∃ r', Run (c.search q) r r' ∧ Keeps r r' [] [c.best, c.t, c.u] ∧
      ((∃ p < q, Fits which units (r.sgpr c.w) p ∧ (∀ p' < p, ¬Fits which units (r.sgpr c.w) p') ∧ r'.sgpr c.best = BitVec.ofNat 32 p) ∨
        (∀ p < q, ¬Fits which units (r.sgpr c.w) p) ∧ r'.sgpr c.best = r.sgpr c.best) := by
  obtain ⟨-, ⟨bw, bm, bl, bt, bu⟩, ⟨wm, wl, wt, wu⟩, ⟨ml, mt, mu⟩, ⟨lt, lu⟩, tu⟩ := apart.scalar
  intro q
  induction q with
  | zero => exact fun r _ _ _ => ⟨r, .nil r, (Keeps.refl r).mono (by simp) (by simp), .inr ⟨by simp, rfl⟩⟩
  | succ q ih =>
    intro r small shape low
    obtain ⟨r₁, run₁, value₁, keeps₁⟩ := try_run (which := which) (units := units) apart r (by omega : q < 16) shape low
    obtain ⟨r₂, run₂, keeps₂, found⟩ := ih r₁ (by omega) (by rw [keeps₁.2 _ (by simp [bm.symm, mt, mu]), shape])
      (by rw [keeps₁.2 _ (by simp [bl.symm, lt, lu]), low])
    rw [keeps₁.2 c.w (by simp [bw.symm, wt, wu])] at found
    refine ⟨r₂, run₁.append run₂, (keeps₁.append keeps₂).mono (by simp) (by intro x; simp; tauto), ?_⟩
    rcases found with ⟨p, less, fits, least, best⟩ | ⟨never, best⟩
    · exact .inl ⟨p, by omega, fits, least, best⟩
    · rw [value₁] at best
      by_cases fits : Fits which units (r.sgpr c.w) q
      · exact .inl ⟨q, by omega, fits, never, by rw [best, ite_eq_left fits]⟩
      · refine .inr ⟨fun p less => ?_, by rw [best, ite_eq_right fits]⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp less with before | rfl
        · exact never p before
        · exact fits

/-- What the code finds in a word. -/
inductive Found (which : Option Bool) (units : Nat) (word : Word) : Word → Word → Prop
  | place (p : Nat) (small : p < 16) (fits : Fits which units word p) (least : ∀ p' < p, ¬Fits which units word p') :
      Found which units word (BitVec.ofNat 32 p) (shapeWord which units <<< p ||| word)
  | none (never : ∀ p < 16, ¬Fits which units word p) : Found which units word (-1) word

theorem not_all {p : Nat} (small : p < 16) : (BitVec.ofNat 32 p == (-1 : Word)) = false := by
  revert p
  decide +kernel

/-- The new word, from the place that the search found. -/
theorem choose_run (apart : c.Apart) (r : Regs) (lane : Fin 64) (single : Single r lane) :
    ∃ r', Run c.choose r r' ∧ r'.sgpr c.best = r.sgpr c.best ∧ r'.sgpr c.w = r.sgpr c.w ∧
      (r'.vgpr c.fresh)[lane] = (if r.sgpr c.best == (-1 : Word) then 0#32 else SOp2.lshlB32.eval (r.sgpr c.m) (r.sgpr c.best)) ||| r.sgpr c.w ∧
      (r'.vgpr c.seen)[lane] = r.sgpr c.w ∧ Keeps r r' [c.seen, c.fresh] [c.t] := by
  obtain ⟨-, ⟨bw, bm, bl, bt, bu⟩, ⟨wm, wl, wt, wu⟩, -, -, tu⟩ := apart.scalar
  obtain ⟨sf, so, fo⟩ := apart.lanes
  have below : c.t < execReg := apart.below _ (by simp [AllocRegs.scalar])
  obtain ⟨r₁, run₁, value₁, keeps₁⟩ := scalar_step .lshlB32 c.t (.reg c.m) (.reg c.best) r
  obtain ⟨r₂, run₂, value₂, keeps₂⟩ := equal_step (.reg c.best) (.lit (-1)) r₁
  obtain ⟨r₃, run₃, value₃, keeps₃⟩ := scalar_select c.t (.lit 0) (.reg c.t) r₂
  obtain ⟨r₄, run₄, value₄, keeps₄⟩ := scalar_step .orB32 c.t (.reg c.t) (.reg c.w) r₃
  obtain ⟨r₅, run₅, value₅, keeps₅⟩ := mov_scalar c.fresh c.t r₄
  obtain ⟨r₆, run₆, value₆, keeps₆⟩ := mov_scalar c.seen c.w r₅
  change r₁.sgpr c.t = SOp2.lshlB32.eval (r.sgpr c.m) (r.sgpr c.best) at value₁
  change r₂.scc = (r₁.sgpr c.best == (-1 : Word)) at value₂
  change r₃.sgpr c.t = if r₂.scc then 0#32 else r₂.sgpr c.t at value₃
  change r₄.sgpr c.t = r₃.sgpr c.t ||| r₃.sgpr c.w at value₄
  have keeps := ((keeps₁.append keeps₂).append keeps₃).append keeps₄
  have other : ∀ index, index ≠ c.t → r₄.sgpr index = r.sgpr index := fun index away => keeps.2 index (by simp [away])
  have single₄ := single.keep keeps (by simp [below])
  have single₅ := single₄.keep keeps₅ (by simp)
  refine ⟨r₆, ((((run₁.append run₂).append run₃).append run₄).append run₅).append run₆, ?_, ?_, ?_, ?_,
    ((keeps.append keeps₅).append keeps₆).mono (by intro x; simp; tauto) (by intro x; simp)⟩
  · rw [keeps₆.2 _ (by simp), keeps₅.2 _ (by simp), other _ bt]
  · rw [keeps₆.2 _ (by simp), keeps₅.2 _ (by simp), other _ wt]
  · rw [keeps₆.lane _ (by simp [sf.symm]), single₄.writes value₅, value₄, value₃, value₂, keeps₁.2 _ (by simp [bt]),
      keeps₂.2 _ (by simp), value₁, keeps₃.2 _ (by simp [wt]), keeps₂.2 _ (by simp), keeps₁.2 _ (by simp [wt])]
  · rw [single₅.writes value₆, keeps₅.2 _ (by simp), other _ wt]

theorem found_choose {units : Nat} {word best : Word} (found : (∃ p < 16, Fits which units word p ∧ (∀ p' < p, ¬Fits which units word p') ∧
      best = BitVec.ofNat 32 p) ∨ (∀ p < 16, ¬Fits which units word p) ∧ best = -1) :
    Found which units word best ((if best == (-1 : Word) then 0#32 else SOp2.lshlB32.eval (shapeWord which units) best) ||| word) := by
  rcases found with ⟨p, small, fits, least, rfl⟩ | ⟨never, rfl⟩
  · rw [not_all small, shift_eq _ (by omega)]
    exact .place p small fits least
  · rw [ite_eq_left (by decide), BitVec.zero_or]
    exact .none never

/-- After the instructions between the two atomic operations. -/
structure Planned (c : AllocRegs) (which : Option Bool) (units : Nat) (word : Word) (lane : Fin 64) (r r' : Regs) : Prop where
  found : Found which units word (r'.sgpr c.best) (r'.vgpr c.fresh)[lane]
  w : r'.sgpr c.w = word
  seen : (r'.vgpr c.seen)[lane] = word
  keeps : Keeps r r' [c.seen, c.fresh] c.scalar

theorem plan_run (apart : c.Apart) (r : Regs) (word : Word) {units : Nat} (old : (r.vgpr c.old)[lane] = word) (single : Single r lane)
    (known : units ∈ unitCounts) (count : (r.sgpr c.n).toNat = 32 * units) :
    ∃ r', Run ([.readfirstlane c.w c.old] ++ c.shape which ++ [.smov c.best (.lit (-1))] ++ c.search 16 ++ c.choose) r r' ∧
      Planned c which units word lane r r' := by
  obtain ⟨⟨nb, nw, nm, nl, nt, nu⟩, ⟨bw, bm, bl, bt, bu⟩, ⟨wm, wl, wt, wu⟩, ⟨ml, mt, mu⟩, ⟨lt, lu⟩, tu⟩ := apart.scalar
  obtain ⟨r₁, run₁, value₁, keeps₁⟩ := lane_step c.w c.old r lane single.one
  rw [old] at value₁
  obtain ⟨r₂, run₂, shape₂, low₂, keeps₂⟩ := shape_run (which := which) apart r₁ known (by rw [keeps₁.2 _ (by simp [nw]), count])
  obtain ⟨r₃, run₃, value₃, keeps₃⟩ := smov_step c.best (.lit (-1)) r₂
  obtain ⟨r₄, run₄, keeps₄, found⟩ := search_run (which := which) apart 16 r₃ le_rfl (by rw [keeps₃.2 _ (by simp [bm.symm]), shape₂])
    (by rw [keeps₃.2 _ (by simp [bl.symm]), low₂])
  have w₃ : r₃.sgpr c.w = word := by
    rw [keeps₃.2 _ (by simp [bw.symm]), keeps₂.2 _ (by simp [wm, wl, wt, wu]), value₁]
  have w₄ : r₄.sgpr c.w = word := by rw [keeps₄.2 _ (by simp [bw.symm, wt, wu]), w₃]
  have m₄ : r₄.sgpr c.m = shapeWord which units := by rw [keeps₄.2 _ (by simp [bm.symm, mt, mu]), keeps₃.2 _ (by simp [bm.symm]), shape₂]
  rw [w₃, value₃] at found
  have keeps : Keeps r r₄ [] c.scalar := (((keeps₁.append keeps₂).append keeps₃).append keeps₄).mono (by simp)
    (by clear * -; intro x; simp [AllocRegs.scalar]; tauto)
  obtain ⟨r₅, run₅, best, w₅, fresh, seen, keeps₅⟩ := choose_run apart r₄ lane (single.keep keeps apart.below)
  rw [m₄, w₄] at fresh
  refine ⟨r₅, (((run₁.append run₂).append run₃).append run₄).append run₅, ?_, w₅.trans w₄, seen.trans w₄,
    (keeps.append keeps₅).mono (by simp) (by clear * -; intro x; simp [AllocRegs.scalar]; tauto)⟩
  rw [fresh, best]
  exact found_choose found

theorem check_run (apart : c.Apart) (r : Regs) (single : Single r lane) :
    ∃ r', Run c.check r r' ∧ (r'.scc = false ↔ (r.vgpr c.old)[lane] = r.sgpr c.w ∧ r.sgpr c.best ≠ -1) ∧ Keeps r r' [] [c.t, c.u] := by
  obtain ⟨-, ⟨bw, bm, bl, bt, bu⟩, ⟨wm, wl, wt, wu⟩, -, -, tu⟩ := apart.scalar
  obtain ⟨r₁, run₁, value₁, keeps₁⟩ := lane_step c.t c.old r lane single.one
  obtain ⟨r₂, run₂, value₂, keeps₂⟩ := scalar_step .xorB32 c.t (.reg c.t) (.reg c.w) r₁
  obtain ⟨r₃, run₃, value₃, keeps₃⟩ := equal_step (.reg c.best) (.lit (-1)) r₂
  obtain ⟨r₄, run₄, value₄, keeps₄⟩ := scalar_select c.u (.lit 1) (.lit 0) r₃
  obtain ⟨r₅, run₅, value₅, keeps₅⟩ := scalar_step .orB32 c.t (.reg c.t) (.reg c.u) r₄
  obtain ⟨r₆, run₆, value₆, keeps₆⟩ := scalar_compare .lgU32 (.reg c.t) (.lit 0) r₅
  change r₂.sgpr c.t = r₁.sgpr c.t ^^^ r₁.sgpr c.w at value₂
  change r₃.scc = (r₂.sgpr c.best == (-1 : Word)) at value₃
  change r₄.sgpr c.u = if r₃.scc then 1#32 else 0#32 at value₄
  change r₅.sgpr c.t = r₄.sgpr c.t ||| r₄.sgpr c.u at value₅
  change r₆.scc = (r₅.sgpr c.t != 0#32) at value₆
  refine ⟨r₆, ((((run₁.append run₂).append run₃).append run₄).append run₅).append run₆, ?_,
    (((((keeps₁.append keeps₂).append keeps₃).append keeps₄).append keeps₅).append keeps₆).mono (by simp) (by intro x; simp; tauto)⟩
  have t₄ : r₄.sgpr c.t = (r.vgpr c.old)[lane] ^^^ r.sgpr c.w := by
    rw [keeps₄.2 _ (by simp [tu]), keeps₃.2 _ (by simp), value₂, value₁, keeps₁.2 _ (by simp [wt])]
  have best : r₂.sgpr c.best = r.sgpr c.best := by rw [keeps₂.2 _ (by simp [bt]), keeps₁.2 _ (by simp [bt])]
  rw [value₆, bne_eq_false_iff_eq, value₅, or_zero, t₄, value₄, value₃, best]
  refine and_congr ?_ ?_
  · constructor
    · intro zero
      apply BitVec.eq_of_getLsbD_eq
      intro k small
      have := congrArg (fun word : Word => word.getLsbD k) zero
      simpa using this
    · intro same
      rw [same, BitVec.xor_self]
  · by_cases same : r.sgpr c.best = -1
    · simp [same]
    · simp only [beq_iff_eq, same, ite_false, ne_eq, not_false_eq_true]

end AllocRegs

/-- One try from step `k` to step `n`. The first look is at step `seen`, and the change takes effect at step `swap`. -/
structure Tried (program : Program) (g : Group) (i : Fin waves) (c : AllocRegs) (which : Option Bool) (units place : Nat) (run : Nat → Machine Group waves)
    (k n seen swap : Nat) : Prop where
  order : k < seen ∧ seen < swap ∧ swap < n
  step : (run swap).Step program (run (swap + 1))
  lds : (run (swap + 1)).lds = (run swap).lds
  other : ∀ byte, byte < place ∨ place + 4 ≤ byte → (run (swap + 1)).global byte = (run swap).global byte
  keeps : Keeps ((run k).wave g i).regs ((run n).wave g i).regs c.vector c.scalar
  result : ∃ fresh, AllocRegs.Found which units (columnWord (run seen) place) (((run n).wave g i).regs.sgpr c.best) fresh ∧
    (((run n).wave g i).regs.scc = false ↔
      columnWord (run swap) place = columnWord (run seen) place ∧ ((run n).wave g i).regs.sgpr c.best ≠ -1) ∧
    (columnWord (run swap) place = columnWord (run seen) place → columnWord (run (swap + 1)) place = fresh)

theorem AllocRegs.Ready.keep {r r' : Regs} {place n : Nat} {vregs sregs : List Nat} (apart : c.Apart) (ready : c.Ready r lane place n)
    (keeps : Keeps r r' vregs sregs) (vector : vregs ⊆ c.vector) (scalar : sregs ⊆ c.scalar) : c.Ready r' lane place n := by
  have outside : ∀ register, (∀ other ∈ c.vector, other ≠ register) → register ∉ vregs := fun register away member =>
    away _ (vector member) rfl
  have here : r'.vgpr c.addr = r.vgpr c.addr := keeps.1 _ (outside _ fun other member => (apart.kept other member).2.1)
  have high : r'.vgpr (c.addr + 1) = r.vgpr (c.addr + 1) := keeps.1 _ (outside _ fun other member => (apart.kept other member).2.2)
  refine ⟨fun other => ?_, ?_, ?_, ?_⟩
  · rw [keeps.sameExec fun index member => apart.below _ (scalar member)]
    exact ready.one other
  · rw [keeps.1 _ (outside _ fun other member => (apart.kept other member).1)]
    exact ready.blank
  · rw [← ready.place]
    simp only [wordPlace, here, high]
  · rw [keeps.2 _ fun member => (List.nodup_cons.mp apart.scalars).1 (scalar member)]
    exact ready.count

theorem same_columns {m m' : Machine Group waves} {place : Nat} (global : m'.global = m.global) : columnWord m' place = columnWord m place := by
  unfold columnWord
  rw [global]

theorem tries {live : Nat → Prop} {own : Space → Nat → Prop} {run : Nat → Machine Group waves} {k pc stop : Nat} {ends : Prop} (apart : c.Apart) {units place : Nat} (known : units ∈ unitCounts)
    (steps : Machine.Trace program run) (alone : Alone live own g i run k)
    (outside : ∀ byte, own .global byte → byte < place ∨ place + 4 ≤ byte) (placed : PlacedAt program pc (c.turn which) stop) (rests : Rests g i pc (run k))
    (ready : c.Ready ((run k).wave g i).regs lane place (32 * units)) (clean : Clean run k .global place) :
    Course program g i run k stop (fun n => Stay live own g run k n) ends fun n => Rests g i stop (run n) ∧ Stay live own g run k n ∧
      ∃ seen swap, Tried program g i c which units place run k n seen swap := by
  have single : Single ((run k).wave g i).regs lane := ⟨ready.one⟩
  obtain ⟨pc₁, placed₁, placed⟩ := placed.split
  obtain ⟨pc₂, placed₂, placed⟩ := placed.split
  obtain ⟨pc₃, placed₃, placed₄⟩ := placed.split
  have low₂ := placed₂.rises
  have low₃ := placed₃.rises
  have low₄ := placed₄.rises
  refine Course.append (Course.apart (space := .global) (data := c.blank) (compare := 0) (op := .add) (dst := some c.old) steps alone placed₁ rests
    ready.one ready.place outside clean) (by omega) fun k₁ after₁ there => ?_
  obtain ⟨rests₁, kept₁, seen, before₁, later₁, -, -, look, regs₁⟩ := there
  have keeps₁ := look.keeps
  have old₁ := look.old _ rfl
  rw [← regs₁] at keeps₁ old₁
  have ready₁ := ready.keep apart keeps₁ (by simp [AllocRegs.vector]) (by simp)
  have single₁ := single.keep keeps₁ (by simp)
  obtain ⟨r₂, run₂, planned⟩ := AllocRegs.plan_run (which := which) apart ((run k₁).wave g i).regs (columnWord (run seen) place) old₁
    single₁ known ready₁.count
  refine Course.append ((Course.line run₂ steps (alone.later after₁) placed₂ rests₁ rfl).weaken (fun _ _ there => there) fun _ _ kept => kept₁.trans kept)
    (by omega) fun k₂ after₂ there => ?_
  obtain ⟨rests₂, regs₂, kept₂⟩ := there
  have kept₂ := kept₁.trans kept₂
  rw [← regs₂] at planned
  have ready₂ := ready₁.keep apart planned.keeps (by simp [AllocRegs.vector]) (by simp)
  refine Course.append ((Course.apart (space := .global) (data := c.fresh) (compare := c.seen) (op := .cmpswap) (dst := some c.old) steps
    (alone.later (by omega)) placed₃ rests₂ ready₂.one ready₂.place outside (clean.later (by omega))).weaken (fun _ _ there => there) fun _ _ kept => kept₂.trans kept)
    (by omega) fun k₃ after₃ there => ?_
  obtain ⟨rests₃, kept₃, swap, before₃, later₃, step₃, -, land, regs₃⟩ := there
  have kept₃ := kept₂.trans kept₃
  have keeps₃ := land.keeps
  have old := land.old _ rfl
  rw [← regs₃] at keeps₃ old
  obtain ⟨r₄, run₄, flag, keeps₄⟩ := AllocRegs.check_run apart ((run k₃).wave g i).regs ((single₁.keep planned.keeps apart.below).keep keeps₃ (by simp))
  refine (Course.line run₄ steps (alone.later (by omega)) placed₄ rests₃ rfl).weaken (fun n after₄ there => ?_) fun _ _ kept => kept₃.trans kept
  obtain ⟨rests₄, regs₄, kept₄⟩ := there
  rw [← regs₄] at flag keeps₄
  have scalar : ∀ index, index ∉ [c.t, c.u] → ((run n).wave g i).regs.sgpr index = ((run k₂).wave g i).regs.sgpr index := fun index away =>
    (keeps₄.2 index away).trans (keeps₃.2 index (by simp))
  obtain ⟨-, ⟨-, -, -, bt, bu⟩, ⟨-, -, wt, wu⟩, -, -, -⟩ := apart.scalar
  have step := land.step
  have found := planned.found
  rw [← scalar c.best (by simp [bt, bu])] at found
  refine ⟨rests₄, kept₃.trans kept₄, seen, swap, ⟨by omega, by omega, by omega⟩, step₃, ?_, step.place.2, ?_, _, found, ?_, ?_⟩
  · funext h
    by_cases same : h = g
    · rw [same]
      exact step.other .lds (by decide)
    · exact step.groups h same
  · exact (((keeps₁.append planned.keeps).append keeps₃).append keeps₄).mono (by clear * -; intro x; simp [AllocRegs.vector]; tauto)
      (by clear * -; intro x; simp [AllocRegs.scalar]; tauto)
  · rw [flag, scalar c.best (by simp [bt, bu]), keeps₃.2 c.best (by simp), keeps₃.2 c.w (by simp), planned.w, old]
    rfl
  · intro same
    refine step.place.1.trans ?_
    rw [AtomicOp.compared, ite_eq_left rfl, planned.seen]
    exact ite_eq_left same

/-- The allocation takes effect at step `t`, and the wave is behind the code at step `n`. -/
structure Allocated (program : Program) (g : Group) (i : Fin waves) (c : AllocRegs) (which : Option Bool) (count place : Nat) (run : Nat → Machine Group waves)
    (k n t : Nat) : Prop where
  after : k < t
  before : t < n
  step : (run t).Step program (run (t + 1))
  keeps : Keeps ((run k).wave g i).regs ((run n).wave g i).regs c.vector c.scalar
  lds : (run (t + 1)).lds = (run t).lds
  other : ∀ byte, byte < place ∨ place + 4 ≤ byte → (run (t + 1)).global byte = (run t).global byte
  first : (((run n).wave g i).regs.sgpr c.best).toNat < 512
  columns : ∀ live, Columns live (columnWord (run t) place) →
    Lowest live (ranksOf which) count (((run n).wave g i).regs.sgpr c.best).toNat ∧
      Columns (live.alloc (ranksOf which) (((run n).wave g i).regs.sgpr c.best).toNat count) (columnWord (run (t + 1)) place)

/-- The word stays and has room from some step on. -/
def Settles (run : Nat → Machine Group waves) (which : Option Bool) (place n : Nat) : Prop :=
  ∃ reached, ∀ k, reached ≤ k → columnWord (run k) place = columnWord (run reached) place ∧ Roomy which n (columnWord (run k) place) ∧
    ∃ live, Columns live (columnWord (run k) place)

theorem allocates {live : Nat → Prop} {own : Space → Nat → Prop} {run : Nat → Machine Group waves} {n place from' top stop : Nat} (apart : c.Apart) (valid : ValidColumns n)
    (placed : c.AllocAt program which top stop) (steps : Machine.Trace program run) (alone : Alone live own g i run from')
    (outside : ∀ byte, own .global byte → byte < place ∨ place + 4 ≤ byte) (rests : Rests g i top (run from'))
    (ready : c.Ready ((run from').wave g i).regs lane place n) (clean : Clean run from' .global place) :
    Course program g i run from' stop (fun n => Stay live own g run from' n) (Settles run which place n) fun m => Rests g i stop (run m) ∧
      Stay live own g run from' m ∧ ∃ t, Allocated program g i c which n place run from' m t := by
  obtain ⟨units, known, rfl⟩ := valid.units
  obtain ⟨exit, ⟨branch, offset, size, body, fetch, back, rfl⟩, last⟩ := placed
  let late (k : Nat) : Prop := ∀ k', k ≤ k' → columnWord (run k') place = columnWord (run k) place ∧ Roomy which (32 * units) (columnWord (run k') place) ∧
    ∃ live, Columns live (columnWord (run k') place)
  let state (k : Nat) : Prop := Rests g i top (run k) ∧ Stay live own g run from' k ∧
    Keeps ((run from').wave g i).regs ((run k).wave g i).regs c.vector c.scalar
  let won (k : Nat) : Prop := Rests g i (branch + size) (run k) ∧ Stay live own g run from' k ∧
    Keeps ((run from').wave g i).regs ((run k).wave g i).regs c.vector c.scalar ∧
    ∃ t, from' < t ∧ t < k ∧ (run t).Step program (run (t + 1)) ∧ (run (t + 1)).lds = (run t).lds ∧
      (∀ byte, byte < place ∨ place + 4 ≤ byte → (run (t + 1)).global byte = (run t).global byte) ∧
      ∃ p < 16, AllocRegs.Found which units (columnWord (run t) place) (((run k).wave g i).regs.sgpr c.best) (columnWord (run (t + 1)) place) ∧
        ((run k).wave g i).regs.sgpr c.best = BitVec.ofNat 32 p
  have turns : ∀ k, from' ≤ k → state k → Course program g i run k (branch + size)
      (fun n => Stay live own g run from' n) True fun n => k < n ∧ (won n ∨ state n ∧ ¬late k) := by
    rintro k after ⟨rests', kept, keeps⟩
    refine Course.append ((tries (which := which) apart known steps (alone.later after) outside body rests'
      (ready.keep apart keeps (List.Subset.refl _) (List.Subset.refl _)) (clean.later after)).weaken (fun _ _ there => there) fun _ _ kept' => kept.trans kept')
      (by omega) fun m from₁ there => ?_
    obtain ⟨rests₁, kept₁, seen, swap, tried⟩ := there
    have kept₁ := kept.trans kept₁
    refine (Course.branch steps (alone.later (by omega)) fetch rests₁).weaken (fun n from₂ there => ?_) fun _ _ kept' => kept₁.trans kept'
    obtain ⟨later, rests₂, regs, kept₂⟩ := there
    have kept₂ := kept₁.trans kept₂
    have keeps' := (keeps.append tried.keeps).mono (v' := c.vector) (s' := c.scalar) (by clear * -; intro x; simp) (by clear * -; intro x; simp)
    obtain ⟨fresh, found, flag, writes⟩ := tried.result
    obtain ⟨order₁, order₂, order₃⟩ := tried.order
    refine ⟨by omega, ?_⟩
    cases scc : ((run m).wave g i).regs.scc with
    | false =>
      rw [scc] at rests₂
      obtain ⟨same, some_⟩ := flag.mp scc
      refine .inl ⟨rests₂, kept₂, by rw [regs]; exact keeps', swap, by omega, by omega, tried.step, tried.lds, tried.other, ?_⟩
      rw [regs, writes same, same]
      generalize ((run m).wave g i).regs.sgpr c.best = best at found some_
      cases found with
      | place p small fits least => exact ⟨p, small, .place p small fits least, rfl⟩
      | none => exact absurd rfl some_
    | true =>
      rw [scc] at rests₂
      refine .inr ⟨⟨by rw [← back]; exact rests₂, kept₂, by rw [regs]; exact keeps'⟩, fun late' => ?_⟩
      have same := (late' swap (by omega)).1.trans (late' seen (by omega)).1.symm
      obtain ⟨-, room, live, columns⟩ := late' seen (by omega)
      generalize ((run m).wave g i).regs.sgpr c.best = best at found flag
      cases found with
      | place p small fits least =>
        have open' := flag.mpr ⟨same, fun none_ => by have := AllocRegs.not_all small; rw [none_] at this; exact absurd this (by decide)⟩
        rw [scc] at open'
        cases open'
      | none never => exact no_lowest columns known never (room live columns)
  refine ((Course.loop turns ⟨rests, .self _, (Keeps.refl _).mono (by simp) (by simp)⟩).weaken (fun _ _ holds => holds) (fun _ _ kept => kept)
    fun ends => ?_).append last.rises fun k after there => ?_
  · obtain ⟨reached, always⟩ := ends
    exact ⟨reached, fun k from_ k' from' => ⟨(always k' (by omega)).1.trans (always k from_).1.symm, (always k' (by omega)).2⟩⟩
  · obtain ⟨rests₁, kept₁, keeps, t, from_, before, step, lds, other, p, small, found, best⟩ := there
    obtain ⟨r, line, value, keeps'⟩ := scalar_step .lshlB32 c.best (.reg c.best) (.lit 5) ((run k).wave g i).regs
    refine (Course.line line steps (alone.later after) last rests₁ rfl).weaken (fun n later there => ?_) fun _ _ kept => kept₁.trans kept
    obtain ⟨rests₂, regs, kept₂⟩ := there
    rw [← regs] at value keeps'
    have first : (((run n).wave g i).regs.sgpr c.best).toNat = 32 * p := by
      rw [value]
      change (SOp2.lshlB32.eval (((run k).wave g i).regs.sgpr c.best) 5).toNat = _
      rw [best]
      clear * - small
      revert p
      decide +kernel
    refine ⟨rests₂, kept₁.trans kept₂, t, from_, by omega, step, (keeps.append keeps').mono (by clear * -; intro x; simp) (by clear * -; intro x; simp [AllocRegs.scalar]; tauto),
      lds, other, by omega, fun live columns => ?_⟩
    rw [first]
    rw [best] at found
    obtain ⟨fits, least, new⟩ : Fits which units (columnWord (run t) place) p ∧ (∀ p' < p, ¬Fits which units (columnWord (run t) place) p') ∧
        columnWord (run (t + 1)) place = shapeWord which units <<< p ||| columnWord (run t) place := by
      generalize same : BitVec.ofNat 32 p = best' at found
      generalize columnWord (run (t + 1)) place = word at found ⊢
      cases found with
      | place q small' fits least =>
        have : p = q := by
          have := congrArg BitVec.toNat same
          rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
          exact this
        subst this
        exact ⟨fits, least, rfl⟩
      | none => have := AllocRegs.not_all small; rw [same] at this; exact absurd this (by decide)
    exact ⟨lowest_of columns known small fits least, new ▸ columns.alloc known small fits⟩

theorem alloc_expected : AllocExpected Group waves := by
  intro program g i run c which n place from' top stop lane apart valid placed steps rests ready clean behind
  have course := allocates (live := fun _ => True) (own := fun _ _ => False) apart valid placed steps (fun _ _ _ _ _ _ never => never.elim) (fun _ never => never.elim) rests ready clean
  have done : ∀ k, from' ≤ k → (Rests g i stop (run k) ∧ Stay (fun _ => True) (fun _ _ => False) g run from' k ∧
      ∃ t, Allocated program g i c which n place run from' k t) → behind k := fun k after there => by
    obtain ⟨rests', -, t, all⟩ := there
    exact ⟨after, rests', all.keeps, run t, run (t + 1), ⟨run_reachable steps (Nat.le_of_lt all.after), all.step,
      run_reachable steps all.before⟩, all.lds, all.other, all.columns⟩
  refine ⟨fun k after => (course.safe k after).imp (fun ⟨k', after', before, there⟩ => ⟨k', before, done k' after' there⟩) fun low => low.1.1,
    fun fair ends => ?_⟩
  obtain ⟨k, after, there⟩ := course.fair fair ends
  exact ⟨k, done k after there⟩

/-- The registers before the atomic operation of `free`. -/
theorem AllocRegs.free_run (apart : c.Apart) {units place : Nat} (known : units ∈ unitCounts) (r : Regs) (ready : c.Ready r lane place (32 * units)) :
    ∃ r', Run (c.shape which ++ [.sop2 .lshrB32 c.t (.reg c.best) (.lit 5), .sop2 .lshlB32 c.m (.reg c.m) (.reg c.t),
        .sop2 .xorB32 c.m (.reg c.m) (.lit (-1)), .vop1 .mov c.fresh (.scalar (.reg c.m))]) r r' ∧
      (∀ p < 32, (r.sgpr c.best).toNat = 32 * p → (r'.vgpr c.fresh)[lane] = ~~~(shapeWord which units <<< p)) ∧
      c.Ready r' lane place (32 * units) ∧ Keeps r r' [c.fresh] [c.m, c.low, c.t, c.u] := by
  have single : Single r lane := ⟨ready.one⟩
  obtain ⟨-, ⟨bw, bm, bl, bt, bu⟩, -, ⟨ml, mt, mu⟩, -, tu⟩ := apart.scalar
  obtain ⟨r₁, run₁, shape₁, -, keeps₁⟩ := AllocRegs.shape_run (which := which) apart _ known ready.count
  obtain ⟨r₂, run₂, value₂, keeps₂⟩ := scalar_step .lshrB32 c.t (.reg c.best) (.lit 5) r₁
  obtain ⟨r₃, run₃, value₃, keeps₃⟩ := scalar_step .lshlB32 c.m (.reg c.m) (.reg c.t) r₂
  obtain ⟨r₄, run₄, value₄, keeps₄⟩ := scalar_step .xorB32 c.m (.reg c.m) (.lit (-1)) r₃
  obtain ⟨r₅, run₅, value₅, keeps₅⟩ := mov_scalar c.fresh c.m r₄
  change r₂.sgpr c.t = SOp2.lshrB32.eval (r₁.sgpr c.best) 5 at value₂
  change r₃.sgpr c.m = SOp2.lshlB32.eval (r₂.sgpr c.m) (r₂.sgpr c.t) at value₃
  change r₄.sgpr c.m = r₃.sgpr c.m ^^^ BitVec.allOnes 32 at value₄
  have keeps := (((keeps₁.append keeps₂).append keeps₃).append keeps₄).append keeps₅
  have keeps' : Keeps r r₅ [c.fresh] [c.m, c.low, c.t, c.u] := keeps.mono (by clear * -; simp) (by clear * -; intro x; simp; tauto)
  have scalar : [c.m, c.low, c.t, c.u] ⊆ c.scalar := by
    clear * -
    intro x
    simp [AllocRegs.scalar]
    tauto
  have fresh := ((((single.keep keeps₁ fun index member => apart.below _ (scalar member)).keep keeps₂ fun index member => apart.below _ (by
    clear * - member; simp [AllocRegs.scalar] at member ⊢; tauto)).keep keeps₃ fun index member => apart.below _ (by
    clear * - member; simp [AllocRegs.scalar] at member ⊢; tauto)).keep keeps₄ fun index member => apart.below _ (by
    clear * - member; simp [AllocRegs.scalar] at member ⊢; tauto)).writes value₅
  refine ⟨r₅, ?_, fun p small start => ?_, ready.keep apart keeps' (by simp [AllocRegs.vector]) scalar, keeps'⟩
  · have line := (((run₁.append run₂).append run₃).append run₄).append run₅
    simpa using line
  · have shift : r₂.sgpr c.t = BitVec.ofNat 32 p := by
      rw [value₂, keeps₁.2 _ (by simp [bm, bl, bt, bu])]
      apply BitVec.eq_of_toNat_eq
      change (r.sgpr c.best >>> 5).toNat = _
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, start]
      omega
    rw [fresh, value₄, value₃, shift, AllocRegs.shift_eq _ small, keeps₂.2 _ (by simp [mt]), shape₁, BitVec.xor_allOnes]

/-- The word with the bits of an allocation cleared. -/
theorem Columns.free {live : Live} {word word' : Word} {first units : Nat} (columns : Columns live word) (known : units ∈ unitCounts)
    (held : ∀ rank ∈ ranksOf which, (first, 32 * units) ∈ live rank)
    (cleared : ∀ p < 32, first = 32 * p → word' = word &&& ~~~(shapeWord which units <<< p)) :
    Columns (live.dealloc (ranksOf which) first (32 * units)) word' := by
  obtain ⟨rank, member⟩ : ∃ rank, rank ∈ ranksOf which := by cases which <;> simp [ranksOf]
  obtain ⟨-, divides, room⟩ := columns.valid rank _ (held rank member)
  obtain ⟨p, small, start, aligned⟩ := column_unit known divides room
  cases start
  rw [cleared p (by omega) rfl]
  exact columns.dealloc known small aligned held

theorem dealloc_expected : DeallocExpected Group waves := by
  intro program g i own start c which n place lane apart valid ready clean
  obtain ⟨units, known, rfl⟩ := valid.units
  obtain ⟨r, line, fresh, ready', -⟩ := AllocRegs.free_run (which := which) apart known _ ready
  refine (Performs.run line).append fun m₁ steps₁ after₁ => ?_
  rw [← after₁.regs] at fresh ready'
  refine (performs_atom (space := .global) ready'.one ready'.place (clean.later steps₁)).weaken fun m _ done => ?_
  obtain ⟨before, after, atoms⟩ := done
  have step := atoms.step
  refine ⟨before, after, atoms.takes.widen steps₁ .start, ?_, step.place.2, fun live columns => ?_⟩
  · funext h
    by_cases same : h = g
    · rw [same]
      exact step.other .lds (by decide)
    · exact step.groups h same
  · intro first held
    refine columns.free known held fun p small start' => step.place.1.trans ?_
    rw [fresh p small start']
    rfl

end AMDGPU.Lowering.Rows
