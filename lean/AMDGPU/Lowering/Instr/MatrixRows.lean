import AMDGPU.Lowering.Instr.MatrixRowsSpec
import AMDGPU.Lowering.Instr.Gather
import AMDGPU.Lowering.Instr.Layout
import AMDGPU.Lowering.Instr.TensorRow
import AMDGPU.Lowering.Instr.Phase

/-! Proofs for `ldmatrix` and `stmatrix` as whole rows. -/

namespace AMDGPU.Lowering.Rows

variable {Group : Type} [DecidableEq Group] {waves : Nat} {program : Program} {g : Group} {i : Fin waves}
  {own : Space → Nat → Prop}

/-- Instructions that each write one VGPR, whose operands are not written before. -/
theorem vector_list (instr : Nat → Instr) (dst : Nat → Nat) (value : Nat → Regs → Fin 64 → Word)
    (effect : ∀ k r next, (instr k).effect r next = .regs [.v (dst k) r.exec (Vector.ofFn (value k r))] next)
    (r : Regs) (n : Nat) (stable : ∀ k < n, ∀ q, Keeps r q ((List.range k).map dst) [] → value k q = value k r) :
    ∃ r', Run ((List.range n).map instr) r r' ∧ Keeps r r' ((List.range n).map dst) [] ∧
      ∀ k < n, (∀ later, k < later → later < n → dst later ≠ dst k) → ∀ lane : Fin 64,
        (r'.vgpr (dst k))[lane] = (r.vgpr (dst k))[lane] ∧ r.exec[lane] = false ∨
        r.exec[lane] = true ∧ (r'.vgpr (dst k))[lane] = value k r lane := by
  suffices strong : ∃ r', Run ((List.range n).map instr) r r' ∧ Keeps r r' ((List.range n).map dst) [] ∧
      (∀ (index : Nat) (lane : Fin 64), r.exec[lane] = false → (r'.vgpr index)[lane] = (r.vgpr index)[lane]) ∧
      ∀ k < n, (∀ later, k < later → later < n → dst later ≠ dst k) → ∀ lane : Fin 64, r.exec[lane] = true →
        (r'.vgpr (dst k))[lane] = value k r lane by
    obtain ⟨r', run, keeps, off, on⟩ := strong
    refine ⟨r', run, keeps, fun k small last lane => ?_⟩
    cases active : r.exec[lane] with
    | false => exact .inl ⟨off _ lane active, rfl⟩
    | true => exact .inr ⟨rfl, on k small last lane active⟩
  induction n with
  | zero => exact ⟨r, .nil r, Keeps.refl r, fun _ _ _ => rfl, fun _ impossible => absurd impossible (Nat.not_lt_zero _)⟩
  | succ n step =>
    obtain ⟨r₁, run₁, keeps₁, off₁, values₁⟩ := step fun k small => stable k (by omega)
    obtain ⟨r₂, run₂, writes₂, keeps₂⟩ := vector_step (r := r₁) (instr := instr n) (value := value n r₁) (effect n r₁)
    have exec := keeps₁.sameExec (by simp)
    refine ⟨r₂, ?_, (keeps₁.append keeps₂).mono (by simp [List.range_succ]) (by simp), fun index lane off => ?_,
      fun k small last lane on => ?_⟩
    · rw [List.range_succ, List.map_append]
      exact run₁.append run₂
    · by_cases here : index = dst n
      · subst here
        have written := writes₂ lane
        rw [exec, off] at written
        exact written.trans (off₁ _ lane off)
      · have same : r₂.vgpr index = r₁.vgpr index := keeps₂.1 _ (by simpa using here)
        simp only [same]
        exact off₁ index lane off
    · by_cases new : k = n
      · subst new
        rw [writes₂.active lane (by rw [exec]; exact on), stable k (by omega) r₁ keeps₁]
      · have same : r₂.vgpr (dst k) = r₁.vgpr (dst k) := keeps₂.1 _ (by simpa using (last n (by omega) (by omega)).symm)
        simp only [same]
        exact values₁ k (by omega) (fun later above below => last later above (by omega)) lane on

namespace MatrixMove

variable (c : MatrixMove)

theorem half_val (part : Nat) : (half part).val = part % 2 := rfl

/-- The address of a half, by the lane that holds the row address. -/
theorem place_eq (r : Regs) (lane : Fin 64) (part : Nat) : c.place r lane part =
    c.rows r lane (matrixRowLane c.trans (part / 2) lane (half part)) + matrixDistance c.trans lane (half part) := by
  obtain ⟨plain, turned⟩ := matrix_layout_expected.1 (c.rows r lane) (part / 2) lane (half part)
  rw [half_val] at plain turned
  cases kind : c.trans
  · simp only [place, kind, Bool.false_eq_true, ite_false]
    exact plain.symm
  · simp only [place, kind, ite_true]
    exact turned.symm

theorem distance_small (lane : Fin 64) (part : Nat) : matrixDistance c.trans lane (half part) < 16 := by
  have := half_val part
  simp only [matrixDistance, this]
  split_ifs <;> omega

theorem row_small (lane : Fin 64) (part : Nat) (inside : part < 2 * c.count) :
    matrixRowLane c.trans (part / 2) lane (half part) < 8 * c.count := by
  have := half_val part
  simp only [matrixRowLane, this]
  split_ifs <;> omega

theorem addresses_run (r : Regs) (apart : c.Apart) (aligned : c.Aligned r) :
    ∃ q, Run c.addresses r q ∧ Keeps r q ((List.range 16).map (c.v + ·)) [c.s] ∧
      ∀ lane : Fin 64, r.exec[lane] = true → ∀ part < 2 * c.count,
        ((q.vgpr (c.v + part))[lane]).toNat = c.place r lane part := by
  have count := apart.count
  have free := apart.free
  have addr := apart.addr
  obtain ⟨r₁, run₁, rows, keeps₁⟩ := gather_expected c.s c.v (2 * c.count)
    (fun part lane => .of c.addr (laneOfWarp lane (matrixRowLane c.trans (part / 2) lane (half part)))) r (by
      rintro _ _ _ _ _ ⟨⟩
      omega)
  obtain ⟨r₂, run₂, distances, keeps₂⟩ := gather_expected c.s (c.v + 8) (2 * c.count)
    (fun part lane => .word (BitVec.ofNat 32 (matrixDistance c.trans lane (half part)))) r₁ (by rintro _ _ _ _ _ ⟨⟩)
  obtain ⟨r₃, run₃, keeps₃, sums⟩ := vector_list
    (fun part => .vop2 .addU32 (c.v + part) (.vgpr (c.v + 8 + part)) (.vgpr (c.v + part))) (c.v + ·)
    (fun part q lane => (q.vgpr (c.v + 8 + part))[lane] + (q.vgpr (c.v + part))[lane]) (fun _ _ _ => rfl) r₂ (2 * c.count)
    fun part small q keeps => by
      funext lane
      have first : q.vgpr (c.v + 8 + part) = r₂.vgpr (c.v + 8 + part) := keeps.1 _ (by simp; omega)
      have second : q.vgpr (c.v + part) = r₂.vgpr (c.v + part) := keeps.1 _ (by simp)
      simp only [first, second]
  have keeps₁₂ := keeps₁.append keeps₂
  have exec : r₂.exec = r.exec := keeps₁₂.sameExec (by simp; omega)
  refine ⟨r₃, run₁.append (run₂.append run₃), (keeps₁₂.append keeps₃).mono (fun index member => ?_) (by simp),
    fun lane on part small => ?_⟩
  · simp only [List.mem_append, List.mem_map, List.mem_range] at member ⊢
    rcases member with (⟨k, below, rfl⟩ | ⟨k, below, rfl⟩) | ⟨k, below, rfl⟩
    · exact ⟨k, by omega, rfl⟩
    · exact ⟨8 + k, by omega, by omega⟩
    · exact ⟨k, by omega, rfl⟩
  · have sum := (sums part small (fun later above _ => by omega) lane).resolve_left fun off => by
      rw [exec, on] at off
      cases off.2
    have kept : r₂.vgpr (c.v + part) = r₁.vgpr (c.v + part) := keeps₂.1 _ (by simp; omega)
    rw [sum.2, distances part small lane]
    simp only [kept]
    rw [rows part small lane, c.place_eq]
    simp only [Origin.value]
    have base := aligned lane on _ (c.row_small lane part small)
    have near := c.distance_small lane part
    simp only [MatrixMove.rows] at base ⊢
    have bound := ((r.vgpr c.addr)[laneOfWarp lane (matrixRowLane c.trans (part / 2) lane (half part))]).isLt
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega

end MatrixMove

/-! ### Loads -/

theorem half_bytes (low high : Word) (small : low.toNat < 2 ^ 16) (half byte : Nat) (h : half < 2) (b : byte < 2) :
    wordByte (VOp3.eval .lshlOr high 16 low) (2 * half + byte) = wordByte (if half = 0 then low else high) byte := by
  have value : VOp3.eval .lshlOr high 16 low = high <<< 16 ||| low := rfl
  rw [value]
  apply BitVec.eq_of_getLsbD_eq
  intro bit inside
  simp only [wordByte, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, inside, decide_true, Bool.true_and]
  have top : ∀ k, 16 ≤ k → low.getLsbD k = false := fun k above =>
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide) above))
  interval_cases half
  · simp only [ite_true]
    rw [decide_eq_true (show 8 * (2 * 0 + byte) + bit < 16 by omega)]
    simp
  · rw [top _ (by omega), ite_eq_right (by decide), Bool.or_false,
      decide_eq_true (show 8 * (2 * 1 + byte) + bit < 32 by omega),
      decide_eq_false (show ¬8 * (2 * 1 + byte) + bit < 16 by omega)]
    simp only [Bool.not_false, Bool.true_and]
    congr 1
    omega

theorem low_half_word (word : Word) : ((NarrowLoad.mk true false .word).value word 0).toNat < 2 ^ 16 ∧
    ∀ byte < 2, wordByte ((NarrowLoad.mk true false .word).value word 0) byte = wordByte word byte := by
  have value : (NarrowLoad.mk true false .word).value word 0 = (word.extractLsb' 0 16).setWidth 32 := rfl
  rw [value]
  refine ⟨by rw [BitVec.toNat_setWidth]; exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (BitVec.isLt _), fun byte below => ?_⟩
  apply BitVec.eq_of_getLsbD_eq
  intro bit inside
  simp only [wordByte, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, inside, decide_true, Bool.true_and, Nat.zero_add,
    show 8 * byte + bit < 32 by omega, show 8 * byte + bit < 16 by omega]

/-- A 16-bit load from LDS into a word. -/
theorem load_half (r : Regs) (addr dst : Nat) :
    ∃ op, (∀ next, (Instr.narrowLoad ⟨true, false, .word⟩ dst (.lds addr 0)).effect r next = .memory .lgkm op) ∧
      ∀ (m : Machine Group waves) (g : Group) (i : Fin waves) (rest : Wave) (result : Completion), m.Allows g op result →
        let q := ((m.complete g i op rest result).wave g i).regs
        (∀ lane : Fin 64, r.exec[lane] = true → ((q.vgpr dst)[lane]).toNat < 2 ^ 16 ∧
          ∀ byte < 2, m.Visible g .vector .lds (((r.vgpr addr)[lane]).toNat + byte) (wordByte (q.vgpr dst)[lane] byte)) ∧
        Keeps rest.regs q [dst] [] ∧ ∀ space, (m.complete g i op rest result).memory g space = m.memory g space := by
  let form : NarrowLoad := ⟨true, false, .word⟩
  let places : Lanes (Option Nat) := (Location.address
    ⟨.lds, some .lgkm, 0, none, Vector.ofFn fun lane => ((r.vgpr addr)[lane]).toNat + 0⟩ 0)
  have place : ∀ lane : Fin 64, places[lane] = some ((r.vgpr addr)[lane]).toNat := fun lane => by simp [places, Location.address]
  let op : Pending := .nload .lds form dst r.exec places (Vector.replicate 64 0)
  refine ⟨op, fun _ => rfl, fun m g i rest result allowed => ?_⟩
  have value : ∀ lane : Fin 64, (((m.complete g i op rest result).wave g i).regs.vgpr dst)[lane] =
      if r.exec[lane] then form.value ((places[lane].map (result.views 0 lane).read).getD 0) 0
      else (rest.regs.vgpr dst)[lane] := fun lane => by
    rw [complete_wave]
    change ((rest.regs.set (.v dst r.exec (Vector.ofFn fun lane =>
      form.value ((places[lane].map (result.views 0 lane).read).getD 0) (Vector.replicate 64 (0 : Word))[lane]))).vgpr dst)[lane] = _
    simp
  obtain ⟨global, lds⟩ := complete_no_stores m g i op rest (fun _ => rfl) allowed
  refine ⟨fun lane on => ?_, ⟨fun index outside => ?_, fun _ _ => ?_⟩,
    fun space => by cases space <;> simp only [Machine.memory, global, lds]⟩
  · rw [value, ite_eq_left on, place]
    obtain ⟨small, bytes⟩ := low_half_word ((result.views 0 lane).read ((r.vgpr addr)[lane]).toNat)
    refine ⟨small, fun byte below => ?_⟩
    change m.Visible g .vector .lds _ (wordByte (form.value ((result.views 0 lane).read ((r.vgpr addr)[lane]).toNat) 0) byte)
    rw [bytes byte below, Memory.wordByte_read _ _ _ (by omega)]
    exact allowed.views nofun 0 lane _
  · rw [complete_wave]
    change (rest.regs.set (.v dst r.exec _)).vgpr index = _
    rw [vgpr_set_v, ite_eq_right (by simpa using outside)]
  · rw [complete_wave]
    rfl

theorem load_matrix_row_expected : LoadMatrixRowExpected Group waves := by
  intro program g i own start c apart r aligned
  have count := apart.count
  have free := apart.free
  obtain ⟨q, run, keeps, placed⟩ := c.addresses_run r apart aligned
  have exec : q.exec = r.exec := keeps.sameExec (by simp; omega)
  let temps : List Nat := (List.range 8).map (c.v + 16 + ·)
  refine (Performs.run run).append fun m₀ reach₀ after₀ => ?_
  refine (Performs.each (List.range (2 * c.count)) _ (fun done m => Keeps q (m.wave g i).regs temps [] ∧
    OwnSame own g start m ∧ ∀ part ∈ done, ∀ lane : Fin 64, r.exec[lane] = true →
      (((m.wave g i).regs.vgpr (c.v + 16 + part))[lane]).toNat < 2 ^ 16 ∧ ∀ byte < 2,
        Seen program g start m .lds (c.place r lane part + byte)
          (wordByte ((m.wave g i).regs.vgpr (c.v + 16 + part))[lane] byte)) m₀ ?_ ?_).append fun m₁ reach₁ holds => ?_
  · exact ⟨after₀.regs ▸ (Keeps.refl q).mono (by simp) (by simp), after₀.same, fun _ member => absurd member List.not_mem_nil⟩
  · rintro done part rest split m reached ⟨kept, same, loaded⟩
    obtain ⟨inside, fresh, below⟩ := range_split split
    have execM : (m.wave g i).regs.exec = r.exec := (kept.sameExec (by simp)).trans exec
    obtain ⟨op, effect, lands⟩ := load_half (Group := Group) (waves := waves) (m.wave g i).regs (c.v + part) (c.v + 16 + part)
    refine (Performs.memory (queue := .lgkm) (op := op) effect (Instr.narrowLoad_calm (effect 0))).weaken fun m' reached' done₁ => ?_
    obtain ⟨at₁, rest₁, result₁, done₁⟩ := done₁
    obtain ⟨values, keeps₁, memory⟩ := lands at₁ g i rest₁ result₁ done₁.allowed
    rw [done₁.regs] at keeps₁
    rw [← done₁.kept] at keeps₁ values
    refine ⟨kept.trans (keeps₁.mono (by simp [temps]; omega) (by simp)), fun space' byte mine => ?_, fun old member lane on => ?_⟩
    · rw [done₁.same' _ _ mine]
      rw [memory]
      exact (done₁.same _ _ mine).trans (same _ _ mine)
    · by_cases new : old = part
      · subst new
        obtain ⟨small, visible⟩ := values lane (by rw [execM]; exact on)
        refine ⟨small, fun byte below => ?_⟩
        have value := visible byte below
        have same : (m.wave g i).regs.vgpr (c.v + old) = q.vgpr (c.v + old) := kept.1 _ (by simp [temps]; omega)
        simp only [same] at value
        rw [placed lane on old inside] at value
        exact ⟨at₁, reach₀.trans (reached.trans done₁.before), (Machine.Reachable.start.step done₁.lands).trans done₁.after, value⟩
      · have old' : old ∈ done := (List.mem_append.mp member).resolve_right fun one => new (List.mem_singleton.mp one)
        have still : (m'.wave g i).regs.vgpr (c.v + 16 + old) = (m.wave g i).regs.vgpr (c.v + 16 + old) :=
          keeps₁.1 _ (by simpa using new)
        simp only [still]
        obtain ⟨small, bytes⟩ := loaded old old' lane on
        exact ⟨small, fun byte inside => (bytes byte inside).later reached'⟩
  · obtain ⟨kept, same, loaded⟩ := holds
    have execM : (m₁.wave g i).regs.exec = r.exec := (kept.sameExec (by simp)).trans exec
    obtain ⟨r₂, run₂, keeps₂, joined⟩ := vector_list
      (fun k => .vop3 .lshlOr (c.regs k) (.vgpr (c.v + 16 + (2 * k + 1))) (.scalar (.lit 16)) (.vgpr (c.v + 16 + 2 * k))) c.regs
      (fun k q lane => VOp3.eval .lshlOr (q.vgpr (c.v + 16 + (2 * k + 1)))[lane] 16 (q.vgpr (c.v + 16 + 2 * k))[lane])
      (fun _ _ _ => rfl) (m₁.wave g i).regs c.count fun k small q keeps => by
        funext lane
        have away : ∀ part : Nat, part < 8 → q.vgpr (c.v + 16 + part) = (m₁.wave g i).regs.vgpr (c.v + 16 + part) := fun part inside =>
          keeps.1 _ fun member => by
            obtain ⟨other, below, equal⟩ := List.mem_map.mp member
            have equal : c.regs other = c.v + 16 + part := equal
            have := apart.regs other (by have := List.mem_range.mp below; omega)
            omega
        simp only [away _ (show 2 * k + 1 < 8 by omega), away _ (show 2 * k < 8 by omega)]
    refine (Performs.run run₂).weaken fun m₂ reach₂ after₂ => ?_
    rw [after₂.regs]
    refine ⟨fun k small last lane => ?_, same.trans after₂.same, (keeps₂.sameExec (by simp)).trans execM, ?_⟩
    · have value := joined k small last lane
      rw [execM] at value
      refine value.imp (fun ⟨kept', off⟩ => ⟨kept'.trans ?_, off⟩) fun ⟨on, value⟩ => ⟨on, fun half h byte b => ?_⟩
      · have away := apart.regs k small
        have first : (m₁.wave g i).regs.vgpr (c.regs k) = r.vgpr (c.regs k) := by
          rw [kept.1 _ (by simp [temps]; omega), keeps.1 _ (by simp; omega)]
        simp only [first]
      · obtain ⟨low, lowBytes⟩ := loaded (2 * k) (List.mem_range.mpr (by omega)) lane on
        obtain ⟨-, highBytes⟩ := loaded (2 * k + 1) (List.mem_range.mpr (by omega)) lane on
        rw [value, half_bytes _ _ low half byte h b]
        interval_cases half
        · exact (lowBytes byte b).later reach₂
        · exact (highBytes byte b).later reach₂
    · refine ((keeps.append kept).append keeps₂).mono (fun index member => ?_) (by simp [MatrixMove.sregs])
      simp only [List.mem_append, temps, List.mem_map, List.mem_range, MatrixMove.vregs] at member ⊢
      rcases member with (⟨k, below, rfl⟩ | ⟨k, below, rfl⟩) | member
      · exact .inl ⟨k, by omega, rfl⟩
      · exact .inl ⟨16 + k, by omega, by omega⟩
      · exact .inr member

/-! ### Stores -/

theorem shifted_byte (word : Word) (half byte : Nat) (h : half < 2) (b : byte < 2) :
    wordByte (VOp2.eval .lshrrev (BitVec.ofNat 32 (16 * half)) word) byte = wordByte word (2 * half + byte) := by
  have value : VOp2.eval .lshrrev (BitVec.ofNat 32 (16 * half)) word = word >>> ((BitVec.ofNat 32 (16 * half)).toNat % 32) := rfl
  have amount : (BitVec.ofNat 32 (16 * half)).toNat % 32 = 16 * half := by rw [BitVec.toNat_ofNat]; omega
  rw [value, amount]
  apply BitVec.eq_of_getLsbD_eq
  intro bit inside
  simp only [wordByte, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight, inside, decide_true, Bool.true_and]
  congr 1
  omega

theorem store_matrix_row_expected : StoreMatrixRowExpected Group waves := by
  intro program g i own start c apart r aligned items writes owned
  have count := apart.count
  have free := apart.free
  obtain ⟨q₁, run₁, keeps₁, placed₁⟩ := c.addresses_run r apart aligned
  have exec₁ : q₁.exec = r.exec := keeps₁.sameExec (by simp; omega)
  obtain ⟨q₂, run₂, keeps₂, halves⟩ := vector_list
    (fun part => .vop2 .lshrrev (c.v + 16 + part) (.scalar (.lit (BitVec.ofNat 32 (16 * (part % 2))))) (.vgpr (c.regs (part / 2))))
    (c.v + 16 + ·) (fun part q lane => VOp2.eval .lshrrev (BitVec.ofNat 32 (16 * (part % 2))) (q.vgpr (c.regs (part / 2)))[lane])
    (fun _ _ _ => rfl) q₁ (2 * c.count) fun part small q keeps => by
      funext lane
      have away := apart.regs (part / 2) (by omega)
      have same : q.vgpr (c.regs (part / 2)) = q₁.vgpr (c.regs (part / 2)) := keeps.1 _ (by simp; omega)
      simp only [same]
  have exec₂ : q₂.exec = r.exec := (keeps₂.sameExec (by simp)).trans exec₁
  obtain ⟨q, run₃, entry, keeps₃⟩ := copy_pair q₂ (c.s + 2) execReg
  have placed : ∀ lane : Fin 64, r.exec[lane] = true → ∀ part < 2 * c.count,
      ((q.vgpr (c.v + part))[lane]).toNat = c.place r lane part := fun lane on part small => by
    have same : q.vgpr (c.v + part) = q₁.vgpr (c.v + part) := by rw [keeps₃.1 _ (by simp), keeps₂.1 _ (by simp; omega)]
    simp only [same]
    exact placed₁ lane on part small
  have data : ∀ lane : Fin 64, r.exec[lane] = true → ∀ part < 2 * c.count, ∀ byte < 2,
      wordByte (q.vgpr (c.v + 16 + part))[lane] byte = wordByte (r.vgpr (c.regs (part / 2)))[lane] (2 * (part % 2) + byte) :=
    fun lane on part small byte inside => by
      have away := apart.regs (part / 2) (by omega)
      have value := (halves part small (fun later above _ => by omega) lane).resolve_left fun off => by
        rw [exec₁, on] at off
        cases off.2
      have same : q₁.vgpr (c.regs (part / 2)) = r.vgpr (c.regs (part / 2)) := keeps₁.1 _ (by simp; omega)
      simp only [keeps₃.1 _ List.not_mem_nil]
      rw [value.2]
      simp only [same]
      exact shifted_byte _ _ _ (Nat.mod_lt _ (by decide)) inside
  have total : Keeps r q c.vregs [c.s, c.s + 2, c.s + 3] := ((keeps₁.append keeps₂).append keeps₃).mono (fun index member => by
    simp only [List.mem_append, List.mem_map, List.mem_range, List.not_mem_nil, or_false, MatrixMove.vregs] at member ⊢
    rcases member with ⟨k, below, rfl⟩ | ⟨k, below, rfl⟩
    · exact ⟨k, by omega, rfl⟩
    · exact ⟨16 + k, by omega, by omega⟩) (by simp)
  have entry' : ∀ lane : Fin 64, q.mask (c.s + 2) lane = r.exec[lane] := fun lane => by rw [entry, ← exec_mask, exec₂]
  refine (Performs.run run₁).append fun m₁ reach₁ after₁ => ?_
  refine (Performs.run (after₁.regs ▸ run₂)).append fun m₂ reach₂ after₂ => ?_
  refine (Performs.run (after₂.regs ▸ run₃)).append fun m₀ reach₀ after₀ => ?_
  have same₀ : OwnSame own g start m₀ := (after₁.same.trans after₂.same).trans after₀.same
  refine (Performs.each items _ (fun done m => Keeps q (m.wave g i).regs [] [execReg, execReg + 1] ∧
    (∀ byte, own .lds byte → Landed done writes (fun item byte value => value = wordByte (r.vgpr (c.regs (item.2 / 2)))[item.1]
      (2 * (item.2 % 2) + (byte - c.place r item.1 item.2))) byte (start.lds g byte) (m.lds g byte)) ∧
    ∀ byte, own .global byte → m.global byte = start.global byte) m₀ ?_ ?_).append fun m₃ reach₃ holds => ?_
  · exact ⟨after₀.regs ▸ (Keeps.refl q).mono (by simp) (by simp), fun byte mine => .inl ⟨fun _ member => absurd member List.not_mem_nil,
      same₀ .lds byte mine⟩, fun byte mine => same₀ .global byte mine⟩
  · rintro done ⟨lane, part⟩ rest split m reached ⟨kept, landed, global⟩
    have member : (lane, part) ∈ items := by rw [split]; simp
    have inside : part < 2 * c.count := by
      obtain ⟨_, -, inner⟩ := List.mem_flatMap.mp member
      obtain ⟨p, small, equal⟩ := List.mem_map.mp inner
      cases equal
      exact List.mem_range.mp small
    obtain ⟨q', run', exec', keeps'⟩ := Transfer.lane_exec (m.wave g i).regs (c.s + 2) (by omega) lane
    rw [kept.sameMask (c.s + 2) (by simp; omega) (by simp; omega), entry'] at exec'
    have kept' : Keeps q q' [] [execReg, execReg + 1] := kept.trans keeps'
    refine (Performs.run run').append fun m₄ reach₄ after₄ => ?_
    obtain ⟨location, found, space, queue, address⟩ := lds_place q' (c.v + part)
    have here : r.exec[lane] = true → (location.address 0)[lane] = some (c.place r lane part) := fun on => by
      rw [address, ← placed lane on part inside]
      simp only [kept'.1 _ List.not_mem_nil]
    have only : ∀ other : Fin 64, q'.exec[other] = true → other = lane ∧ r.exec[lane] = true := fun other on => by
      rw [exec'] at on
      simpa only [Bool.and_eq_true, decide_eq_true_eq] using on
    obtain ⟨op, effect, lands⟩ := store_narrow_expected (Group := Group) (waves := waves) q' (.lds (c.v + part) 0) location .lgkm
      true (c.v + 16 + part) 0 found queue fun a b first second other =>
        absurd ((only a first.1).1.trans (only b second.1).1.symm) other
    refine (Performs.memory (queue := .lgkm) (op := op) (fun _ => by rw [after₄.regs]; exact effect)
      (Instr.narrowStore_calm effect)).weaken fun m' reached' stored => ?_
    obtain ⟨at₁, rest₁, result₁, done₁⟩ := stored
    obtain ⟨⟨written, away⟩, others, -, regs⟩ := lands at₁ g i rest₁ result₁ done₁.allowed
    rw [space] at written away others
    have before : ∀ space byte, own space byte → at₁.memory g space byte = m.memory g space byte := fun space byte mine => by
      rw [done₁.same _ _ mine, after₄.same _ _ mine]
    refine ⟨by rw [done₁.kept, regs, done₁.regs, after₄.regs]; exact kept', fun byte mine => ?_, fun byte mine => ?_⟩
    · refine (landed byte mine).append (fun on => ?_) (fun off => ?_) fun _ _ holds => holds
      · obtain ⟨live, least, most⟩ := on
        change c.place r lane part ≤ byte at least
        change byte < c.place r lane part + 2 at most
        have value := written lane ⟨by rw [exec', live]; simp, by rw [here live]; rfl⟩ (byte - c.place r lane part)
          (by change byte - c.place r lane part < 2; omega)
        beta_reduce at value
        rw [here live, Option.getD_some, Nat.add_sub_cancel' least] at value
        change m'.memory g .lds byte = _
        rw [done₁.same' _ _ mine, value]
        simp only [kept'.1 _ List.not_mem_nil]
        exact data lane live part inside _ (by omega)
      · change m'.memory g .lds byte = m.memory g .lds byte
        rw [done₁.same' _ _ mine, ← before _ _ mine]
        refine away byte fun other on => ?_
        obtain ⟨rfl, live⟩ := only other on.1
        simp only [here live, Option.getD_some]
        by_contra close
        have least : c.place r other part ≤ byte := by omega
        have most : byte < c.place r other part + 2 := by simp only [ite_true] at close; omega
        exact off ⟨live, least, most⟩
    · change m'.memory g .global byte = _
      rw [done₁.same' _ _ mine, others _ (by decide), before _ _ mine]
      exact global byte mine
  · obtain ⟨kept, landed, global⟩ := holds
    obtain ⟨q', run', restored, keeps'⟩ := copy_pair (m₃.wave g i).regs execReg (c.s + 2)
    refine (Performs.run run').weaken fun m₄ reach₄ after₄ => ?_
    refine ⟨fun byte mine => ?_, fun byte mine => (after₄.same .global byte mine).trans (global byte mine), ?_, ?_⟩
    · have same := after₄.same .lds byte mine
      change m₄.lds g byte = m₃.lds g byte at same
      rw [same]
      exact landed byte mine
    · rw [after₄.regs]
      refine Vector.ext fun lane bound => ?_
      change q'.exec[(⟨lane, bound⟩ : Fin 64)] = r.exec[(⟨lane, bound⟩ : Fin 64)]
      rw [exec_mask, restored, kept.sameMask (c.s + 2) (by simp; omega) (by simp; omega), entry']
    · rw [after₄.regs]
      exact ((total.append kept).append keeps').mono (by simp) (by simp [MatrixMove.sregs])

end AMDGPU.Lowering.Rows
