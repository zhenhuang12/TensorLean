import AMDGPU.Lowering.Instr.VoteRows

/-! Reading a register of every lane in turn, and the PTX `redux` on the warps of a wave. -/

namespace AMDGPU.Lowering.Rows

theorem ofNat_lane (lane : Fin 64) : Fin.ofNat 64 (BitVec.ofNat 32 lane.val).toNat = lane := by
  apply Fin.ext
  simp only [Fin.ofNat, BitVec.toNat_ofNat]
  omega

theorem read_lane (r : Regs) (dst src : Nat) (lane : Fin 64) :
    ∃ r', Run [.readlane dst src (.lit (BitVec.ofNat 32 lane))] r r' ∧ r'.sgpr dst = (r.vgpr src)[lane] ∧
      Keeps r r' [] [dst] := by
  refine ⟨_, run_single fun _ => rfl, ?_, fun _ _ => rfl, fun index outside => ?_⟩
  · change (if dst = dst then (r.vgpr src)[Fin.ofNat 64 (BitVec.ofNat 32 lane.val).toNat] else _) = _
    rw [ite_eq_left rfl]
    exact congrArg (fun lane : Fin 64 => (r.vgpr src)[lane]) (ofNat_lane lane)
  · simp only [List.mem_singleton] at outside
    simp [outside]

theorem write_lane (r : Regs) (dst src : Nat) (lane : Fin 64) :
    ∃ r', Run [.writelane dst (.reg src) (.lit (BitVec.ofNat 32 lane))] r r' ∧
      (∀ other : Fin 64, (r'.vgpr dst)[other] = if other = lane then r.sgpr src else (r.vgpr dst)[other]) ∧
      Keeps r r' [dst] [] := by
  refine ⟨_, run_single fun _ => rfl, fun other => ?_, fun index outside => ?_, fun _ _ => rfl⟩
  · have same : Fin.ofNat 64 (r.ssrc (.lit (BitVec.ofNat 32 lane.val))).toNat = lane := ofNat_lane lane
    simp only [setAll_cons, setAll_nil, vgpr_set_v, ite_true, same, Fin.getElem_fin, mergeLanes_get,
      Vector.getElem_ofFn, Vector.getElem_replicate, beq_iff_eq]
    rfl
  · simp only [List.mem_singleton] at outside
    simp [outside]

theorem write_lanes (dst src : Nat) (lanes : List (Fin 64)) (r : Regs) :
    ∃ r', Run (lanes.map fun lane : Fin 64 => .writelane dst (.reg src) (.lit (BitVec.ofNat 32 lane))) r r' ∧
      (∀ other : Fin 64, (r'.vgpr dst)[other] = if other ∈ lanes then r.sgpr src else (r.vgpr dst)[other]) ∧
      Keeps r r' [dst] [] := by
  induction lanes generalizing r with
  | nil => exact ⟨r, .nil r, fun _ => by simp, fun _ _ => rfl, fun _ _ => rfl⟩
  | cons lane lanes step =>
    obtain ⟨r₁, run₁, value₁, keeps₁⟩ := write_lane r dst src lane
    obtain ⟨r₂, run₂, value₂, keeps₂⟩ := step r₁
    refine ⟨r₂, run₁.append run₂, fun other => ?_, (keeps₁.append keeps₂).mono (by simp) (by simp)⟩
    rw [value₂ other, value₁ other, keeps₁.2 src (by simp)]
    simp only [List.mem_cons]
    by_cases first : other = lane <;> by_cases later : other ∈ lanes <;> simp [first, later]

theorem scan_step (op : ScanOp) (t : Scratch) (key number : Fin 64 → Nat) (lane : Fin 64) (r : Regs)
    (free : t.s + 16 ≤ execReg) (small : key lane < 2 ^ 32) (smallNumber : ∀ lane, number lane < 2 ^ 32)
    (numbers : ∀ own : Fin 64, r.exec[own] = true → (r.vgpr (t.v + 6))[own] = BitVec.ofNat 32 (number own)) :
    ∃ r', Run (scanStep op t key lane) r r' ∧
      (∀ own : Fin 64, r.exec[own] = true → (r'.vgpr (t.v + 7))[own] =
        if number own = key lane then op.eval (r.vgpr (t.v + 5))[lane] (r.vgpr (t.v + 7))[own]
        else (r.vgpr (t.v + 7))[own]) ∧
      Keeps r r' [t.v + 7, t.v + 8] [t.s, t.s + 2, t.s + 3] := by
  obtain ⟨r₁, run₁, value₁, keeps₁⟩ := read_lane r t.s (t.v + 5) lane
  obtain ⟨r₂, run₂, writes₂, keeps₂⟩ := vector_step (r := r₁)
    (instr := op.instr (t.v + 8) (.scalar (.reg t.s)) (.vgpr (t.v + 7)))
    (value := fun own => op.eval (r₁.sgpr t.s) (r₁.vgpr (t.v + 7))[own]) (by cases op <;> exact fun _ => rfl)
  obtain ⟨r₃, run₃, equal, keeps₃⟩ := compare_lanes (.u32 .eq) r₂ (t.s + 2) (.vgpr (t.v + 6))
    (.scalar (.lit (BitVec.ofNat 32 (key lane))))
  obtain ⟨r₄, run₄, writes₄, keeps₄⟩ := vector_step (r := r₃)
    (instr := .vcndmask (t.v + 7) (.vgpr (t.v + 7)) (.vgpr (t.v + 8)) (t.s + 2))
    (value := fun own => if r₃.mask (t.s + 2) own then (r₃.vgpr (t.v + 8))[own]
      else (r₃.vgpr (t.v + 7))[own]) fun _ => rfl
  have e₁ : r₁.exec = r.exec := keeps₁.sameExec (by simp only [List.mem_singleton]; omega)
  have e₂ : r₂.exec = r.exec := (keeps₂.sameExec (by simp)).trans e₁
  have e₃ : r₃.exec = r.exec :=
    (keeps₃.sameExec (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)).trans e₂
  refine ⟨r₄, ((run₁.append run₂).append run₃).append run₄, fun own active => ?_, ?_⟩
  · have number₂ : (r₂.vgpr (t.v + 6))[own] = BitVec.ofNat 32 (number own) := by
      rw [keeps₂.1 _ (by simp), keeps₁.1 _ (by simp)]
      exact numbers own active
    have old₁ : r₁.vgpr (t.v + 7) = r.vgpr (t.v + 7) := keeps₁.1 _ (by simp)
    have old₃ : r₃.vgpr (t.v + 7) = r.vgpr (t.v + 7) := by
      rw [keeps₃.1 _ (by simp), keeps₂.1 _ (by simp), old₁]
    have new₃ : (r₃.vgpr (t.v + 8))[own] = op.eval (r.vgpr (t.v + 5))[lane] (r.vgpr (t.v + 7))[own] := by
      rw [keeps₃.1 _ (by simp), writes₂.active own (by rw [e₁]; exact active), value₁, old₁]
    have side : r₃.mask (t.s + 2) own = decide (number own = key lane) := by
      rw [equal own, e₂, active, Bool.true_and, vsrc_vgpr, vsrc_scalar, ssrc_lit, number₂, equal_limit,
        BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (smallNumber own), Nat.mod_eq_of_lt small]
    rw [writes₄.active own (by rw [e₃]; exact active), side, new₃, old₃]
    simp only [decide_eq_true_eq]
  · exact (((keeps₁.append keeps₂).append keeps₃).append keeps₄).mono (by simp) (by simp)

/-- One turn of `scan` on values. -/
def scanValue (op : ScanOp) (key : Fin 64 → Nat) (value : Fin 64 → Word) (number : Nat) (total : Word)
    (lane : Fin 64) : Word :=
  if number = key lane then op.eval (value lane) total else total

theorem scan_steps (op : ScanOp) (t : Scratch) (key number : Fin 64 → Nat) (free : t.s + 16 ≤ execReg)
    (small : ∀ lane, key lane < 2 ^ 32) (smallNumber : ∀ lane, number lane < 2 ^ 32)
    (lanes : List (Fin 64)) (r : Regs)
    (numbers : ∀ own : Fin 64, r.exec[own] = true → (r.vgpr (t.v + 6))[own] = BitVec.ofNat 32 (number own)) :
    ∃ r', Run (lanes.flatMap (scanStep op t key)) r r' ∧
      (∀ own : Fin 64, r.exec[own] = true → (r'.vgpr (t.v + 7))[own] =
        lanes.foldl (scanValue op key (fun lane => (r.vgpr (t.v + 5))[lane]) (number own))
          (r.vgpr (t.v + 7))[own]) ∧
      Keeps r r' [t.v + 7, t.v + 8] [t.s, t.s + 2, t.s + 3] := by
  induction lanes generalizing r with
  | nil => exact ⟨r, .nil r, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  | cons lane lanes step =>
    obtain ⟨r₁, run₁, value₁, keeps₁⟩ :=
      scan_step op t key number lane r free (small lane) smallNumber numbers
    have e₁ : r₁.exec = r.exec :=
      keeps₁.sameExec (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
    have kept : r₁.vgpr (t.v + 6) = r.vgpr (t.v + 6) := keeps₁.1 _ (by simp)
    have source : r₁.vgpr (t.v + 5) = r.vgpr (t.v + 5) := keeps₁.1 _ (by simp)
    obtain ⟨r₂, run₂, value₂, keeps₂⟩ := step r₁ (by rw [e₁, kept]; exact numbers)
    refine ⟨r₂, run₁.append run₂, fun own active => ?_, (keeps₁.append keeps₂).mono (by simp) (by simp)⟩
    rw [value₂ own (by rw [e₁]; exact active), value₁ own active, source]
    rfl

theorem set_scalar (r : Regs) (dst : Nat) (value : Word) :
    ∃ r', Run [.smov dst (.lit value)] r r' ∧ r'.sgpr dst = value ∧ Keeps r r' [] [dst] := by
  refine ⟨_, run_single fun _ => rfl, ?_, fun _ _ => rfl, fun index outside => ?_⟩
  · simp
  · simp only [List.mem_singleton] at outside
    simp [outside]

/-- The registers that `scan` changes. -/
def Scratch.scanVregs (t : Scratch) : List Nat := [t.v + 5, t.v + 7, t.v + 8]
def Scratch.scanSregs (t : Scratch) : List Nat := [t.s, t.s + 2, t.s + 3]

theorem scan_run (op : ScanOp) (unit : Word) (t : Scratch) (key number : Fin 64 → Nat) (a : VSrc)
    (avoids : t.Avoids a) (free : t.s + 16 ≤ execReg)
    (small : ∀ lane, key lane < 2 ^ 32) (smallNumber : ∀ lane, number lane < 2 ^ 32) (r : Regs)
    (numbers : ∀ own : Fin 64, r.exec[own] = true → (r.vgpr (t.v + 6))[own] = BitVec.ofNat 32 (number own)) :
    ∃ r', Run (scan op unit t key a) r r' ∧
      (∀ own : Fin 64, r.exec[own] = true → (r'.vgpr (t.v + 7))[own] =
        (List.finRange 64).foldl (scanValue op key
          (fun lane => if r.exec[lane] then r.vsrc lane a else unit) (number own)) unit) ∧
      Keeps r r' t.scanVregs t.scanSregs := by
  obtain ⟨r₁, run₁, value₁, keeps₁⟩ := set_scalar r t.s unit
  obtain ⟨r₂, run₂, value₂, keeps₂⟩ := write_lanes (t.v + 5) t.s (List.finRange 64) r₁
  obtain ⟨r₃, run₃, writes₃, keeps₃⟩ := vector_step (r := r₂) (instr := .vop1 .mov (t.v + 5) a)
    (value := fun lane => r₂.vsrc lane a) fun _ => rfl
  obtain ⟨r₄, run₄, writes₄, keeps₄⟩ := vector_step (r := r₃)
    (instr := .vop1 .mov (t.v + 7) (.scalar (.reg t.s))) (value := fun _ => r₃.sgpr t.s) fun _ => rfl
  have e₁ : r₁.exec = r.exec := keeps₁.sameExec (by simp only [List.mem_singleton]; omega)
  have e₂ : r₂.exec = r.exec := (keeps₂.sameExec (by simp)).trans e₁
  have e₃ : r₃.exec = r.exec := (keeps₃.sameExec (by simp)).trans e₂
  have e₄ : r₄.exec = r.exec := (keeps₄.sameExec (by simp)).trans e₃
  have scalar₃ : r₃.sgpr t.s = unit := by
    rw [keeps₃.2 _ (by simp), keeps₂.2 _ (by simp), value₁]
  have source : ∀ lane : Fin 64, r₂.vsrc lane a = r.vsrc lane a := fun lane => by
    refine (keeps₂.sameSource a ?_ (by simp) lane).trans (keeps₁.sameSource a (by simp) ?_ lane)
    · intro index same
      have := avoids.1 index same
      simp only [List.mem_singleton]
      omega
    · intro index same
      have := avoids.2 index same
      simp only [List.mem_singleton]
      omega
  have values : (fun lane : Fin 64 => (r₄.vgpr (t.v + 5))[lane]) =
      fun lane : Fin 64 => if r.exec[lane] then r.vsrc lane a else unit := by
    funext lane
    rw [keeps₄.1 _ (by simp), writes₃ lane, value₂ lane, ite_eq_left (List.mem_finRange lane), value₁, e₂]
    exact congrArg (if r.exec[lane] then · else unit) (source lane)
  obtain ⟨r₅, run₅, value₅, keeps₅⟩ := scan_steps op t key number free small smallNumber (List.finRange 64) r₄
    (by
      rw [e₄, keeps₄.1 _ (by simp), keeps₃.1 _ (by simp), keeps₂.1 _ (by simp), keeps₁.1 _ (by simp)]
      exact numbers)
  refine ⟨r₅, ((run₁.append run₂).append (run₃.append run₄)).append run₅, fun own active => ?_, ?_⟩
  · rw [value₅ own (by rw [e₄]; exact active), values,
      writes₄.active own (by rw [e₃]; exact active), scalar₃]
  · refine ((((keeps₁.append keeps₂).append keeps₃).append keeps₄).append keeps₅).mono ?_ ?_ <;>
      simp [Scratch.scanVregs, Scratch.scanSregs]

/-- Lanes that hold the unit or have another key do not count. -/
theorem scan_filter (op : ScanOp) (unit : Word) (neutral : ∀ total, op.eval unit total = total)
    (key : Fin 64 → Nat) (active : Fin 64 → Bool) (value : Fin 64 → Word) (number : Nat)
    (lanes : List (Fin 64)) (total : Word) :
    lanes.foldl (scanValue op key (fun lane => if active lane then value lane else unit) number) total =
      ((lanes.filter fun lane => active lane && decide (key lane = number)).map value).foldl
        (fun total value => op.eval value total) total := by
  induction lanes generalizing total with
  | nil => rfl
  | cons lane lanes step =>
    rw [List.foldl_cons, step, List.filter_cons]
    by_cases same : key lane = number
    · cases on : active lane <;> simp [scanValue, same, on, neutral]
    · simp [scanValue, same, Ne.symm same]

/-! ### `redux` -/

theorem reading_injective (signed : Bool) {a b : Word} (same : reading signed a = reading signed b) : a = b :=
  BitVec.eq_of_toNat_eq (by rw [← wrap_reading signed a, ← wrap_reading signed b, same])

theorem reduce_neutral (op : Reduction) (signed : Bool) (total : Word) :
    (op.opcode signed).eval (op.unit signed) total = total := by
  cases op with
  | add => exact BitVec.zero_add total
  | and => exact BitVec.allOnes_and
  | or => exact BitVec.zero_or
  | xor => exact BitVec.zero_xor
  | min =>
    refine reading_injective signed ((reading_min signed _ total).trans (min_eq_right ?_))
    have := total.isLt
    have := BitVec.toInt_lt (x := total)
    cases signed
    · change (total.toNat : Int) ≤ (0xffffffff : Nat)
      omega
    · change total.toInt ≤ 0x7fffffff
      omega
  | max =>
    refine reading_injective signed ((reading_max signed _ total).trans (max_eq_right ?_))
    have := BitVec.le_toInt (x := total)
    cases signed
    · exact Int.natCast_nonneg _
    · change -0x80000000 ≤ total.toInt
      omega

theorem reads_words (signed : Bool) (words : List Word) :
    (words.map (·.toNat)).map (IntType.read ⟨signed, .w32⟩) = words.map (reading signed) := by
  rw [List.map_map]
  exact List.map_congr_left fun word _ => reading_word signed word

/-- A fold on words and a fold on their readings that agree at each turn. -/
theorem fold_readings (signed : Bool) (combine : Word → Word → Word) (whole : Int → Int → Int)
    (measure : Word → Int)
    (turn : ∀ total word, measure (combine word total) = whole (measure total) (reading signed word))
    (words : List Word) (total : Word) :
    measure (words.foldl (fun total word => combine word total) total) =
      (words.map (reading signed)).foldl whole (measure total) := by
  induction words generalizing total with
  | nil => rfl
  | cons word words step => rw [List.foldl_cons, step, turn, List.map_cons, List.foldl_cons]

theorem sum_words (signed : Bool) (words : List Word) (total : Word) :
    (words.foldl (fun total word => VOp2.addU32.eval word total) total).toNat =
      (((total.toNat : Int) + (words.map (reading signed)).sum) % 2 ^ 32).toNat := by
  induction words generalizing total with
  | nil =>
    have := total.isLt
    simp only [List.foldl_nil, List.map_nil, List.sum_nil]
    omega
  | cons word words step =>
    have value : (VOp2.addU32.eval word total).toNat = (word.toNat + total.toNat) % 2 ^ 32 :=
      BitVec.toNat_add word total
    have own := wrap_reading signed word
    simp only [RegWidth.wrap, RegWidth.bits] at own
    rw [List.foldl_cons, step, value, List.map_cons, List.sum_cons]
    omega

theorem wrap_natural (word : Word) : RegWidth.wrap .w32 (word.toNat : Int) = word.toNat := by
  have := word.isLt
  simp only [RegWidth.wrap, RegWidth.bits]
  omega

theorem reduce_words (op : Reduction) (signed : Bool) (words : List Word) (some_ : words ≠ []) :
    op.result signed (words.map (·.toNat)) =
      some (words.foldl (fun total word => (op.opcode signed).eval word total) (op.unit signed)).toNat := by
  have back := fun word : Word => wrap_reading signed word
  have bitwise : ∀ (whole : Nat → Nat → Nat) (combine : Word → Word → Word),
      (∀ a b, (combine b a).toNat = whole a.toNat b.toNat) → ∀ total : Word,
      ((words.map (reading signed)).foldl (fun a b => (whole (RegWidth.w32.wrap a) (RegWidth.w32.wrap b) : Int))
        (total.toNat : Int) % 2 ^ 32).toNat =
        (words.foldl (fun total word => combine word total) total).toNat := by
    intro whole combine same total
    rw [← fold_readings signed combine _ (fun word => (word.toNat : Int)) (fun total word => by
      rw [wrap_natural, wrap_reading, same]) words total]
    exact wrap_natural _
  obtain ⟨first, rest, rfl⟩ := List.exists_cons_of_ne_nil some_
  have extreme : ∀ (whole : Int → Int → Int) (combine : Word → Word → Word),
      (∀ a b, reading signed (combine a b) = whole (reading signed a) (reading signed b)) →
      (∀ a b, whole a b = whole b a) → ∀ start : Word,
      (((rest.map (reading signed)).foldl whole (reading signed start)) % 2 ^ 32).toNat =
        (rest.foldl (fun total word => combine word total) start).toNat := by
    intro whole combine same comm start
    rw [← fold_readings signed combine whole (reading signed) (fun total word => by rw [same, comm]) rest start]
    exact back _
  have start (extreme : op = .min ∨ op = .max) :
      (op.opcode signed).eval first (op.unit signed) = first := by
    refine Eq.trans (reading_injective signed ?_) (reduce_neutral op signed first)
    rcases extreme with rfl | rfl
    · exact (reading_min signed _ _).trans ((min_comm _ _).trans (reading_min signed _ _).symm)
    · exact (reading_max signed _ _).trans ((max_comm _ _).trans (reading_max signed _ _).symm)
  simp only [Reduction.result, reads_words]
  cases op
  case add =>
    refine congrArg some ?_
    have sum := sum_words signed (first :: rest) 0
    simp only [show (0 : Word).toNat = 0 from rfl, Nat.cast_zero, zero_add] at sum
    exact sum.symm
  case and => exact congrArg some (bitwise (· &&& ·) VOp2.and.eval (fun a b => by
    rw [Nat.and_comm]; exact BitVec.toNat_and b a) (-1))
  case or => exact congrArg some (bitwise (· ||| ·) VOp2.or.eval (fun a b => by
    rw [Nat.or_comm]; exact BitVec.toNat_or b a) 0)
  case xor => exact congrArg some (bitwise (· ^^^ ·) VOp2.xor.eval (fun a b => by
    rw [Nat.xor_comm]; exact BitVec.toNat_xor b a) 0)
  case min =>
    change Option.map _ ((first :: rest).map (reading signed)).min? = _
    rw [List.map_cons, List.min?_cons', List.foldl_cons, start (.inl rfl)]
    exact congrArg some (extreme min _ (reading_min signed) min_comm first)
  case max =>
    change Option.map _ ((first :: rest).map (reading signed)).max? = _
    rw [List.map_cons, List.max?_cons', List.foldl_cons, start (.inr rfl)]
    exact congrArg some (extreme max _ (reading_max signed) max_comm first)

theorem scan_regs (t : Scratch) : t.scanVregs ⊆ t.vregs ∧ t.scanSregs ⊆ t.sregs := by
  constructor <;> intro index member <;>
    simp only [Scratch.scanVregs, Scratch.scanSregs, List.mem_cons, List.not_mem_nil, or_false] at member <;>
    simp only [mem_vregs, mem_sregs] <;> omega

theorem warp_number : ∀ lane : Fin 64,
    VOp2.lshrrev.eval 5 (BitVec.ofNat 32 lane) = BitVec.ofNat 32 (lane.val / 32) := by decide

theorem reduce_rows_expected : ReduceRowsExpected := by
  intro op signed t dst a r dstAvoids aAvoids free
  have outside := dstAvoids.1 dst rfl
  obtain ⟨r₁, run₁, lanes₁, keeps₁⟩ := lane_number t r
  obtain ⟨r₂, run₂, writes₂, keeps₂⟩ := vector_step (r := r₁)
    (instr := .vop2 .lshrrev (t.v + 6) (.scalar (.lit 5)) (.vgpr t.v))
    (value := fun lane => VOp2.lshrrev.eval 5 (r₁.vgpr t.v)[lane]) fun _ => rfl
  have e₁ : r₁.exec = r.exec := keeps₁.sameExec (by simp)
  have e₂ : r₂.exec = r.exec := (keeps₂.sameExec (by simp)).trans e₁
  have before := (keeps₁.append keeps₂)
  have source : ∀ lane : Fin 64, r₂.vsrc lane a = r.vsrc lane a := fun lane => by
    refine before.sameSource a ?_ (by simp) lane
    intro index same
    have := aAvoids.1 index same
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false]
    omega
  obtain ⟨r₃, run₃, value₃, keeps₃⟩ := scan_run (.integer (op.opcode signed)) (op.unit signed) t (·.val / 32)
    (·.val / 32) a aAvoids free (fun lane => by omega) (fun lane => by omega) r₂ (by
      intro own active
      rw [e₂] at active
      rw [writes₂.active own (by rw [e₁]; exact active), lanes₁ own active]
      exact warp_number own)
  obtain ⟨r₄, run₄, writes₄, keeps₄⟩ := vector_step (r := r₃) (instr := .vop1 .mov dst (.vgpr (t.v + 7)))
    (value := fun lane => (r₃.vgpr (t.v + 7))[lane]) fun _ => rfl
  have e₃ : r₃.exec = r.exec := (keeps₃.sameExec (by
    simp only [Scratch.scanSregs, List.mem_cons, List.not_mem_nil, or_false]; omega)).trans e₂
  have all := before.append keeps₃
  refine ⟨r₄, ((run₁.append run₂).append run₃).append run₄, fun lane active => ?_, fun lane inactive => ?_, ?_⟩
  · rw [writes₄.active lane (by rw [e₃]; exact active), value₃ lane (by rw [e₂]; exact active)]
    simp only [e₂, source]
    rw [scan_filter (.integer (op.opcode signed)) _ (reduce_neutral op signed) _ (fun lane => r.exec[lane]) (fun lane => r.vsrc lane a)]
    have words := reduce_words op signed ((members r lane).map fun other => r.vsrc other a) (by
      intro none
      have := mem_lane r lane active
      rw [List.map_eq_nil_iff.mp none] at this
      cases this)
    rw [List.map_map] at words
    exact words
  · rw [writes₄ lane, e₃, inactive]
    simp only [Bool.false_eq_true, ite_false]
    rw [all.1 dst (by
      simp only [Scratch.scanVregs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]; omega)]
  · refine (all.append keeps₄).mono ?_ ?_
    · intro index member
      simp only [Scratch.scanVregs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member
      simp only [List.mem_cons, mem_vregs]
      omega
    · intro index member
      simp only [Scratch.scanSregs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or] at member
      simp only [mem_sregs]
      omega

end AMDGPU.Lowering.Rows
