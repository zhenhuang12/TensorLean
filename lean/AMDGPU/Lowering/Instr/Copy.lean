import AMDGPU.Lowering.Instr.CopySpec
import AMDGPU.Lowering.Instr.MemoryRows
import AMDGPU.Lowering.Instr.Bulk

/-! Proofs for copies. -/

namespace AMDGPU.Lowering.Rows

variable {Group : Type} [DecidableEq Group] {waves : Nat}

/-- An address depends on its own registers, and a flat one also on `EXEC`. -/
theorem locate_congr {r r' : Regs} {address : Address} {location : Location} {queue : Queue}
    (found : r.locate address = some location) (queued : location.queue = some queue)
    (vector : ∀ index ∈ Instr.addressRegs address, r'.vgpr index = r.vgpr index)
    (scalar : ∀ index ∈ Instr.addressScalars address, r'.sgpr index = r.sgpr index)
    (exec : queue = .flat → r'.exec = r.exec) : r'.locate address = some location := by
  cases address with
  | buffer addr resource offset =>
    have same : r'.buffer? resource = r.buffer? resource := by
      simp only [Regs.buffer?, scalar resource (by simp [Instr.addressScalars]),
        scalar (resource + 1) (by simp [Instr.addressScalars]), scalar (resource + 2) (by simp [Instr.addressScalars]),
        scalar (resource + 3) (by simp [Instr.addressScalars])]
    rw [← found]
    simp only [Regs.locate, same, vector addr (by simp [Instr.addressRegs])]
  | bufferBase target addr resource base offset =>
    have same : r'.buffer? resource = r.buffer? resource := by
      simp only [Regs.buffer?, scalar resource (by simp [Instr.addressScalars]),
        scalar (resource + 1) (by simp [Instr.addressScalars]), scalar (resource + 2) (by simp [Instr.addressScalars]),
        scalar (resource + 3) (by simp [Instr.addressScalars])]
    have start : r'.ssrc base = r.ssrc base := by
      cases base with
      | reg index => exact scalar index (by simp [Instr.addressScalars, Instr.ssrcRegs])
      | _ => rfl
    rw [← found]
    simp only [Regs.locate, same, start, vector addr (by simp [Instr.addressRegs])]
  | bufferIndex addr resource bytes =>
    have same : r'.buffer? resource = r.buffer? resource := by
      simp only [Regs.buffer?, scalar resource (by simp [Instr.addressScalars]),
        scalar (resource + 1) (by simp [Instr.addressScalars]), scalar (resource + 2) (by simp [Instr.addressScalars]),
        scalar (resource + 3) (by simp [Instr.addressScalars])]
    rw [← found]
    simp only [Regs.locate, same, vector addr (by simp [Instr.addressRegs]),
      scalar (resource + 1) (by simp [Instr.addressScalars])]
  | lds addr offset =>
    rw [← found]
    simp only [Regs.locate, vector addr (by simp [Instr.addressRegs])]
  | global addr offset =>
    rw [← found]
    simp only [Regs.locate, vector addr (by simp [Instr.addressRegs]), vector (addr + 1) (by simp [Instr.addressRegs])]
  | globalBase base addr offset =>
    rw [← found]
    simp only [Regs.locate, Regs.pair, vector addr (by simp [Instr.addressRegs]),
      scalar base (by simp [Instr.addressScalars]), scalar (base + 1) (by simp [Instr.addressScalars])]
  | flat target addr offset =>
    have isFlat : queue = .flat := by
      simp only [Regs.locate] at found
      split_ifs at found <;> cases found <;> cases queued <;> rfl
    rw [← found]
    simp only [Regs.locate, exec isFlat, vector addr (by simp [Instr.addressRegs]),
      vector (addr + 1) (by simp [Instr.addressRegs])]

theorem getD_of_isSome {value : Option Nat} (some_ : value.isSome) : value = some (value.getD 0) := by
  cases value with
  | none => cases some_
  | some => rfl

/-- What a load leaves in the active lanes. -/
theorem load_visible {m : Machine Group waves} {g : Group} {i : Fin waves} {op : Pending} {rest : Wave} {space : Space}
    {dst count : Nat} {active : Fin 64 → Bool} {address : Nat → Fin 64 → Option Nat} {result : Completion}
    (lands : LoadLands m g i op rest space dst count active address) (allowed : m.Allows g op result) :
    (∀ word < count, ∀ lane : Fin 64, active lane = true → (address word lane).isSome → ∀ k < 4,
      m.Visible g .vector space ((address word lane).getD 0 + k)
        (wordByte (((m.complete g i op rest result).wave g i).regs.vgpr (dst + word))[lane] k)) ∧
    Keeps rest.regs ((m.complete g i op rest result).wave g i).regs ((List.range count).map (dst + ·)) [] := by
  obtain ⟨words, keeps, -⟩ := lands result allowed
  refine ⟨fun word small lane on some_ k inside => ?_, keeps⟩
  have value := words word small lane
  simp only [on, ite_true] at value
  rw [getD_of_isSome some_] at value
  exact value.1 k inside

/-- A store of registers whose bytes satisfy `seen`. -/
theorem store_seen (r₁ : Regs) (dst : Address) (to' : Location) (queue : Queue) (count temp next : Nat)
    (located : r₁.locate dst = some to') (queued : to'.queue = some queue) (active : Fin 64 → Bool)
    (exec : ∀ lane : Fin 64, r₁.exec[lane] = active lane) (seen : Fin 64 × Fin count → Nat → BitVec 8 → Prop)
    (bytes : ∀ index : Fin 64 × Fin count, active index.1 = true → ∀ k < 4,
      seen index k (wordByte (r₁.vgpr (temp + index.2.val))[index.1] k)) :
    let target (index : Fin 64 × Fin count) := ((to'.address (4 * index.2.val))[index.1]).getD 0
    (∀ index : Fin 64 × Fin count, active index.1 = true → ((to'.address (4 * index.2.val))[index.1]).isSome) →
    BytesApart 4 (fun index => active index.1 = true) target →
    ∃ stores, (Instr.store count temp dst).effect r₁ next = .memory queue stores ∧
      ∀ (m₂ : Machine Group waves) (g : Group) (i : Fin waves) (rest₂ : Wave) (result₂ : Completion),
        m₂.Allows g stores result₂ →
        let m₃ := m₂.complete g i stores rest₂ result₂
        (∀ index, active index.1 = true → ∀ k < 4, seen index k (m₃.memory g to'.space (target index + k))) ∧
        (∀ byte, (∀ index, active index.1 = true → byte < target index ∨ target index + 4 ≤ byte) →
          m₃.memory g to'.space byte = m₂.memory g to'.space byte) ∧
        OnlyMemory m₂ m₃ g i rest₂ to'.space := by
  intro target inside separate
  obtain ⟨stores, effect, lands⟩ := store_words_expected (Group := Group) (waves := waves) r₁ dst to' queue count
    temp next located queued fun a b first second =>
      separate a b ((exec a.1).symm.trans first.1) ((exec b.1).symm.trans second.1)
  refine ⟨stores, effect, fun m₂ g i rest₂ result₂ allowed => ?_⟩
  obtain ⟨⟨landed, away⟩, only⟩ := lands m₂ g i rest₂ result₂ allowed
  refine ⟨fun index on k small => ?_, fun byte outside => away byte fun index stores =>
    outside index ((exec index.1).symm.trans stores.1), only⟩
  have byte := landed index ⟨(exec index.1).trans on, inside index on⟩ k small
  rw [byte]
  exact bytes index on k small

theorem copy_words_expected : CopyWordsExpected Group waves := by
  intro r src dst from' to' loadQueue storeQueue count temp next next' foundSrc queuedSrc foundDst queuedDst apart source
    target copies inside separate
  obtain ⟨loads, effect, lands⟩ := load_words_expected (Group := Group) (waves := waves) r src from' loadQueue count temp
    next foundSrc queuedSrc
  refine ⟨loads, effect, fun m g i rest result allowed same => ?_⟩
  obtain ⟨words, keeps⟩ := load_visible (lands m g i rest) allowed
  rw [same] at keeps
  have exec := keeps.sameExec (by simp)
  have located := locate_congr foundDst queuedDst
    (fun index member => keeps.1 index fun other => by
      obtain ⟨j, small, here⟩ := List.mem_map.mp other
      have := apart index member
      have := List.mem_range.mp small
      have : temp + j = index := here
      omega) (fun index _ => keeps.2 index List.not_mem_nil) fun _ => exec
  refine ⟨keeps, ?_⟩
  obtain ⟨stores, effect', lands'⟩ := store_seen (Group := Group) (waves := waves) _ dst to' storeQueue count temp next'
    located queuedDst (fun lane => r.exec[lane]) (fun lane => by rw [exec])
    (fun index k value => m.Visible g .vector from'.space (source index.1 index.2.val + k) value)
    (fun index on k small => words index.2.val index.2.isLt index.1 on (inside index.1 on _ index.2.isLt).1 k small)
    (fun index on => (inside index.1 on _ index.2.isLt).2) separate
  exact ⟨stores, effect', fun m₂ => lands' m₂ g i⟩

/-- An 8-bit load in the active lanes. -/
theorem load_byte (r : Regs) (src : Address) (from' : Location) (queue : Queue) (temp next : Nat)
    (located : r.locate src = some from') (queued : from'.queue = some queue) :
    ∃ loads, (Instr.narrowLoad ⟨false, false, .word⟩ temp src).effect r next = .memory queue loads ∧
      ∀ (m : Machine Group waves) (g : Group) (i : Fin waves) (rest : Wave) (result : Completion),
        m.Allows g loads result →
        (∀ lane : Fin 64, r.exec[lane] = true → ((from'.address 0)[lane]).isSome →
          m.Visible g .vector from'.space (((from'.address 0)[lane]).getD 0)
            (wordByte (((m.complete g i loads rest result).wave g i).regs.vgpr temp)[lane] 0)) ∧
        (∀ lane : Fin 64, r.exec[lane] = false →
          (((m.complete g i loads rest result).wave g i).regs.vgpr temp)[lane] = (rest.regs.vgpr temp)[lane]) ∧
        Keeps rest.regs ((m.complete g i loads rest result).wave g i).regs [temp] [] ∧
        ∀ space, (m.complete g i loads rest result).memory g space = m.memory g space := by
  let form : NarrowLoad := ⟨false, false, .word⟩
  let op : Pending := .nload from'.space form temp r.exec (from'.address 0) (Vector.replicate 64 0)
  refine ⟨op, by simp only [Instr.effect, located, Location.issue, queued]; rfl, fun m g i rest result allowed => ?_⟩
  have value : ∀ lane : Fin 64, (((m.complete g i op rest result).wave g i).regs.vgpr temp)[lane] =
      if r.exec[lane] then form.value (((from'.address 0)[lane].map (result.views 0 lane).read).getD 0) 0
      else (rest.regs.vgpr temp)[lane] := fun lane => by
    rw [complete_wave]
    change ((rest.regs.set (.v temp r.exec (Vector.ofFn fun lane =>
      form.value (((from'.address 0)[lane].map (result.views 0 lane).read).getD 0)
        (Vector.replicate 64 (0 : Word))[lane]))).vgpr temp)[lane] = _
    simp
  obtain ⟨global, lds⟩ := complete_no_stores m g i op rest (fun _ => rfl) allowed
  refine ⟨fun lane on some_ => ?_, fun lane off => by rw [value, off]; rfl, ⟨fun index outside => ?_, fun _ _ => ?_⟩,
    fun space => by cases space <;> simp only [Machine.memory, global, lds]⟩
  · rw [value, on, getD_of_isSome some_]
    generalize ((from'.address 0)[lane]).getD 0 = place
    have low : wordByte (form.value ((result.views 0 lane).read place) 0) 0 = result.views 0 lane place := by
      have byte := Memory.wordByte_read (result.views 0 lane) place 0 (by decide)
      rw [Nat.add_zero] at byte
      rw [← byte]
      generalize (result.views 0 lane).read place = word
      change (((word.extractLsb' 0 8).setWidth 32).extractLsb' (8 * 0) 8) = word.extractLsb' (8 * 0) 8
      ext bit inside
      simp [inside, show bit < 32 by omega]
    simp only [ite_true, Option.map_some, Option.getD_some, low]
    exact allowed.views nofun 0 lane place
  · rw [complete_wave]
    change (rest.regs.set (.v temp r.exec _)).vgpr index = _
    rw [vgpr_set_v, ite_eq_right (by simpa using outside)]
  · rw [complete_wave]
    rfl

/-- An 8-bit store of registers whose low bytes satisfy `seen`. -/
theorem store_byte (r₁ : Regs) (dst : Address) (to' : Location) (queue : Queue) (temp next : Nat)
    (located : r₁.locate dst = some to') (queued : to'.queue = some queue) (active : Fin 64 → Bool)
    (exec : ∀ lane : Fin 64, r₁.exec[lane] = active lane) (seen : Fin 64 → BitVec 8 → Prop)
    (bytes : ∀ lane, active lane = true → seen lane (wordByte (r₁.vgpr temp)[lane] 0)) :
    let target (lane : Fin 64) := ((to'.address 0)[lane]).getD 0
    (∀ lane, active lane = true → ((to'.address 0)[lane]).isSome) →
    BytesApart 1 (fun lane => active lane = true) target →
    ∃ stores, (Instr.narrowStore false false temp dst).effect r₁ next = .memory queue stores ∧
      ∀ (m₂ : Machine Group waves) (g : Group) (i : Fin waves) (rest₂ : Wave) (result₂ : Completion),
        m₂.Allows g stores result₂ →
        let m₃ := m₂.complete g i stores rest₂ result₂
        (∀ lane, active lane = true → seen lane (m₃.memory g to'.space (target lane))) ∧
        (∀ place, (∀ lane, active lane = true → place ≠ target lane) →
          m₃.memory g to'.space place = m₂.memory g to'.space place) ∧
        OnlyMemory m₂ m₃ g i rest₂ to'.space := by
  intro target inside separate
  obtain ⟨stores, effect, lands⟩ := store_narrow_expected (Group := Group) (waves := waves) r₁ dst to' queue false
    temp next located queued fun a b first second =>
      separate a b ((exec a).symm.trans first.1) ((exec b).symm.trans second.1)
  refine ⟨stores, effect, fun m₂ g i rest₂ result₂ allowed => ?_⟩
  obtain ⟨⟨landed, away⟩, only⟩ := lands m₂ g i rest₂ result₂ allowed
  refine ⟨fun lane on => ?_, fun place outside => away place fun lane stores => ?_, only⟩
  · have byte := landed lane ⟨(exec lane).trans on, inside lane on⟩ 0 Nat.zero_lt_one
    rw [Nat.add_zero] at byte
    rw [byte]
    exact bytes lane on
  · have := outside lane ((exec lane).symm.trans stores.1)
    rcases Nat.lt_or_gt_of_ne this with before | after
    · exact .inl before
    · exact .inr after

/-- The registers before the load of a byte. Only lanes whose size is larger stay active, and the others hold 0. -/
theorem fill_start (r : Regs) (temp saved below byte : Nat) (size : VSrc) (small : byte < 2 ^ 32)
    (sizeFree : size ≠ .vgpr temp) (savedLow : saved + 1 < below) (belowLow : below + 1 < execReg)
    (sizeScalar : ∀ index : Nat, size = .scalar (.reg index) → index < saved) :
    ∃ r₁, Run (fillBefore temp saved below byte size) r r₁ ∧
      (∀ lane : Fin 64, r₁.exec[lane] = (r.exec[lane] && decide (byte < (r.vsrc lane size).toNat))) ∧
      (∀ lane : Fin 64, r.exec[lane] = true → (r₁.vgpr temp)[lane] = 0) ∧
      (∀ lane, r₁.mask saved lane = r.exec[lane]) ∧
      Keeps r r₁ [temp] ([saved, saved + 1] ++ [below, below + 1] ++ [execReg, execReg + 1]) := by
  obtain ⟨a, runA, zero, keepsA⟩ := vector_step (r := r) (instr := .vop1 .mov temp (.scalar (.lit 0)))
    (value := fun _ => 0) fun _ => rfl
  obtain ⟨b, runB, copied, keepsB⟩ := copy_pair a saved execReg
  obtain ⟨c, runC, less, keepsC⟩ := compare_lanes (.u32 .lt) b below (.scalar (.lit (BitVec.ofNat 32 byte))) size
  obtain ⟨r₁, runD, both, keepsD⟩ := and_pair c execReg execReg below
  have execA : a.exec = r.exec := keepsA.sameExec (by simp)
  have execB : b.exec = r.exec := (keepsB.sameExec (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)).trans execA
  have execC : c.exec = r.exec := (keepsC.sameExec (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)).trans execB
  have sizeKept : ∀ lane : Fin 64, b.vsrc lane size = r.vsrc lane size := fun lane =>
    (keepsA.append keepsB).sameSource size (fun index here member => by
      simp only [List.append_nil, List.mem_singleton] at member
      exact sizeFree (by rw [here, member])) (fun index here member => by
      have := sizeScalar index here
      simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at member
      omega) lane
  have active : ∀ lane : Fin 64, r₁.exec[lane] = (r.exec[lane] && decide (byte < (r.vsrc lane size).toNat)) := fun lane => by
    have compared := (Ops.compare_expected (BitVec.ofNat 32 byte) (r.vsrc lane size))
    rw [exec_mask, both, ← exec_mask, less, execC, execB, sizeKept]
    have eval : (VCmp.u32 .lt).eval (b.vsrc lane (.scalar (.lit (BitVec.ofNat 32 byte)))) (r.vsrc lane size) =
        decide (byte < (r.vsrc lane size).toNat) := by
      change (compareFor false .lt).eval (BitVec.ofNat 32 byte) _ = _
      rw [compare_reading, compareValue]
      simp only [reading, Bool.false_eq_true, ite_false, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
      exact decide_eq_decide.mpr Nat.cast_lt
    rw [eval]
    cases r.exec[lane] <;> rfl
  refine ⟨r₁, ((runA.append runB).append runC).append runD, active, fun lane on => ?_, fun lane => ?_,
    (((keepsA.append keepsB).append keepsC).append keepsD).mono (by simp) (by simp)⟩
  · rw [((keepsB.append keepsC).append keepsD).1 temp (by simp), zero.active lane on]
  · rw [keepsD.sameMask saved (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega),
      keepsC.sameMask saved (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega), copied, ← exec_mask, execA]

theorem fill_byte_expected : FillByteExpected Group waves := by
  intro r src dst from' to' loadQueue storeQueue size byte temp saved below next next' foundSrc queuedSrc foundDst queuedDst
    inOrder small free sizeFree savedLow belowLow scalars sizeScalar loads' stores' target insideSrc insideDst separate
  obtain ⟨r₁, runD, active, zero, kept, before⟩ := fill_start r temp saved below byte size small sizeFree savedLow
    belowLow sizeScalar
  obtain ⟨r₂, runE, restored, keepsE⟩ := copy_pair r₁ execReg saved
  have whole := before.append keepsE
  have exec₂ : ∀ lane : Fin 64, r₂.exec[lane] = r.exec[lane] := fun lane => by
    rw [exec_mask, restored, kept]
  have scalarFree : ∀ index : Nat, index ∈ Instr.addressScalars src ++ Instr.addressScalars dst →
      index ∉ [saved, saved + 1] ++ [below, below + 1] ++ [execReg, execReg + 1] := fun index member => by
    have := scalars index member
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    omega
  have located₁ : r₁.locate src = some from' := locate_congr foundSrc queuedSrc
    (fun index member => before.1 index fun here => by
      simp only [List.mem_singleton] at here
      exact free (List.mem_append_left _ (here ▸ member)))
    (fun index member => before.2 index (by simpa using scalarFree index (List.mem_append_left _ member)))
    fun flat => absurd flat inOrder
  obtain ⟨loads, effect, lands⟩ := load_byte (Group := Group) (waves := waves) r₁ src from' loadQueue temp next located₁
    queuedSrc
  refine ⟨r₁, r₂, loads, runD, effect, runE, fun m g i rest result allowed same => ?_⟩
  obtain ⟨on_, off, keeps, -⟩ := lands m g i rest result allowed
  rw [same] at off keeps
  have exec₃ : ∀ lane : Fin 64, (((m.complete g i loads rest result).wave g i).regs).exec[lane] = r.exec[lane] := fun lane => by
    rw [keeps.sameExec (by simp), exec₂]
  have all := (whole.append keeps).mono (v' := [temp])
    (s' := [saved, saved + 1] ++ [below, below + 1] ++ [execReg, execReg + 1]) (by simp) fun index member => by
      simp only [List.append_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member ⊢
      omega
  have located₃ := locate_congr foundDst queuedDst
    (fun index member => all.1 index fun here =>
      free (List.mem_append_right _ (List.mem_singleton.mp here ▸ member)))
    (fun index member => all.2 index (scalarFree index (List.mem_append_right _ member)))
    fun _ => Vector.ext fun lane bound => exec₃ ⟨lane, bound⟩
  refine ⟨Vector.ext fun lane bound => exec₃ ⟨lane, bound⟩, all, ?_⟩
  obtain ⟨stores, effect', lands'⟩ := store_byte (Group := Group) (waves := waves) _ dst to' storeQueue temp next'
    located₃ queuedDst (fun lane => r.exec[lane]) exec₃
    (fun lane value => if byte < (r.vsrc lane size).toNat then
      m.Visible g .vector from'.space (((from'.address 0)[lane]).getD 0) value else value = 0)
    (fun lane on => by
      split_ifs with copied_
      · exact on_ lane (by rw [active, on, decide_eq_true copied_]; rfl) (insideSrc lane ⟨on, copied_⟩)
      · rw [off lane (by rw [active, decide_eq_false copied_, Bool.and_false]),
          keepsE.1 temp (by simp), zero lane on]
        exact zero_byte 0) insideDst separate
  refine ⟨stores, effect', fun m₂ rest₂ result₂ allowed₂ => ?_⟩
  exact lands' m₂ g i rest₂ result₂ allowed₂

end AMDGPU.Lowering.Rows
