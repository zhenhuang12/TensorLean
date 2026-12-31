import AMDGPU.Reconstruct.StraightLineTrace

/-!
Memory operations of a straight-line trace, stated on register reads. Each lemma reduces the
obligation of a load or store to its words. Coverage lemmas record that a store was issued.
-/

namespace AMDGPU

/-- An operation reads or writes one, two, four or eight bytes at each address. -/
theorem Pending.size_cases (op : Pending) :
    op.size = 1 ∨ op.size = 2 ∨ op.size = 4 ∨ op.size = 8 := by
  unfold Pending.size
  split
  · unfold NarrowLoad.size; split <;> simp
  · split <;> simp
  · unfold Atomic.size; split <;> simp
  · simp

namespace Plan

variable {Group : Type} {waves : Nat} (P : Plan Group waves) (access : Access) (g : Group)

/-- The launch allows an aligned word in this space. -/
def Permits (allowed : Nat → Prop) : Space → Nat → Prop
  | .global, address => address % 4 = 0 ∧ ∀ k < 4, allowed (address + k)
  | .lds, address => address % 4 = 0 ∧ address + 4 ≤ access.ldsBytes

/-- A word that may be read in an interval and that no wave writes there. -/
def ReadableWord (interval : Nat) (space : Space) (address : Nat) : Prop :=
  Permits access access.readable space address ∧
  ∀ k < 4, P.Free g interval space (address + k) ∧
    P.target g interval space (address + k) = P.view g interval space (address + k)

/-- A word that wave `i` owns in an interval and that ends with `value`. -/
def WritableWord (i : Fin waves) (interval : Nat) (space : Space) (address : Nat) (value : Word) :
    Prop :=
  Permits access access.writable space address ∧
  ∀ k < 4, P.Owned g i interval space (address + k) ∧
    P.target g interval space (address + k) = wordByte value k

variable {P access g} {i : Fin waves} {interval : Nat}

theorem opValid_of_reads {op : Pending} (load : ∀ space, op.stores space = [])
    (words : ∀ entry ∈ op.reads, P.ReadableWord access g interval entry.1 entry.2)
    (written : ∀ space, op.written space = [] := by intro _; rfl) (size : op.size = 4 := by rfl)
    (plain : op.isLate = false := by rfl) : P.OpValid access g i interval op where
  allowed := by
    refine ⟨fun entry member => ?_, by simp [written], by simp [written]⟩
    have := (words entry member).1
    rw [size]
    generalize entry.1 = space at this ⊢
    cases space <;> exact this
  reads entry member := size ▸ (words entry member).2
  stores := by simp [load]
  plain := plain

theorem opValid_of_stores {space : Space} {writes : List (Nat × Word)} {count : Nat}
    (words : ∀ entry ∈ writes, P.WritableWord access g i interval space entry.1 entry.2) :
    P.OpValid access g i interval (.store space writes count) where
  allowed := by
    refine ⟨by simp [Pending.reads], fun entry member => ?_, fun entry member => ?_⟩ <;>
    · simp only [Pending.written, Pending.stores] at member
      split at member
      · rename_i same; subst same; exact (words entry member).1
      · cases member
  reads := by simp [Pending.reads]
  stores other entry member := by
    simp only [Pending.stores] at member
    split at member
    · rename_i same; subst same; exact (words entry member).2
    · cases member

end Plan

namespace StraightLine.Trace

variable {Group : Type} {waves : Nat} (T : Trace Group waves) {access : Access} {i : Fin waves}
  {n : Nat}

/-- The barrier interval of a point is constant between barriers. -/
theorem interval_frame {k n : Nat} (h : quiet (fun instr => decide (instr = .barrier)) T.steps k n =
    true) : (T.point n).interval = (T.point k).interval :=
  T.same_of_quiet (·.interval) (fun x step _ other => by
    have other : step.1 ≠ .barrier := by simpa using other
    unfold advance
    dsimp only
    split <;> try rfl
    rename_i effect
    exact absurd (barrier_of_effect effect) other) h

theorem interval_barrier {size : Nat} (found : T.steps[n]? = some (.barrier, size)) :
    (T.point (n + 1)).interval = (T.point n).interval + 1 := by
  rw [T.point_succ found]; rfl

theorem sload_valid {count dst base offset size : Nat}
    (words : ∀ k < count, T.plan.ReadableWord access T.group (T.point n).interval .global
      ((T.q n base).toNat + offset + 4 * k)) :
    MemoryValid T.plan access T.group i (T.point n) (.sload count dst base offset, size) := by
  refine fun _ => ⟨_, _, rfl, Plan.opValid_of_reads (fun _ => rfl) ?_⟩
  intro entry member
  simp only [Pending.reads, List.map_map, List.mem_map, List.mem_range] at member
  obtain ⟨k, lt, rfl⟩ := member
  exact words k lt

theorem bufferLoad_valid {count dst addr resource offset size : Nat} {buffer : Buffer}
    (found : (T.reads n).buffer? resource = some buffer)
    (words : ∀ lane, ∀ k < count, ∀ address,
      buffer.address? ((T.v n addr lane).toNat + offset + 4 * k) = some address →
      T.plan.ReadableWord access T.group (T.point n).interval .global address) :
    MemoryValid T.plan access T.group i (T.point n)
      (.bufferLoad count dst addr resource offset, size) := by
  have found : (T.point n).regs.buffer? resource = some buffer := found
  refine fun _ => ⟨_, _, by simp only [Instr.effect, found]; rfl,
    Plan.opValid_of_reads (fun _ => rfl) ?_⟩
  intro entry member
  simp only [Pending.reads, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_filterMap,
    exists_exists_and_eq_and] at member
  obtain ⟨k, lt, lane, -, value⟩ := member
  split at value
  · simp only [Fin.getElem_fin, Vector.getElem_ofFn, Option.map_eq_some_iff] at value
    obtain ⟨address, inside, rfl⟩ := value
    exact words lane k lt address inside
  · cases value

theorem dsRead32_valid {dst addr offset size : Nat}
    (words : ∀ lane, T.plan.ReadableWord access T.group (T.point n).interval .lds
      ((T.v n addr lane).toNat + offset)) :
    MemoryValid T.plan access T.group i (T.point n) (.dsRead32 dst addr offset, size) := by
  refine fun _ => ⟨_, _, rfl, Plan.opValid_of_reads (fun _ => rfl) ?_⟩
  intro entry member
  simp only [Pending.reads, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.mem_filterMap] at member
  obtain ⟨lane, -, value⟩ := member
  split at value
  · simp only [Fin.getElem_fin, Vector.getElem_ofFn, Option.map_some, Option.some.injEq] at value
    subst value
    exact words lane
  · cases value

/-- The words a buffer store writes. -/
theorem bufferStore_effect {src addr resource offset size : Nat} {buffer : Buffer}
    (found : (T.reads n).buffer? resource = some buffer) :
    ∃ writes, (Instr.bufferStore src addr resource offset).effect (T.point n).regs
        ((T.point n).pc + size) = .memory .vm (.store .global writes) ∧
      ∀ entry, entry ∈ writes ↔ ∃ lane,
        buffer.address? ((T.v n addr lane).toNat + offset) = some entry.1 ∧
          T.v n src lane = entry.2 := by
  have found : (T.point n).regs.buffer? resource = some buffer := found
  refine ⟨_, by simp only [Instr.effect, found]; rfl, fun entry => ?_⟩
  simp only [List.mem_filterMap, List.mem_finRange, true_and, (T.full_at n).exec, ite_true,
    Option.map_eq_some_iff]
  constructor
  · rintro ⟨lane, address, inside, rfl⟩; exact ⟨lane, inside, rfl⟩
  · rintro ⟨lane, inside, value⟩; exact ⟨lane, entry.1, inside, Prod.ext rfl value⟩

theorem bufferStore_valid {src addr resource offset size : Nat} {buffer : Buffer}
    (found : (T.reads n).buffer? resource = some buffer)
    (words : ∀ lane address, buffer.address? ((T.v n addr lane).toNat + offset) = some address →
      T.plan.WritableWord access T.group i (T.point n).interval .global address (T.v n src lane)) :
    MemoryValid T.plan access T.group i (T.point n)
      (.bufferStore src addr resource offset, size) := by
  obtain ⟨writes, effect, all⟩ := T.bufferStore_effect (src := src) (size := size) found
  refine fun _ => ⟨_, _, effect, Plan.opValid_of_stores fun entry member => ?_⟩
  obtain ⟨lane, inside, value⟩ := (all entry).mp member
  rw [← value]
  exact words lane entry.1 inside

theorem bufferStore_covers {src addr resource offset size m : Nat} {buffer : Buffer}
    (step : T.steps[n]? = some (.bufferStore src addr resource offset, size)) (lt : n < m)
    (found : (T.reads n).buffer? resource = some buffer) (lane : Fin 64) {address byte : Nat}
    (inside : buffer.address? ((T.v n addr lane).toNat + offset) = some address)
    (low : address ≤ byte) (high : byte < address + 4) :
    Plan.Covers (T.point m).issued .global byte := by
  obtain ⟨writes, effect, all⟩ := T.bufferStore_effect (src := src) (size := size) found
  exact ⟨_, mem_issued step lt effect, (address, T.v n src lane),
    by simpa [Pending.stores] using (all _).mpr ⟨lane, inside, rfl⟩, low, high⟩

/-- The words a paired LDS store writes. -/
theorem dsWrite64_effect {addr data offset size : Nat} :
    ∃ writes, (Instr.dsWrite64 addr data offset).effect (T.point n).regs
        ((T.point n).pc + size) = .memory .lgkm (.store .lds writes 2) ∧
      ∀ entry, entry ∈ writes ↔ ∃ lane,
        entry = ((T.v n addr lane).toNat + offset, T.v n data lane) ∨
        entry = ((T.v n addr lane).toNat + offset + 4, T.v n (data + 1) lane) := by
  refine ⟨_, rfl, fun entry => ?_⟩
  simp only [List.mem_flatMap, List.mem_finRange, true_and, (T.full_at n).exec, ite_true,
    List.mem_cons, List.not_mem_nil, or_false]
  rfl

theorem dsWrite64_valid {addr data offset size : Nat}
    (words : ∀ lane,
      T.plan.WritableWord access T.group i (T.point n).interval .lds
        ((T.v n addr lane).toNat + offset) (T.v n data lane) ∧
      T.plan.WritableWord access T.group i (T.point n).interval .lds
        ((T.v n addr lane).toNat + offset + 4) (T.v n (data + 1) lane)) :
    MemoryValid T.plan access T.group i (T.point n) (.dsWrite64 addr data offset, size) := by
  obtain ⟨writes, effect, all⟩ := T.dsWrite64_effect (n := n) (addr := addr) (data := data)
    (offset := offset) (size := size)
  refine fun _ => ⟨_, _, effect, Plan.opValid_of_stores fun entry member => ?_⟩
  obtain ⟨lane, rfl | rfl⟩ := (all entry).mp member
  · exact (words lane).1
  · exact (words lane).2

theorem dsWrite64_covers {addr data offset size m : Nat}
    (step : T.steps[n]? = some (.dsWrite64 addr data offset, size)) (lt : n < m)
    (same : ((T.steps.take m).drop n).all (fun step => decide (step.1 ≠ .barrier)) = true)
    (lane : Fin 64) {byte : Nat} (low : (T.v n addr lane).toNat + offset ≤ byte)
    (high : byte < (T.v n addr lane).toNat + offset + 8) :
    Plan.Covers (T.point m).recent .lds byte := by
  obtain ⟨writes, effect, all⟩ := T.dsWrite64_effect (n := n) (addr := addr) (data := data)
    (offset := offset) (size := size)
  have member := mem_recent step lt same effect
  by_cases first : byte < (T.v n addr lane).toNat + offset + 4
  · exact ⟨_, member, _, by simpa [Pending.stores] using (all _).mpr ⟨lane, .inl rfl⟩, low, first⟩
  · exact ⟨_, member, _, by simpa [Pending.stores] using (all _).mpr ⟨lane, .inr rfl⟩,
      Nat.le_of_not_lt first,
      show byte < (T.v n addr lane).toNat + offset + 4 + 4 by omega⟩

/-- The words an aligned LDS store writes. -/
theorem dsWrite_effect {align addr size : Nat} {words : List (VReg × Nat)}
    (aligned : ∀ lane, ∀ word ∈ words.head?, ((T.v n addr lane).toNat + word.2) % align = 0) :
    ∃ writes, (Instr.dsWrite align addr words).effect (T.point n).regs
        ((T.point n).pc + size) = .memory .lgkm (.store .lds writes (align / 4)) ∧
      ∀ entry, entry ∈ writes ↔ ∃ lane, ∃ word ∈ words,
        entry = ((T.v n addr lane).toNat + word.2, T.v n word.1 lane) := by
  refine ⟨_, by simp only [Instr.effect]; exact ite_eq_left fun lane _ => aligned lane, fun entry => ?_⟩
  simp only [List.mem_flatMap, List.mem_finRange, true_and, (T.full_at n).exec, ite_true,
    List.mem_map, eq_comm (a := entry)]
  rfl

theorem dsWrite_valid {align addr size : Nat} {words : List (VReg × Nat)}
    (aligned : ∀ lane, ∀ word ∈ words.head?, ((T.v n addr lane).toNat + word.2) % align = 0)
    (stored : ∀ lane, ∀ word ∈ words, T.plan.WritableWord access T.group i (T.point n).interval .lds
      ((T.v n addr lane).toNat + word.2) (T.v n word.1 lane)) :
    MemoryValid T.plan access T.group i (T.point n) (.dsWrite align addr words, size) := by
  obtain ⟨writes, effect, all⟩ := T.dsWrite_effect (size := size) aligned
  refine fun _ => ⟨_, _, effect, Plan.opValid_of_stores fun entry member => ?_⟩
  obtain ⟨lane, word, listed, rfl⟩ := (all entry).mp member
  exact stored lane word listed

theorem dsWrite_covers {align addr size m : Nat} {words : List (VReg × Nat)}
    (step : T.steps[n]? = some (.dsWrite align addr words, size)) (lt : n < m)
    (same : ((T.steps.take m).drop n).all (fun step => decide (step.1 ≠ .barrier)) = true)
    (aligned : ∀ lane, ∀ word ∈ words.head?, ((T.v n addr lane).toNat + word.2) % align = 0)
    (lane : Fin 64) {word : VReg × Nat} (listed : word ∈ words) {byte : Nat}
    (low : (T.v n addr lane).toNat + word.2 ≤ byte)
    (high : byte < (T.v n addr lane).toNat + word.2 + 4) :
    Plan.Covers (T.point m).recent .lds byte := by
  obtain ⟨writes, effect, all⟩ := T.dsWrite_effect (size := size) aligned
  exact ⟨_, mem_recent step lt same effect, _,
    by simpa [Pending.stores] using (all _).mpr ⟨lane, word, listed, rfl⟩, low, high⟩

end StraightLine.Trace

end AMDGPU
