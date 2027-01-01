import AMDGPU.Lowering.Instr.AsyncCopySpec
import AMDGPU.Lowering.Instr.Among
import AMDGPU.Lowering.Instr.Copy

/-! Proof of the `cp.async` row. -/

namespace AMDGPU.Lowering.Rows

variable {Group : Type} [DecidableEq Group] {waves : Nat} {program : Program} {g : Group} {i : Fin waves}
  {own : Space → Nat → Prop}

theorem Copied.later {start m m' : Machine Group waves} {space : Space} {source count k : Nat} {value : BitVec 8}
    (copied : Copied program g start m space source count k value) (reached : m.Reachable program m') :
    Copied program g start m' space source count k value := by
  unfold Copied at copied ⊢
  split_ifs at copied ⊢
  · obtain ⟨seen, before, after, visible⟩ := copied
    exact ⟨seen, before, after.trans reached, visible⟩
  · exact copied

theorem aligned_apart {size a b : Nat} (first : a % size = 0) (second : b % size = 0) (differ : a ≠ b) :
    a + size ≤ b ∨ b + size ≤ a := by
  obtain ⟨x, rfl⟩ := Nat.dvd_of_mod_eq_zero first
  obtain ⟨y, rfl⟩ := Nat.dvd_of_mod_eq_zero second
  rcases Nat.lt_trichotomy x y with less | rfl | more
  · exact .inl (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left size less)
  · exact absurd rfl differ
  · exact .inr (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left size more)

/-- The registers between two bytes. -/
structure AsyncCopy.Kept (c : AsyncCopy) (r q : Regs) : Prop where
  keeps : Keeps r q [c.temp] c.sregs
  entry : ∀ lane, q.mask c.entry lane = r.exec[lane]

theorem AsyncCopy.Kept.step {c : AsyncCopy} {r q q' : Regs} (kept : c.Kept r q) (apart : c.Apart) {vregs sregs : List Nat}
    (keeps : Keeps q q' vregs sregs) (vector : vregs ⊆ [c.temp])
    (scalar : ∀ index ∈ sregs, index ∈ [c.saved, c.saved + 1, c.below, c.below + 1, execReg, execReg + 1]) :
    c.Kept r q' := by
  have := apart.entry
  have := apart.saved
  have := apart.below
  refine ⟨kept.keeps.trans (keeps.mono vector fun index member => ?_), fun lane => ?_⟩
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (scalar index member))
  · rw [keeps.sameMask c.entry, kept.entry] <;>
    · intro member
      have := scalar _ member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      omega

theorem AsyncCopy.sregs_low {c : AsyncCopy} (apart : c.Apart) {index : Nat} (low : index < c.entry) :
    index ∉ c.sregs := by
  have := apart.entry
  have := apart.saved
  have := apart.below
  simp only [AsyncCopy.sregs, List.mem_cons, List.not_mem_nil, or_false]
  omega

theorem AsyncCopy.Kept.srcSize {c : AsyncCopy} {r q : Regs} (kept : c.Kept r q) (apart : c.Apart) (lane : Fin 64) :
    q.vsrc lane c.srcSize = r.vsrc lane c.srcSize :=
  kept.keeps.sameSource c.srcSize
    (fun index same member => apart.size (by rw [same, List.mem_singleton.mp member]))
    (fun index same => sregs_low apart (apart.sizeScalar index same)) lane

theorem AsyncCopy.Kept.located {c : AsyncCopy} {r q : Regs} (kept : c.Kept r q) (apart : c.Apart) {address : Address}
    {location : Location} {queue : Queue} (found : r.locate address = some location)
    (queued : location.queue = some queue) (inOrder : queue ≠ .flat) (vector : c.temp ∉ Instr.addressRegs address)
    (scalar : ∀ index ∈ Instr.addressScalars address, index < c.entry) : q.locate address = some location :=
  locate_congr found queued
    (fun index member => kept.keeps.1 index fun here => vector (List.mem_singleton.mp here ▸ member))
    (fun index member => kept.keeps.2 index (sregs_low apart (scalar index member))) fun flat => absurd flat inOrder

/-- What the row needs to know of the addresses. -/
structure AsyncCopy.Places (c : AsyncCopy) (r : Regs) (from' to' : Nat → Location) (loadQueue storeQueue : Queue)
    (fromSpace toSpace : Space) (source target : Fin 64 → Nat) : Prop where
  srcOrder : loadQueue ≠ .flat
  dstOrder : storeQueue ≠ .flat
  src : ∀ k < c.size, r.locate (c.src k) = some (from' k) ∧ (from' k).queue = some loadQueue ∧
    (from' k).space = fromSpace ∧ ∀ lane : Fin 64, r.exec[lane] = true → k < (r.vsrc lane c.srcSize).toNat →
      ((from' k).address 0)[lane] = some (source lane + k)
  dst : ∀ k < c.size, r.locate (c.dst k) = some (to' k) ∧ (to' k).queue = some storeQueue ∧
    (to' k).space = toSpace ∧ ∀ lane : Fin 64, r.exec[lane] = true →
      ((to' k).address 0)[lane] = some (target lane + k)

/-- One byte of the lanes `turn`. -/
theorem AsyncCopy.byte_step {c : AsyncCopy} {r : Regs} {from' to' : Nat → Location} {loadQueue storeQueue : Queue}
    {fromSpace toSpace : Space} {source target : Fin 64 → Nat} (apart : c.Apart) (small : c.size ≤ 2 ^ 32)
    (places : c.Places r from' to' loadQueue storeQueue fromSpace toSpace source target) (turn : Fin 64 → Bool)
    (active : ∀ lane : Fin 64, turn lane = true → r.exec[lane] = true)
    (differ : ∀ a b, turn a = true → turn b = true → a ≠ b → target a ≠ target b)
    (owned : ∀ lane : Fin 64, r.exec[lane] = true → ∀ k < c.size, own toSpace (target lane + k))
    {k : Nat} (inside : k < c.size) (m : Machine Group waves) (kept : c.Kept r (m.wave g i).regs)
    (exec : ∀ lane : Fin 64, (m.wave g i).regs.exec[lane] = turn lane) :
    Performs program g i own (c.byteCode k) m fun m' =>
      c.Kept r (m'.wave g i).regs ∧ (∀ lane : Fin 64, (m'.wave g i).regs.exec[lane] = turn lane) ∧
      (∀ lane, turn lane = true → Copied program g m m' fromSpace (source lane) (r.vsrc lane c.srcSize).toNat k
        (m'.memory g toSpace (target lane + k))) ∧
      ∀ space byte, own space byte → (∀ lane, turn lane = true → space = toSpace → byte ≠ target lane + k) →
        m'.memory g space byte = m.memory g space byte := by
  obtain ⟨foundSrc, queuedSrc, spaceSrc, placeSrc⟩ := places.src k inside
  obtain ⟨foundDst, queuedDst, spaceDst, placeDst⟩ := places.dst k inside
  have vector := apart.vector k inside
  have scalar := apart.scalar k inside
  rw [List.mem_append, not_or] at vector
  obtain ⟨r₁, run₁, active₁, zero, saved, keeps₁⟩ := fill_start (m.wave g i).regs c.temp c.saved c.below k c.srcSize
    (by omega) apart.size apart.saved apart.below fun index same => (apart.sizeScalar index same).trans (by
      have := apart.entry
      omega)
  have kept₁ := kept.step apart keeps₁ (by simp) (by simp)
  have located₁ := kept₁.located apart foundSrc queuedSrc places.srcOrder vector.1 fun index member =>
    scalar index (List.mem_append_left _ member)
  refine (Performs.run run₁).append fun m₁ _ after₁ => ?_
  obtain ⟨loads, effect, lands⟩ := load_byte (Group := Group) (waves := waves) r₁ (c.src k) (from' k) loadQueue c.temp 0
    located₁ queuedSrc
  refine (Performs.memory (queue := loadQueue) (op := loads) (fun _ => by rw [after₁.regs]; exact effect)
    (Instr.narrowLoad_calm effect)).append
    fun m₂ reach₂ loaded => ?_
  obtain ⟨at₁, rest₁, result₁, done₁⟩ := loaded
  obtain ⟨visible, off, keeps₂, memory₁⟩ := lands at₁ g i rest₁ result₁ done₁.allowed
  rw [done₁.regs, after₁.regs] at off keeps₂
  rw [← done₁.kept] at visible off keeps₂
  have kept₂ := kept₁.step apart keeps₂ (by simp) (by simp)
  obtain ⟨r₃, run₃, restored, keeps₃⟩ := copy_pair (m₂.wave g i).regs execReg c.saved
  have kept₃ := kept₂.step apart keeps₃ (by simp) (by simp)
  have exec₃ : ∀ lane : Fin 64, r₃.exec[lane] = turn lane := fun lane => by
    rw [exec_mask, restored, keeps₂.sameMask c.saved (by simp) (by simp), saved, exec]
  refine (Performs.run run₃).append fun m₃ reach₃ after₃ => ?_
  have located₃ := kept₃.located apart foundDst queuedDst places.dstOrder vector.2 fun index member =>
    scalar index (List.mem_append_right _ member)
  have reached₂ : m.Reachable program m₂ := after₁.reached.trans reach₂
  obtain ⟨stores, effect', lands'⟩ := store_byte (Group := Group) (waves := waves) r₃ (c.dst k) (to' k) storeQueue c.temp 0
    located₃ queuedDst turn exec₃
    (fun lane value => Copied program g m m₂ fromSpace (source lane) (r.vsrc lane c.srcSize).toNat k value)
    (fun lane on => by
      have live := active lane on
      have here := active₁ lane
      rw [exec, on, kept.srcSize apart, Bool.true_and] at here
      rw [keeps₃.1 c.temp (by simp)]
      unfold Copied
      split_ifs with copied
      · refine ⟨at₁, after₁.reached.trans done₁.before, (Machine.Reachable.start.step done₁.lands).trans done₁.after, ?_⟩
        have place := placeSrc lane live copied
        have value := visible lane (here.trans (decide_eq_true copied)) (by rw [place]; rfl)
        rwa [place, spaceSrc] at value
      · rw [off lane (here.trans (decide_eq_false copied)), zero lane ((exec lane).trans on)]
        exact zero_byte 0)
    (fun lane on => by rw [placeDst lane (active lane on)]; rfl)
    (fun a b first second other => by
      have := differ a b first second other
      simp only [placeDst a (active a first), placeDst b (active b second), Option.getD_some]
      omega)
  refine (Performs.memory (queue := storeQueue) (op := stores) (fun _ => by
    rw [after₃.regs]; exact effect') (Instr.narrowStore_calm effect')).weaken fun m₄ reach₄ stored => ?_
  obtain ⟨at₂, rest₂, result₂, done₂⟩ := stored
  obtain ⟨written, away, others, -, regs⟩ := lands' at₂ g i rest₂ result₂ done₂.allowed
  rw [spaceDst] at written away others
  have regs₄ : (m₄.wave g i).regs = r₃ := by rw [done₂.kept, regs, done₂.regs, after₃.regs]
  refine ⟨regs₄ ▸ kept₃, fun lane => by rw [regs₄]; exact exec₃ lane, fun lane on => ?_, fun space byte mine outside => ?_⟩
  · have value := written lane on
    beta_reduce at value
    rw [placeDst lane (active lane on), Option.getD_some] at value
    rw [(done₂.same' _ _ (owned lane (active lane on) k inside)).1]
    exact value.later (reach₃.trans reach₄)
  · rw [(done₂.same' _ _ mine).1]
    have same : at₂.memory g space byte = m.memory g space byte := by
      rw [(done₂.same _ _ mine).1, (after₃.same _ _ mine).1, (done₁.same' _ _ mine).1, memory₁, (done₁.same _ _ mine).1,
        (after₁.same _ _ mine).1]
    by_cases here : space = toSpace
    · subst here
      refine (away byte fun lane on => ?_).trans same
      beta_reduce
      rw [placeDst lane (active lane on), Option.getD_some]
      exact outside lane on rfl
    · rw [others space here, same]

theorem AsyncCopy.turn_start (c : AsyncCopy) (q : Regs) (mask : BitVec 64) (apart : c.Apart) :
    ∃ q', Run (c.turnStart mask) q q' ∧
      (∀ lane : Fin 64, q'.exec[lane] = (mask.getLsbD lane && q.mask c.entry lane)) ∧
      Keeps q q' [] [execReg, execReg + 1] := by
  have := apart.entry
  have := apart.saved
  have := apart.below
  let a := q.setAll (writeS64 execReg mask)
  have runA : Run [.smov execReg (.lit (mask.extractLsb' 0 32)), .smov (execReg + 1) (.lit (mask.extractLsb' 32 32))]
      q a := .cons (fun _ => rfl) (.cons (fun _ => rfl) (.nil _))
  have keepsA : Keeps q a [] [execReg, execReg + 1] := ⟨fun _ _ => rfl, fun index outside => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at outside
    exact sgpr_writeS64 _ _ _ _ outside.1 outside.2⟩
  obtain ⟨b, runB, both, keepsB⟩ := and_pair a execReg execReg c.entry
  refine ⟨b, runA.append runB, fun lane => ?_, (keepsA.append keepsB).mono (by simp) (by simp)⟩
  rw [exec_mask, both, mask_writeS64, keepsA.sameMask c.entry] <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] <;> omega

theorem range_split {size k : Nat} {done rest : List Nat} (split : List.range size = done ++ k :: rest) :
    k < size ∧ k ∉ done ∧ ∀ j ∈ done, j < size := by
  have unique := List.nodup_range (n := size)
  rw [split] at unique
  refine ⟨List.mem_range.mp (by rw [split]; simp), fun member => ?_, fun j member =>
    List.mem_range.mp (by rw [split]; exact List.mem_append_left _ member)⟩
  exact (List.nodup_append.mp unique).2.2 k member k List.mem_cons_self rfl

/-- The whole copies of the lanes in `mask`. -/
theorem AsyncCopy.turn_step {c : AsyncCopy} {r : Regs} {from' to' : Nat → Location} {loadQueue storeQueue : Queue}
    {fromSpace toSpace : Space} {source target : Fin 64 → Nat} (apart : c.Apart) (small : c.size ≤ 2 ^ 32)
    (places : c.Places r from' to' loadQueue storeQueue fromSpace toSpace source target)
    (aligned : ∀ lane : Fin 64, r.exec[lane] = true → target lane % c.size = 0)
    (owned : ∀ lane : Fin 64, r.exec[lane] = true → ∀ k < c.size, own toSpace (target lane + k))
    (mask : BitVec 64) (turn : Fin 64 → Bool) (turns : ∀ lane, turn lane = (mask.getLsbD lane && r.exec[lane]))
    (differ : ∀ a b, turn a = true → turn b = true → a ≠ b → target a ≠ target b)
    (m : Machine Group waves) (kept : c.Kept r (m.wave g i).regs) :
    Performs program g i own (c.turnCode mask) m fun m' =>
      c.Kept r (m'.wave g i).regs ∧
      (∀ lane, turn lane = true → ∀ k < c.size, Copied program g m m' fromSpace (source lane)
        (r.vsrc lane c.srcSize).toNat k (m'.memory g toSpace (target lane + k))) ∧
      ∀ space byte, own space byte →
        (∀ lane, turn lane = true → space = toSpace → byte < target lane ∨ target lane + c.size ≤ byte) →
        m'.memory g space byte = m.memory g space byte := by
  have active : ∀ lane : Fin 64, turn lane = true → r.exec[lane] = true := fun lane on => by
    rw [turns, Bool.and_eq_true] at on
    exact on.2
  obtain ⟨q, run, exec, keeps⟩ := c.turn_start (m.wave g i).regs mask apart
  refine (Performs.run run).append fun m₀ reach₀ after => ?_
  refine (Performs.each (List.range c.size) c.byteCode (fun done m' => c.Kept r (m'.wave g i).regs ∧
    (∀ lane : Fin 64, (m'.wave g i).regs.exec[lane] = turn lane) ∧
    (∀ lane, turn lane = true → ∀ k ∈ done, Copied program g m m' fromSpace (source lane)
      (r.vsrc lane c.srcSize).toNat k (m'.memory g toSpace (target lane + k))) ∧
    ∀ space byte, own space byte →
      (∀ lane, turn lane = true → space = toSpace → byte < target lane ∨ target lane + c.size ≤ byte) →
      m'.memory g space byte = m.memory g space byte) m₀ ?_ ?_).weaken fun m' _ holds =>
        ⟨holds.1, fun lane on k inside => holds.2.2.1 lane on k (List.mem_range.mpr inside), holds.2.2.2⟩
  · refine ⟨after.regs ▸ kept.step apart keeps (by simp) (by simp), fun lane => ?_, fun _ _ _ member =>
      absurd member List.not_mem_nil, fun space byte mine _ => (after.same space byte mine).1⟩
    rw [after.regs, exec, kept.entry, turns]
  · rintro done k rest split m₁ reach₁ ⟨kept₁, exec₁, copied, same⟩
    obtain ⟨inside, fresh, below⟩ := range_split split
    refine (AsyncCopy.byte_step apart small places turn active differ owned inside m₁ kept₁ exec₁).weaken
      fun m₂ reach₂ after₂ => ?_
    obtain ⟨kept₂, exec₂, now, away⟩ := after₂
    refine ⟨kept₂, exec₂, fun lane on j member => ?_, fun space byte mine outside => ?_⟩
    · rcases List.mem_append.mp member with old | new
      · have small' := below j old
        rw [away _ _ (owned lane (active lane on) j small') fun other on' _ => ?_]
        · exact (copied lane on j old).later reach₂
        · by_cases one : lane = other
          · subst one
            have : j ≠ k := fun equal => fresh (equal ▸ old)
            omega
          · have := aligned_apart (aligned lane (active lane on)) (aligned other (active other on'))
              (differ lane other on on' one)
            omega
      · obtain rfl := List.mem_singleton.mp new
        have value := now lane on
        unfold Copied at value ⊢
        split_ifs at value ⊢
        · obtain ⟨seen, before, later, visible⟩ := value
          exact ⟨seen, (reach₀.trans reach₁).trans before, later, visible⟩
        · exact value
    · rw [away space byte mine fun lane on here => ?_, same space byte mine outside]
      have := outside lane on here
      omega

theorem Copied.earlier {start start' m : Machine Group waves} {space : Space} {source count k : Nat} {value : BitVec 8}
    (copied : Copied program g start' m space source count k value) (reached : start.Reachable program start') :
    Copied program g start m space source count k value := by
  unfold Copied at copied ⊢
  split_ifs at copied ⊢
  · obtain ⟨seen, before, after, visible⟩ := copied
    exact ⟨seen, reached.trans before, after, visible⟩
  · exact copied

theorem async_copy_expected : AsyncCopyExpected Group waves := by
  intro program g i own start c turns from' to' loadQueue storeQueue fromSpace toSpace source target r active count apart
    small srcOrder dstOrder src dst aligned owned covered differ
  have places : c.Places r from' to' loadQueue storeQueue fromSpace toSpace source target := ⟨srcOrder, dstOrder, src, dst⟩
  have e := apart.entry
  have s := apart.saved
  have b := apart.below
  obtain ⟨r₀, run₀, entry, keeps₀⟩ := copy_pair r c.entry execReg
  refine (Performs.run run₀).append fun m₀ reach₀ after₀ => ?_
  refine (Performs.each turns c.turnCode (fun done m => c.Kept r (m.wave g i).regs ∧
    (∀ lane, active lane → (∃ mask ∈ done, mask.getLsbD lane = true) →
      ∃ winner, active winner ∧ target winner = target lane ∧ ∀ k < c.size,
        Copied program g start m fromSpace (source winner) (count winner) k (m.memory g toSpace (target lane + k))) ∧
    ∀ space byte, own space byte →
      (∀ lane, active lane → space = toSpace → byte < target lane ∨ target lane + c.size ≤ byte) →
      m.memory g space byte = start.memory g space byte) m₀ ?_ ?_).append fun m₁ reach₁ holds => ?_
  · refine ⟨after₀.regs ▸ ⟨keeps₀.mono (by simp) (by simp [AsyncCopy.sregs]), fun lane => ?_⟩, ?_, fun space byte mine _ =>
      (after₀.same space byte mine).1⟩
    · rw [entry, exec_mask]
    · rintro lane _ ⟨mask, member, _⟩
      exact absurd member List.not_mem_nil
  · rintro done mask rest split m reached ⟨kept, copied, same⟩
    let turn (lane : Fin 64) := mask.getLsbD lane && r.exec[lane]
    have parts : ∀ lane, turn lane = true → mask.getLsbD lane = true ∧ active lane := fun lane on =>
      (Bool.and_eq_true _ _).mp on
    have member : mask ∈ turns := by rw [split]; simp
    refine (AsyncCopy.turn_step apart small places aligned owned mask turn (fun _ => rfl)
      (fun a b first second other => differ mask member a b (parts a first).2 (parts b second).2 (parts a first).1
        (parts b second).1 other) m kept).weaken fun m' reached' after => ?_
    obtain ⟨kept', now, away⟩ := after
    refine ⟨kept', fun lane live chosen => ?_, fun space byte mine outside =>
      (away space byte mine fun lane on => outside lane (parts lane on).2).trans (same space byte mine outside)⟩
    by_cases again : ∃ winner, turn winner = true ∧ target winner = target lane
    · obtain ⟨winner, on, equal⟩ := again
      exact ⟨winner, (parts winner on).2, equal, fun k inside =>
        equal ▸ (now winner on k inside).earlier (reach₀.trans reached)⟩
    · have old : ∃ mask ∈ done, mask.getLsbD lane = true := by
        obtain ⟨other, inside, on⟩ := chosen
        rcases List.mem_append.mp inside with before | last
        · exact ⟨other, before, on⟩
        · obtain rfl := List.mem_singleton.mp last
          exact absurd ⟨lane, (Bool.and_eq_true _ _).mpr ⟨on, live⟩, rfl⟩ again
      obtain ⟨winner, live', equal, bytes⟩ := copied lane live old
      refine ⟨winner, live', equal, fun k inside => ?_⟩
      rw [away _ _ (owned lane live k inside) fun other on _ => ?_]
      · exact (bytes k inside).later reached'
      · have := aligned_apart (aligned other (parts other on).2) (aligned lane live) fun equal' =>
          again ⟨other, on, equal'⟩
        omega
  · obtain ⟨kept, copied, same⟩ := holds
    obtain ⟨r₂, run₂, restored, keeps₂⟩ := copy_pair (m₁.wave g i).regs execReg c.entry
    refine (Performs.run run₂).weaken fun m₂ reach₂ after₂ => ?_
    refine ⟨fun lane live => ?_, fun space byte mine outside => ?_, ?_, ?_⟩
    · obtain ⟨winner, live', equal, bytes⟩ := copied lane live (covered lane live)
      refine ⟨winner, live', equal, fun k inside => ?_⟩
      rw [(after₂.same _ _ (owned lane live k inside)).1]
      exact (bytes k inside).later reach₂
    · rw [(after₂.same _ _ mine).1, same space byte mine outside]
    · rw [after₂.regs]
      refine Vector.ext fun lane bound => ?_
      change r₂.exec[(⟨lane, bound⟩ : Fin 64)] = r.exec[(⟨lane, bound⟩ : Fin 64)]
      rw [exec_mask, restored, kept.entry]
    · rw [after₂.regs]
      exact kept.keeps.trans (keeps₂.mono (by simp) (by simp [AsyncCopy.sregs]))

theorem async_copy_turns_expected : AsyncCopyTurnsExpected := by
  refine ⟨fun lane => by rw [BitVec.getLsbD_allOnes]; exact decide_eq_true lane.isLt, fun lane => ⟨_, List.mem_map.mpr ⟨lane, List.mem_range.mpr lane.isLt, rfl⟩, ?_⟩, ?_⟩
  · simp
  · intro mask member a b first second
    obtain ⟨lane, -, rfl⟩ := List.mem_map.mp member
    simp only [BitVec.getLsbD_twoPow, Bool.and_eq_true, decide_eq_true_eq] at first second
    exact Fin.ext (first.2.symm.trans second.2)

end AMDGPU.Lowering.Rows
