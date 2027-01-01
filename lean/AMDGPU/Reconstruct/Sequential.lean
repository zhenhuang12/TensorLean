import AMDGPU.Reconstruct.SequentialSpec
import AMDGPU.Reconstruct.Frame
import AMDGPU.Reconstruct.Schedule

/-! Launches with a valid plan run as on coherent memory. -/

namespace AMDGPU

namespace Plan

variable {Group : Type} {waves : Nat} {P : Plan Group waves}
  {program : Program} {access : Access} {start : Machine Group waves} {path : Path Group waves}

/-- A plan without `Cells` has no atomic operation that runs lane by lane. -/
theorem Holds.together {g i interval op} (holds : P.Holds .none access g i interval op) :
    op.Together := by
  rintro atomic rfl
  exact holds.alone.allows

/-- The order in which the words of a valid operation land does not matter. -/
theorem Holds.land_order {g i interval op} (holds : P.Holds .none access g i interval op)
    (plain : ∀ byte, op.StoresAt .global byte → P.Plain .global byte) {space : Space}
    {first second : List (Nat × Word)} (one : first.Perm (P.arrival op space))
    (two : second.Perm (P.arrival op space)) (memory : Memory) :
    op.land memory first = op.land memory second := by
  funext byte
  by_cases writes : op.WritesAt space byte
  swap
  · rw [Pending.land_apart (views := fun _ _ => P.globalEnd) one memory writes,
      Pending.land_apart (views := fun _ _ => P.globalEnd) two memory writes]
  cases atomic : op.isAtomic with
  | false =>
    have stores := Pending.writes_stores atomic writes
    have here : P.Sole .none g interval space byte := by
      cases space with
      | lds => rfl
      | global => exact ⟨plain byte stores, rfl, rfl⟩
    have settles := fun {order : List (Nat × Word)} (perm : order.Perm (P.arrival op space))
        (lds : space = .lds) =>
      holds.leaves (byte := byte) (lds ▸ perm) memory id rfl
    rw [(holds.agree one memory here (settles one)).2.2 stores,
      (holds.agree two memory here (settles two)).2.2 stores]
  | true =>
    obtain ⟨entry, member, low, high⟩ := writes
    obtain ⟨known, words⟩ :=
      (holds.updates atomic).resolve_right (fun ⟨a, same, _⟩ => holds.together a same)
    obtain ⟨rfl, sum⟩ := words space entry member
    have aligned := (holds.allowed.2.1 entry member).1
    rw [Pending.size_atomic known] at aligned high
    obtain ⟨kind, found⟩ := Option.ne_none_iff_exists'.mp known
    rw [found] at sum
    have apart : ∀ k < 4, ¬op.StoresAt .global (entry.1 + k) := by
      intro k _ stores
      rw [stores.not_atomic] at atomic
      cases atomic
    have words := (holds.land_read aligned sum apart (fun _ same => absurd same (holds.together _)) one memory).trans
      (holds.land_read aligned sum apart (fun _ same => absurd same (holds.together _)) two memory).symm
    have bytes := congrArg (wordByte · (byte - entry.1)) words
    simp only [Memory.wordByte_read _ _ _ (show byte - entry.1 < 4 by omega),
      Nat.add_sub_cancel' low] at bytes
    exact bytes

variable [DecidableEq Group] [Fintype Group]

theorem read_unique_expected : ReadUniqueExpected := by
  rintro Group _ _ waves P program access start m path valid reachable g i op member
    ⟨space, address⟩ read k small value visible
  obtain ⟨interval, n, inv⟩ := Inv.reachable valid.toWith (fun _ _ _ => id) (fun _ _ _ => rfl) reachable
  obtain rfl := Pending.reads_space read
  let views : Nat → Fin 64 → Memory :=
    fun _ _ byte => if byte = address + k then value else m.memory g op.space byte
  let result : Completion := { views := views, order := op.arrived views, base := m.global }
  have holds := (inv.wave g i).holds valid.toWith member
  have together := holds.together
  have plain : op.isAtomic = false := by
    cases op with
    | rmw => cases read
    | lanewise atomic => exact absurd rfl (together atomic)
    | _ => rfl
  have allowed : m.Allows g op result := by
    refine ⟨fun _ _ _ byte => ?_, fun atomic same => absurd same (together atomic),
      fun _ => .inl rfl, fun _ => .refl _⟩
    by_cases same : byte = address + k
    · subst same; simpa only [result, views, ite_true] using visible
    · simp only [result, views, ite_eq_right same]; exact .inl rfl
  have chosen := inv.loads valid.toWith member plain allowed _ read k small 0 0
  have current : m.memory g op.space (address + k) =
      P.seen g i (interval g) (path.point g i (n g i)).recent op.space (address + k) := by
    have := inv.loads valid.toWith member plain (m.allows_coherent g op) _ read k small 0 0
    cases op with
    | lanewise atomic => exact absurd rfl (together atomic)
    | _ => exact this
  have picked : result.views 0 0 (address + k) = value := ite_eq_left rfl
  exact picked.symm.trans (chosen.trans current.symm)

/-- Whatever the memory system chooses, an operation completes as on coherent memory. -/
theorem Inv.sequential (valid : P.Valid program access start path) {interval n}
    {m : Machine Group waves} (inv : Inv P .none path interval n m) {g : Group} {i : Fin waves}
    {op : Pending} (member : op ∈ (m.wave g i).outstanding) {result : Completion}
    (allowed : m.Allows g op result) (rest : Wave) :
    m.complete g i op rest result = m.complete g i op rest (m.coherent g op) := by
  have wave := inv.wave g i
  have holds := wave.holds valid.toWith member
  have issued := valid.toWith.outstanding_issued g i _ wave.bound op
    ((subset_outstanding wave.vm wave.lgkm.sub).subset member)
  have plain : ∀ byte, op.StoresAt .global byte → P.Plain .global byte :=
    fun byte stores => valid.sums_apart g i op
      ((valid.toWith.issued_suffix g i wave.bound (Nat.le_refl _)).subset issued) byte (.inr stores)
  have coherent := m.allows_coherent g op
  have global := holds.land_order plain (inv.lands valid.toWith member allowed .global)
    (inv.lands valid.toWith member coherent .global) m.global
  have lds := holds.land_order plain (inv.lands valid.toWith member allowed .lds) (inv.lands valid.toWith member coherent .lds) (m.lds g)
  have regs : rest.regs.setAll (op.loaded result.views) =
      rest.regs.setAll (op.loaded (m.coherent g op).views) := by
    cases atomic : op.isAtomic with
    | false =>
      rw [Pending.loaded_congr op _ _ holds.together (inv.loads valid.toWith member atomic allowed),
        Pending.loaded_congr op _ _ holds.together (inv.loads valid.toWith member atomic coherent)]
    | true =>
      cases op with
      | rmw => rfl
      | lanewise lanes => exact absurd rfl (holds.together lanes)
      | _ => cases atomic
  have found := allowed.found fun atomic _ => valid.toWith.settles inv.coherent holds atomic
  have found' := coherent.found fun atomic _ => valid.toWith.settles inv.coherent holds atomic
  simp only [Machine.complete, found, found', Machine.memory, global, lds, regs]

theorem sequential_expected : SequentialExpected := by
  intro Group _ _ waves P program access start m m' path valid reachable agent
  obtain ⟨interval, n, inv⟩ := Inv.reachable valid.toWith (fun _ _ _ => id) (fun _ _ _ => rfl) reachable
  cases agent with
  | issue | barrier => exact .rfl
  | vm g i =>
    constructor
    · rintro ⟨op, rest, result, head, allowed, rfl⟩
      exact ⟨op, rest, head, inv.sequential valid (by simp [Wave.outstanding, head]) allowed _⟩
    · rintro ⟨op, rest, head, rfl⟩
      exact ⟨op, rest, _, head, m.allows_coherent g op, rfl⟩
  | lgkm g i position =>
    constructor
    · rintro ⟨before, op, after, result, place, split, first, allowed, rfl⟩
      exact ⟨before, op, after, place, split, first,
        inv.sequential valid (by simp [Wave.outstanding, split]) allowed _⟩
    · rintro ⟨before, op, after, place, split, first, rfl⟩
      exact ⟨before, op, after, _, place, split, first, m.allows_coherent g op, rfl⟩
  | flat g i position =>
    constructor
    · rintro ⟨before, op, after, result, place, split, allowed, rfl⟩
      exact ⟨before, op, after, place, split,
        inv.sequential valid (by simp [Wave.outstanding, split]) allowed _⟩
    · rintro ⟨before, op, after, place, split, rfl⟩
      exact ⟨before, op, after, _, place, split, m.allows_coherent g op, rfl⟩

end Plan

end AMDGPU
