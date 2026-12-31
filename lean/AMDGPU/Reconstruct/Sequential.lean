import AMDGPU.Reconstruct.SequentialSpec
import AMDGPU.Reconstruct.Schedule

/-! Launches with a valid plan run as on coherent memory. -/

namespace AMDGPU

/-- An operation leaves the bytes it does not write. -/
theorem Pending.land_apart {op : Pending} {space : Space} {order : List (Nat × Word)}
    (perm : order.Perm (op.written space)) (memory : Memory) {byte : Nat}
    (apart : ¬op.WritesAt space byte) : op.land memory order byte = memory byte := by
  have outside : ∀ entry ∈ order, ¬(entry.1 ≤ byte ∧ byte < entry.1 + 4) :=
    fun entry member inside => apart ⟨entry, perm.subset member, inside⟩
  cases op with
  | rmw => exact Memory.updates_apart _ _ _ _ outside
  | _ => exact Memory.writes_apart _ _ _ outside

namespace Plan

variable {Group : Type} {waves : Nat} {P : Plan Group waves}
  {program : Program} {access : Access} {start : Machine Group waves} {path : Path Group waves}

/-- The order in which the words of a valid operation land does not matter. -/
theorem Holds.land_order {g i interval op} (holds : P.Holds access g i interval op)
    (plain : ∀ byte, op.StoresAt .global byte → P.Plain .global byte) {space : Space}
    {first second : List (Nat × Word)} (one : first.Perm (op.written space))
    (two : second.Perm (op.written space)) (memory : Memory) :
    op.land memory first = op.land memory second := by
  funext byte
  by_cases writes : op.WritesAt space byte
  swap
  · rw [Pending.land_apart one memory writes, Pending.land_apart two memory writes]
  by_cases atomic : op.atomic = none
  · have stores : op.StoresAt space byte := by
      obtain ⟨entry, member, inside⟩ := writes
      exact ⟨entry, (Pending.plain_land atomic).2 space ▸ member, inside⟩
    have here : P.Plain space byte := by
      cases space with
      | lds => trivial
      | global => exact plain byte stores
    rw [(holds.agree one memory here).2.2 stores, (holds.agree two memory here).2.2 stores]
  · obtain ⟨entry, member, low, high⟩ := writes
    obtain ⟨rfl, sum⟩ := holds.updates atomic space entry member
    have aligned := (holds.allowed.2.1 entry member).1
    obtain ⟨kind, found⟩ := Option.ne_none_iff_exists'.mp atomic
    rw [found] at sum
    have apart : ∀ k < 4, ¬op.StoresAt .global (entry.1 + k) := by
      rintro k - ⟨stored, inside, -⟩
      cases op with
      | rmw => simp [Pending.stores] at inside
      | _ => exact atomic rfl
    have words := (holds.land_read aligned sum apart one memory).trans
      (holds.land_read aligned sum apart two memory).symm
    have bytes := congrArg (wordByte · (byte - entry.1)) words
    simp only [Memory.wordByte_read _ _ _ (show byte - entry.1 < 4 by omega),
      Nat.add_sub_cancel' low] at bytes
    exact bytes

variable [DecidableEq Group] [Fintype Group]

theorem read_unique_expected : ReadUniqueExpected := by
  rintro Group _ _ waves P program access start m path valid reachable g i op member
    ⟨space, address⟩ read k small value visible
  obtain ⟨interval, n, inv⟩ := Inv.reachable valid reachable
  obtain rfl := Pending.reads_space read
  let result : Completion :=
    { m.coherent g op with
      views := fun _ _ byte => if byte = address + k then value else m.memory g op.space byte }
  have allowed : m.Allows g op result := by
    refine ⟨fun _ _ byte => ?_, (m.allows_coherent g op).order⟩
    by_cases same : byte = address + k
    · subst same; simpa only [result, ite_true] using visible
    · simp only [result, ite_eq_right same]; exact (m.allows_coherent g op).views 0 0 byte
  have chosen := inv.loads valid member allowed _ read k small 0 0
  have current := inv.loads valid member (m.allows_coherent g op) _ read k small 0 0
  simp only [result, ite_true] at chosen
  exact chosen.trans current.symm

/-- Whatever the memory system chooses, an operation completes as on coherent memory. -/
theorem Inv.sequential (valid : P.Valid program access start path) {interval n}
    {m : Machine Group waves} (inv : Inv P path interval n m) {g : Group} {i : Fin waves}
    {op : Pending} (member : op ∈ (m.wave g i).outstanding) {result : Completion}
    (allowed : m.Allows g op result) (rest : Wave) :
    m.complete g i op rest result = m.complete g i op rest (m.coherent g op) := by
  have wave := inv.wave g i
  have holds := wave.holds valid member
  have issued := valid.outstanding_issued g i _ wave.bound op
    ((subset_outstanding wave.vm wave.lgkm.sublist).subset member)
  have plain : ∀ byte, op.StoresAt .global byte → P.Plain .global byte :=
    fun byte stores => valid.plain wave.bound issued (.inr stores)
  have coherent := m.allows_coherent g op
  have global := holds.land_order plain (allowed.order .global) (coherent.order .global) m.global
  have lds := holds.land_order plain (allowed.order .lds) (coherent.order .lds) (m.lds g)
  have regs : rest.regs.setAll (op.loaded result.views) =
      rest.regs.setAll (op.loaded (m.coherent g op).views) := by
    rw [Pending.loaded_congr op _ _ (inv.loads valid member allowed),
      Pending.loaded_congr op _ _ (inv.loads valid member coherent)]
  simp only [Machine.complete, global, lds, regs]

theorem sequential_expected : SequentialExpected := by
  intro Group _ _ waves P program access start m m' path valid reachable agent
  obtain ⟨interval, n, inv⟩ := Inv.reachable valid reachable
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

end Plan

end AMDGPU
