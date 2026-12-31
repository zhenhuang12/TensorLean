import AMDGPU.Target

/-!
Small verification fixture for the target boundary. Input and output are separate
arrays of 32-bit cells. This model observes the completed read and write at a
lane's index. The output array includes an observable frame.
-/

namespace AMDGPU.VectorCopy

abbrev Buffer := Nat → BitVec 32

def index (t : Target) (wave : Nat) (lane : Fin t.lanes) : Nat :=
  wave * t.lanes + lane.val

def enabled (masked : Bool) (size i : Nat) : Prop :=
  masked = false ∨ i < size

def read (masked : Bool) (size : Nat) (src : Buffer) (i : Nat) : Option (BitVec 32) :=
  if masked && decide (size ≤ i) then none else some (src i)

def finish (masked : Bool) (size : Nat) (src dst : Buffer) : Buffer :=
  fun i => (read masked size src i).getD (dst i)

theorem readEnabled (masked : Bool) (size i : Nat) (src : Buffer) :
    (read masked size src i).isSome = true ↔ enabled masked size i := by
  cases masked <;> simp [read, enabled] <;> split <;> simp_all <;> omega

def InBounds (t : Target) (masked : Bool) (size : Nat) : Prop :=
  ∀ (wave : Nat) (lane : Fin t.lanes), wave * t.lanes < size →
    enabled masked size (index t wave lane) → index t wave lane < size

theorem bounded (t : Target) (size : Nat) : InBounds t true size := by
  intro wave lane _ active
  exact active.resolve_left (by decide)

theorem singleWriter (t : Target) (w v : Nat) (a b : Fin t.lanes)
    (same : index t w a = index t v b) : w = v ∧ a = b := by
  simp only [index, Target.lanes] at same
  have ha : a.val < 64 := a.isLt
  have hb : b.val < 64 := b.isLt
  exact ⟨by omega, Fin.ext (by omega)⟩

theorem covered (t : Target) (size i : Nat) (h : i < size) :
    ∃ (wave : Nat) (lane : Fin t.lanes), wave * t.lanes < size ∧ index t wave lane = i := by
  refine ⟨i / 64, ⟨i % 64, Nat.mod_lt i (by decide)⟩, ?_, ?_⟩
  · simp only [Target.lanes]
    omega
  · simp only [index, Target.lanes]
    omega

theorem copyAndFrame (size : Nat) (src dst : Buffer) (i : Nat) :
    finish true size src dst i = if i < size then src i else dst i := by
  by_cases h : i < size
  · simp [finish, read, h, Nat.not_le.mpr h]
  · simp [finish, read, h, Nat.le_of_not_gt h]

theorem missingMask (t : Target) : ¬ InBounds t false 1 := by
  intro safe
  have h := safe 0 ⟨1, by change 1 < 64; decide⟩ (by simp) (Or.inl rfl)
  exact (by decide : ¬ (1 < 1)) h

end AMDGPU.VectorCopy
