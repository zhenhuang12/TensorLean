import AMDGPU.Semantics.VectorCopy

/- Independent expected statements for the abstract wave64 fixture. Spell
out the index and mask so changing the model's predicates changes the test. -/
open AMDGPU AMDGPU.VectorCopy

example (masked : Bool) (n i : Nat) (src : Buffer) :
    (read masked n src i).isSome = true ↔ masked = false ∨ i < n :=
  readEnabled masked n i src

example (t : Target) (n w : Nat) (lane : Fin 64) (src : Buffer)
    (started : w * 64 < n)
    (observed : (read true n src (w * 64 + lane.val)).isSome = true) :
    w * 64 + lane.val < n :=
  bounded t n w lane started ((readEnabled true n _ src).mp observed)

example (t : Target) (w v : Nat) (a b : Fin 64)
    (h : w * 64 + a.val = v * 64 + b.val) : w = v ∧ a = b :=
  singleWriter t w v a b h

example (t : Target) (n i : Nat) (h : i < n) :
    ∃ w : Nat, ∃ lane : Fin 64, w * 64 < n ∧ w * 64 + lane.val = i :=
  covered t n i h

example (n : Nat) (src dst : Buffer) (i : Nat) :
    finish true n src dst i = if i < n then src i else dst i :=
  copyAndFrame n src dst i

example (t : Target) (src : Buffer) :
    ¬ (∀ (w : Nat) (lane : Fin 64), w * 64 < 1 →
      (read false 1 src (w * 64 + lane.val)).isSome = true → w * 64 + lane.val < 1) := by
  intro safe
  apply missingMask t
  intro w lane started enabled
  exact safe w lane started ((readEnabled false 1 _ src).mpr enabled)

-- Directly observe the first invalid lane of a one-element input.
example (src : Buffer) : read true 1 src 1 = none := by rfl
example (src : Buffer) : read false 1 src 1 = some (src 1) := by rfl
