import AMDGPU.Reconstruct.LoopedLdsSpec
import AMDGPU.Reconstruct.SeparationSpec

/-! Expected statements for the global stores of a program with loops. Each stretch between loop heads has one symbolic
run, and the numbers of passes depend on the inputs. `Separation.check` is evaluated once for each stretch. The
coordinates of the tensors tell the passes, the stretches and the workgroups apart. -/

namespace AMDGPU.Timeline

open Symbolic Separation

variable {waves : Nat}

/-- The environment of a wave at the start of pass `pass` of run number `index`. -/
def envAt : List (Stretch waves) → List Nat → Env → (index pass : Nat) → Env
  | stretch :: _, _, env, 0, pass => stretch.last.iterate env pass
  | stretch :: rest, count :: counts, env, index + 1, pass =>
    envAt rest counts (stretch.last.iterate env count) index pass
  | _, _, env, _, _ => env

/-- The operations of a wave are those of all its passes. -/
def PassesExpected : Prop := ∀ (waves : Nat) (program : List (Stretch waves)) (counts : List Nat) (env : Env)
    (entry : Nat × Pending), entry ∈ issuedThrough program counts env ↔
  ∃ (index pass : Nat) (stretch : Stretch waves) (count : Nat), program[index]? = some stretch ∧
    counts[index]? = some count ∧ pass < count ∧
    entry ∈ operations (envAt program counts env index pass) stretch.last.regs.graph stretch.events

/-- What a wave stores to global memory when each run is repeated as often as `counts` says. -/
def storedThrough (program : List (Stretch waves)) (counts : List Nat) (env : Env) : List Stored :=
  (issuedThrough program counts env).flatMap fun entry => entriesOf entry.2 .global

/-- A wave executes pass `pass` of run number `index`. -/
def Takes (counts : List Nat) (index pass : Nat) : Prop := ∃ count, counts[index]? = some count ∧ pass < count

open Classical in
/-- The global stores of every wave of a grid. An absent wave stores nothing. -/
noncomputable def gridStores {Group : Type} (present : Group → Fin waves → Prop) (program : Group → List (Stretch waves))
    (counts : Group → Fin waves → List Nat) (env : Group → Fin waves → Env) (w : Group × Fin waves) : List Stored :=
  if present w.1 w.2 then storedThrough (program w.1) (counts w.1 w.2) (env w.1 w.2) else []

/-- If the check succeeds for every run of every workgroup and the tensors lie apart, no byte of global memory has two
writers or two values, and all stores stay inside the tensors. The waves of a workgroup may leave a loop after different
numbers of passes. Two passes, runs or workgroups that may store to one tensor differ in a coordinate of it. -/
def LoopedGlobalExpected : Prop := ∀ (Group : Type) (waves : Nat) (program : Group → List (Stretch waves))
    (counts : Group → Fin waves → List Nat) (present : Group → Fin waves → Prop) (env : Group → Fin waves → Env)
    (sites : Group → Nat → Sites waves) (atoms : Group → Nat → Nat → Nat → Word)
    (outer : Group → Nat → Nat → Nat → List Nat) (regions : List Region),
  (∀ g index stretch, (program g)[index]? = some stretch → stretch.last.regs.graph.Wf ∧
    (∀ i, stretch.last.regs.graph.wides ((sites g index).uniforms i) = (sites g index).forms i) ∧
    Separation.check stretch.last.regs.graph (sites g index).uniforms (sites g index).forms (sites g index).fuel
      (sites g index).tensors stretch.events (sites g index).place = true ∧
    ∀ pass, (∃ i, present g i ∧ Takes (counts g i) index pass) →
      RunLayout (fun i => present g i ∧ Takes (counts g i) index pass)
        (fun i => envAt (program g) (counts g i) (env g i) index pass) stretch.last.regs.graph stretch.events
        (sites g index).uniforms (sites g index).tensors (sites g index).place (atoms g index pass)
        (outer g index pass) regions) →
  (∀ region ∈ regions, Nested region.size region.axes) →
  (regions.Pairwise fun a b => a.end ≤ b.base ∨ b.end ≤ a.base) →
  (∀ g h index index' pass pass' stretch stretch' number tensor tensor',
    (program g)[index]? = some stretch → (program h)[index']? = some stretch' →
    (∃ i, present g i ∧ Takes (counts g i) index pass) → (∃ i, present h i ∧ Takes (counts h i) index' pass') →
    (sites g index).Uses stretch.last.regs.graph stretch.events number →
    (sites h index').Uses stretch'.last.regs.graph stretch'.events number →
    (sites g index).tensors[number]? = some tensor → (sites h index').tensors[number]? = some tensor' →
    tensor.dims = tensor'.dims ∧
    ((∀ dim ∈ tensor.dims, ∀ atom ∈ dim.group, atoms g index pass atom = atoms h index' pass' atom) →
      outer g index pass number = outer h index' pass' number → g = h ∧ index = index' ∧ pass = pass')) →
  let stored (w : Group × Fin waves) := gridStores present program counts env w
  OneWriter stored ∧ ∀ w, ∀ entry ∈ stored w, ∃ region ∈ regions,
    region.base ≤ entry.address ∧ entry.address + entry.size ≤ region.end

end AMDGPU.Timeline
