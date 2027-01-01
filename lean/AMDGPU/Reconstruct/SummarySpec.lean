import AMDGPU.Reconstruct.OutcomeSpec
import AMDGPU.Reconstruct.SeparationSpec

/-!
Expected statements for the summary of a program. The summary is the list of values that one symbolic run
stores to global memory, each with a mask, an address and a data term (`Separation.globalPieces`). It decides
the memory after the grid completely, so a specification can be proved from the terms alone.
-/

namespace AMDGPU.Summary

open Symbolic Separation

variable {Group : Type} {waves : Nat}

/-- Some enabled lane of a wave that is present stores this value. -/
def Writes (start : Machine Group waves) (G : Graph) (events : List Event) (entry : Stored) : Prop :=
  ∃ g i, Machine.Runs start g i ∧ ∃ piece ∈ globalPieces events, ∃ lane : Fin 64,
    let env := storeEnv start G events g i
    (laneMask env G piece.maskLow piece.maskHigh)[lane] = true ∧
    piece.address.byte? env G piece.delta lane = some entry.address ∧
    piece.size = entry.size ∧ G.value env piece.data lane = entry.value

/-- The bytes that the summary writes hold the stored values. The others are the ones from launch. -/
structure Holds (start : Machine Group waves) (G : Graph) (events : List Event) (memory : Memory) : Prop where
  written : ∀ entry, Writes start G events entry → ∀ k < entry.size,
    memory (entry.address + k) = wordByte entry.value k
  unwritten : ∀ byte, (∀ entry, Writes start G events entry →
    byte < entry.address ∨ entry.address + entry.size ≤ byte) → memory byte = start.global byte

/-- The summary lists the stores of the run, no more and no less: `OneWriter` in `Footprint.CheckExpected` is about
these. -/
def WritesExpected : Prop :=
  ∀ (Group : Type) (waves : Nat) (start : Machine Group waves) (G : Graph) (events : List Event) (entry : Stored),
    Writes start G events entry ↔ ∃ w, entry ∈ (Footprint.allStores start G events).global w

/-- If each byte has one writer, exactly one memory agrees with the summary. It is the final memory of the plan. -/
def FinalMemoryExpected : Prop :=
  ∀ (Group : Type) (waves : Nat) (start : Machine Group waves) (G : Graph) (events : List Event) (memory : Memory),
    OneWriter (Footprint.allStores start G events).global →
    (Holds start G events memory ↔ memory = (Footprint.planOf start G events).globalEnd)

/-- A checked run, the wait states and a specification that follows from the summary give the conclusion of a
certificate, for every interleaving. -/
def SummaryExpected : Prop :=
  ∀ (Group : Type) [Fintype Group] [DecidableEq Group] (waves : Nat) (target : Target) (program : Program)
    (length : Nat) (access : Access) (start : Machine Group waves) (code : Code) (known : List (SReg × Word))
    (facts : Fin waves → Footprint.Known) (pc steps : Nat) (decisions : List Bool) (readbacks : List Nat)
    (last : SymPoint) (events : List Event) (post : Memory → Prop),
  let G := last.regs.graph
  let P := Footprint.planOf start G events
  code.Of program → (∀ pc, length ≤ pc → program pc = none) → Instr.unspaced target program length = [] →
  run code [] steps decisions { regs := .launch known, pc := pc } readbacks = .ok (last, events) →
  last.finished = true → Launched P start pc known →
  (∀ g i, Machine.Runs start g i → (facts i).Holds (launchEnv P start g i)) →
  Footprint.check (List.ofFn facts) G events last.interval access.ldsBytes [] = true →
  OneWriter (Footprint.allStores start G events).global →
  (∀ g i, Machine.Runs start g i → ∀ event ∈ Footprint.remaining (List.ofFn facts) G events,
    event.Holds P access g i (launchEnv P start g i) G) →
  (∀ memory, Holds start G events memory → post memory) →
    start.Meets target program access (fun _ => False) post

/-- With the separation check, each stored value is the final value of one element of a tensor: the element that
`place` names for the lane. -/
def ElementExpected : Prop :=
  ∀ (Group : Type) (waves : Nat) (start : Machine Group waves) (G : Graph) (events : List Event)
    (uniforms : Fin waves → Uniform) (forms : Fin waves → Log (Option Wide)) (fuel : Nat)
    (tensors : List Tensor) (place : Fin waves → Nat → Fin 64 → Nat × List Nat) (atoms : Group → Nat → Word)
    (regions : List Region) (memory : Memory), G.Wf → (∀ i, G.wides (uniforms i) = forms i) →
    check G uniforms forms fuel tensors events place = true →
    Layout start G events uniforms tensors place atoms regions → Holds start G events memory →
    ∀ g i, Machine.Runs start g i → ∀ (n : Nat) (piece : Piece) (lane : Fin 64) (address : Nat),
      (globalPieces events)[n]? = some piece →
      (laneMask (storeEnv start G events g i) G piece.maskLow piece.maskHigh)[lane] = true →
      piece.address.byte? (storeEnv start G events g i) G piece.delta lane = some address →
      ∃ (tensor : Tensor) (region : Region), tensors[(place i n lane).1]? = some tensor ∧
        regions[(place i n lane).1]? = some region ∧
        let element := indices (atoms g) tensor.dims (place i n lane).2
        InRange region.axes element ∧ ∀ k < region.size,
          memory (region.base + offset region.axes element + k) =
            wordByte (G.value (storeEnv start G events g i) piece.data lane) k

end AMDGPU.Summary
