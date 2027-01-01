import AMDGPU.Reconstruct.PipelineLoopSpec

/-! Expected statements for the cache instructions in the work of a pipeline, and for a tile that goes from one workgroup to another.

`RoutineCrossGroupExpected` has premises about the program and about the plan. The program here meets them, so that statement is about
something. -/

namespace AMDGPU.Pipeline

open Lowering.Rows

/-- `buffer_wbl2 sc1` or `buffer_inv sc1` with its wait. -/
def control (kind : CacheOp) : Code := [(.cacheControl kind, 2), (waitAll, 1)]

/-- It can be part of the work of any wave, and uses no byte. -/
def ControlWorkExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat) (C : Counters Group) (g : Group) (kind : CacheOp),
    ∃ inside, Serial waves C g (control kind) noUse inside

/-- The tile goes from the LDS of workgroup 0 to global memory. -/
def sent : List Copy := [⟨.lds, 0, .global, 4096⟩]

/-- From there it goes to the LDS of workgroup 1. -/
def received : List Copy := [⟨.global, 4096, .lds, 0⟩]

/-- Copies the tile, writes it back and arrives. -/
def giver : Routine := .seq (.work (copies sent ++ control .writeBack) (copiesUse sent)) (.act (.arrive 0 1))

/-- Waits for the arrival, drops old values and copies the tile. -/
def taker : Routine := .seq (.act (.parity 0 0)) (.work (control .invalidate ++ copies received) (copiesUse received))

/-- The counter is in global memory, and the other workgroup arrives at it. -/
def oneCounter : Counters (Fin 2) := ⟨1, fun _ => none, fun _ => 0, fun _ => 1⟩

/-- A program for the two workgroups exists, launched from a state without anything in the caches, and the lists have a plan. Each byte of
the tile meets the conditions of `RoutineCrossGroupExpected` for a hand-over from workgroup 0 to workgroup 1. A fair execution of the
program exists, and every one ends. -/
def TwoGroupsExpected : Prop :=
  let routine (i : Fin 2 × Fin 1) : Routine := if i.1 = 0 then giver else taker
  ∃ (program : Program) (start : Machine (Fin 2) 1) (site : Fin 2 ≃ Fin 2 × Fin 1) (P : Model.Plan (Fin 2)),
    (site 0).1 = 0 ∧ (site 1).1 = 1 ∧ Launches program oneCounter routine [] (fun _ => []) start ∧ start.Launched ∧
    let M := routineModel oneCounter routine site
    M.Scheduled P ∧ Apart M P (0, 0) (1, 1) ∧
    (∀ byte, 4096 ≤ byte → byte < 4096 + 256 → routineUses oneCounter routine (site 1) 1 .global byte .read ∧
      ∀ h q use, routineUses oneCounter routine (site h) q .global byte use → use ≠ .read → h = 0 ∧ q ≤ 0) ∧
    (∃ run, Execution program start run ∧ Machine.Fair program run) ∧
    ∀ run, Execution program start run → Machine.Fair program run → ∃ n, ∀ k, n ≤ k → (run k).Finished

end AMDGPU.Pipeline
