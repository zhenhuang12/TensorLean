import AMDGPU.Reconstruct.LoopedLdsSpec

/-!
The checks of `Stretch.Fits` from stored values of the nodes. The values of a graph are evaluated once for each wave, in
parts, and the checks of a run then share them. This needs less memory and time than an evaluation in each check.
-/

namespace AMDGPU.Timeline

open Symbolic Footprint

/-- `Facts.values` for the nodes `first ≤ index < first + count`, after the values before them. -/
def Facts.valuesFrom (facts : Facts) (G : Graph) (first count : Nat) (log : Log (Option Nat)) : Log (Option Nat) :=
  (List.range' first count).foldr (fun index next log =>
    record index ((G.get index).bind fun node =>
      (fun node args => match node? facts.registers node.op args with
        | some value => some value
        | none => match node.op, node.args with
          | .atLane k, [source] => match G.get source with
            | some ⟨.vgpr register, []⟩ => (facts.lane register k.val).map (· * Lanes.ones)
            | _ => none
          | _, _ => none) node (node.args.map fun arg => (log.get arg).join)) next log) (fun log => log) log

variable {facts : Facts} {G : Graph} {log middle last : Log (Option Nat)}

theorem Facts.values_of_parts {count : Nat} (size : G.size = count) (whole : facts.valuesFrom G 0 count .empty = last) :
    facts.values G = last := by
  subst size
  rw [← whole, valuesFrom, ← List.range_eq_range']
  rfl

private theorem record_eq (index : Nat) (value : Option Nat) (next : Log (Option Nat) → Log (Option Nat))
    (log : Log (Option Nat)) : record index value next log = next (log.push index value) := by
  cases value with
  | none => rfl
  | some value => simp only [record, force_eq]

private theorem foldr_record (value : Nat → Log (Option Nat) → Option Nat) (next : Log (Option Nat) → Log (Option Nat)) :
    ∀ (indices : List Nat) (log : Log (Option Nat)),
      indices.foldr (fun index next log => record index (value index log) next log) next log =
        next (indices.foldr (fun index next log => record index (value index log) next log) (fun log => log) log)
  | [], _ => rfl
  | index :: rest, log => by
    rw [List.foldr_cons, List.foldr_cons, record_eq, record_eq]
    exact foldr_record value next rest _

theorem Facts.valuesFrom_append {first start m n count : Nat} (front : facts.valuesFrom G first m log = middle)
    (back : facts.valuesFrom G start n middle = last) (next : first + m = start) (total : m + n = count) :
    facts.valuesFrom G first count log = last := by
  subst next total
  rw [← back, ← front]
  unfold valuesFrom
  rw [← List.range'_append_1, List.foldr_append]
  exact foldr_record _ _ _ _

variable {waves : Nat} {stretch next : Stretch waves} {limit registers : Nat} {twin : Fin waves → Fin waves}
  {logs : Fin waves → Log (Option Nat)} {wave : Fin waves}

theorem Stretch.view_of {uses : List (Use waves)}
    (stored : (fun wave => (stretch.facts wave).values stretch.last.regs.graph) = logs)
    (ok : stretch.view limit twin logs wave = some uses) :
    stretch.view limit twin (fun wave => (stretch.facts wave).values stretch.last.regs.graph) wave = some uses := by
  rw [stored, ok]

theorem Stretch.reaches_of (stored : (fun wave => (stretch.facts wave).values stretch.last.regs.graph) = logs)
    (ok : stretch.reaches next registers twin logs wave = true) :
    stretch.reaches next registers twin (fun wave => (stretch.facts wave).values stretch.last.regs.graph) wave =
      true := by
  rw [stored, ok]

theorem Stretch.keeps_of {common after : Common} {other : Fin waves}
    (stored : (fun wave => (stretch.facts wave).values stretch.last.regs.graph) = logs)
    (ok : keeps stretch.last common after (same common stretch.last.regs.graph (logs wave) (logs other)) registers =
      true) :
    keeps stretch.last common after (same common stretch.last.regs.graph
      ((stretch.facts wave).values stretch.last.regs.graph) ((stretch.facts other).values stretch.last.regs.graph))
      registers = true := by
  subst stored
  exact ok

end AMDGPU.Timeline
