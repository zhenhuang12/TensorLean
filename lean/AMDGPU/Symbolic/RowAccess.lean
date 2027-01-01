import AMDGPU.Symbolic.Wide

/-!
The offset of a masked access in a program that runs with a full `EXEC` mask. The compiler merges each result with
the old value of its register under the mask, so `if row < limit then offset else outside` is hidden behind
selections whose condition is known. `peel` removes these.
-/

namespace AMDGPU.Symbolic

/-- The node without selections whose condition is the same known truth in all lanes. -/
def Graph.peel (G : Graph) (forms : Log (Option Wide)) : Nat → Id → Id
  | 0, id => id
  | fuel + 1, id => match G.get id with
    | some ⟨.lanes .select, [condition, a, b]⟩ => match (forms.get condition).join with
      | some ⟨constant, []⟩ =>
        let on := Lanes.nonzero constant
        bif on.beq Lanes.ones then G.peel forms fuel a else bif on.beq 0 then G.peel forms fuel b else id
      | _ => id
    | _ => id

/-- Two scalar registers that hold the lanes with `row < limit`, from an earlier comparison. The atoms `low` and `high`
are the registers. -/
structure RowMask where
  low : Nat
  high : Nat
  row : Wide
  limit : Wide
  deriving DecidableEq, Repr

/-- The forms `row` and `limit` of a node that is not 0 where `row < limit`. -/
def Graph.rowTest (G : Graph) (masks : List RowMask) (forms : Log (Option Wide)) : Nat → Id → Option (Wide × Wide)
  | 0, _ => none
  | fuel + 1, id => match G.get (G.peel forms fuel id) with
    | some ⟨.lanes .nonzero, [a]⟩ => G.rowTest masks forms fuel a
    | some ⟨.lanes .slt, [a, b]⟩ => (forms.get a).join.bind fun row => (forms.get b).join.map fun limit => (row, limit)
    | some ⟨.laneBit, [low, high]⟩ => (masks.find? fun mask =>
        (forms.get low).join == some (Wide.same ⟨0, [(mask.low, 1)]⟩) &&
          (forms.get high).join == some (Wide.same ⟨0, [(mask.high, 1)]⟩)).map fun mask => (mask.row, mask.limit)
    | _ => none

/-- An access of a buffer in the lanes where `row < limit`. Other lanes have no address. -/
structure RowAccess where
  low : Id
  high : Id
  row : Wide
  limit : Wide
  offset : Wide
  records : Nat
  deriving DecidableEq, Repr

def Graph.rowAccess (G : Graph) (masks : List RowMask) (forms : Log (Option Wide)) (fuel : Nat) : Address → Option RowAccess
  | .buffer low high offset records => match G.get (G.peel forms fuel offset) with
    | some ⟨.lanes .select, [condition, a, b]⟩ =>
      (G.rowTest masks forms fuel condition).bind fun test => (forms.get a).join.bind fun inside =>
        (forms.get b).join.bind fun outside => (forms.get records).join.bind fun size =>
          let records := Lanes.lane size.constant 0
          bif outside == ⟨2 ^ 31 * Lanes.ones, []⟩ && (size == ⟨records * Lanes.ones, []⟩ && records.ble (2 ^ 31)) then
            some ⟨low, high, test.1, test.2, inside, records⟩ else none
    | _ => none
  | _ => none

end AMDGPU.Symbolic
