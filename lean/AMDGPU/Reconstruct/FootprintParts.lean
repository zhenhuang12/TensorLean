import AMDGPU.Reconstruct.FootprintCert

/-! `Footprint.check` from stored values of the nodes, which are evaluated once for each wave. -/

namespace AMDGPU.Footprint

open Symbolic

theorem check_eq {known : List Known} {G : Graph} {logs : List (Log (Option Nat))} {used : Log (Option Nat)}
    (stored : known.map (values G) = logs) (settled : depends G = used) (events : List Event) (intervals limit : Nat)
    (twice : List Nat) : check known G events intervals limit twice =
      (events.all (early used intervals) && (List.range (intervals + 1)).all fun interval =>
        match all? (logs.map fun log => gather log interval events) with
        | none => false
        | some touched => separate limit (twice.contains interval) touched) := by
  subst stored settled
  rfl

end AMDGPU.Footprint
