import AMDGPU.Lowering.Instr.AmongSpec
import AMDGPU.Lowering.Instr.ControlRowsSpec
import AMDGPU.Lowering.Launch

/-!
The special registers of PTX that the launch passes in memory or in user SGPRs: `%ntid`, `%nctaid` and `%gridid`. `%tid`,
`%ctaid` and `%laneid` are in `SpecialRegisterExpected`. AMDGPU has no register for a cluster on gfx942 and gfx950. A
program that treats boxes of workgroups as clusters gets their numbers from `%ctaid` by `ClusterNumbersExpected`.
-/

namespace AMDGPU.Lowering.Rows

variable {Group : Type} [DecidableEq Group] {waves : Nat}

/-- Load the word that holds an implicit argument and take the argument out of it. Counts have 32 bits, sizes 16. -/
def extentCode (hidden : HiddenArg) (offset dst s base : Nat) : List Instr :=
  [.sload 1 s base (4 * (offset / 4)), waitAll] ++
    [match hidden with
      | .blockCount _ => .vop1 .mov dst (.scalar (.reg s))
      | _ => .vop3 .bfeU32 dst (.scalar (.reg s)) (.scalar (.lit (BitVec.ofNat 32 (8 * (offset % 4))))) (.scalar (.lit 16))]

/-- `%nctaid` and `%ntid`: every active lane gets the number of workgroups, or the size of a workgroup, along an axis. The
host writes them to the kernarg segment (`Legal.hidden`), at their natural alignment. `held` says that a scalar load finds
the segment as the host wrote it, because no kernel writes to it. -/
def ExtentRegisterExpected (Group : Type) [DecidableEq Group] (waves : Nat) : Prop :=
  ∀ (program : Program) (g : Group) (i : Fin waves) (own : Space → Nat → Prop) (start : Machine Group waves)
    (d : Lowering.Dispatch) (abi : Abi) (hidden : HiddenArg) (offset dst s base : Nat), d.Legal abi →
    (hidden, offset) ∈ abi.hidden → offset % (match hidden with | .blockCount _ => 4 | _ => 2) = 0 →
    s < execReg →
    let r := (start.wave g i).regs
    (r.pair base).toNat = d.kernargBase →
    (∀ m, start.Reachable program m → ∀ k value, m.Visible g .scalar .global (d.kernargBase + k) value → value = d.kernarg k) →
    Performs program g i own (extentCode hidden offset dst s base) start fun m =>
      (∀ lane : Fin 64, r.exec[lane] = true → ((m.wave g i).regs.vgpr dst)[lane].toNat = d.hiddenValue hidden) ∧
      (∀ lane : Fin 64, r.exec[lane] = false → ((m.wave g i).regs.vgpr dst)[lane] = (r.vgpr dst)[lane]) ∧
      OwnSame own g start m ∧ Keeps r (m.wave g i).regs [dst] [s]

/-- The first of the two user SGPRs of the dispatch ID. -/
def _root_.AMDGPU.Lowering.Abi.dispatchIdAt (abi : Abi) : Nat :=
  2 * (abi.dispatchPtr.toNat + abi.queuePtr.toNat + abi.kernargPtr.toNat)

/-- The special registers that a PTX instruction can name. -/
inductive Special
  | tid (axis : Axis) | ntid (axis : Axis) | ctaid (axis : Axis) | nctaid (axis : Axis) | laneid
  | clusterRank | clusterCtaid (axis : Axis) | clusterSize | clusterNctaid (axis : Axis)
  | clusterid (axis : Axis) | nclusterid (axis : Axis)
  | gridid
  deriving DecidableEq

/-- `mov.u64 dst, source`. Only `%gridid` has 64 bits, so every other source is refused. -/
def wideRegisterCode (abi : Abi) (dst : Nat) : Special → Option (List Instr)
  | .gridid => some [.vop1 .mov dst (.scalar (.reg abi.dispatchIdAt)), .vop1 .mov (dst + 1) (.scalar (.reg (abi.dispatchIdAt + 1)))]
  | _ => none

/-- `mov.u64 dst, source` has code only for `%gridid`. The code gives every active lane the ID of this dispatch, while the
registers of the launch still hold it. Nothing is said about the IDs of other dispatches. -/
def GridNumberExpected : Prop :=
  (∀ (abi : Abi) (dst : Nat) (source : Special), wideRegisterCode abi dst source = none ↔ source ≠ .gridid) ∧
  ∀ (d : Lowering.Dispatch) (abi : Abi) (firmware : Firmware) (entry : Nat) (group : d.Group) (index : Nat) (wave : Wave)
    (r : Regs) (dst : Nat) (source : Special) (code : List Instr), wideRegisterCode abi dst source = some code →
    abi.dispatchId = true → d.WaveStarts abi firmware entry group index wave →
    (∀ k < 2, r.sgpr (abi.dispatchIdAt + k) = wave.regs.sgpr (abi.dispatchIdAt + k)) →
    ∃ r', Run code r r' ∧
      (∀ lane : Fin 64, r.exec[lane] = true → ((r'.vgpr (dst + 1))[lane] ++ (r'.vgpr dst)[lane] : BitVec 64) = d.dispatchId) ∧
      Keeps r r' [dst, dst + 1] []

/-- The numbers of a cluster along one axis. `size` is the extent of a cluster in workgroups and `cluster` its place among
the clusters. A member `inner` has the `%ctaid` on the right. The quotient is `%clusterid` and the rest is
`%cluster_ctaid`, which `DivideExpected` computes. `%cluster_nctaid` is the constant `size`, and `%nclusterid` the quotient
of `%nctaid`. -/
def ClusterNumbersExpected : Prop :=
  ∀ size cluster inner count : Nat, inner < size →
    let ctaid := cluster * size + inner
    ctaid / size = cluster ∧ ctaid % size = inner ∧ (count * size) / size = count

end AMDGPU.Lowering.Rows
