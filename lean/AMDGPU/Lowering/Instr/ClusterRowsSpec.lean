import AMDGPU.Lowering.Instr.LaunchRowsSpec
import AMDGPU.Lowering.Instr.UnaryRowsSpec

/-!
The cluster registers of PTX. gfx942 and gfx950 have no clusters, so a program treats boxes of `size` workgroups as
clusters, where `size` is known when it is compiled. A launch without clusters has `size = ⟨1, 1, 1⟩`. The numbers follow
from `%ctaid`, which the launch leaves in SGPRs, and from `%nctaid`, which it leaves in the kernarg segment.
-/

namespace AMDGPU.Lowering.Rows

/-- The bits of the smallest power of two that is at least `c`. -/
def quotientShift (c : Nat) : Nat := if c ≤ 1 then 0 else (c - 1).log2 + 1

/-- The word `m` such that `n / c` is `n * (2 ^ 32 + m) / 2 ^ (32 + quotientShift c)` for every `n` below `2 ^ 32`. -/
def quotientFactor (c : Nat) : Word := BitVec.ofNat 32 ((2 ^ (32 + quotientShift c) + c - 1) / c - 2 ^ 32)

/-- `v(t+1)` gets `v(t) / c`. The sum of `v(t)` and the high half of its product with the factor has 33 bits, so it is
halved before the shift. -/
def divideConstant (c t : Nat) : List Instr :=
  if c ≤ 1 then [.vop1 .mov (t + 1) (.vgpr t)]
  else [.vop1 .mov (t + 2) (.scalar (.lit (quotientFactor c))),
    .vop2 .mulHiU32 (t + 2) (.vgpr (t + 2)) (.vgpr t),
    .vop2 .subU32 (t + 3) (.vgpr t) (.vgpr (t + 2)),
    .vop2 .lshrrev (t + 3) (.scalar (.lit 1)) (.vgpr (t + 3)),
    .vop2 .addU32 (t + 3) (.vgpr (t + 3)) (.vgpr (t + 2)),
    .vop2 .lshrrev (t + 1) (.scalar (.lit (BitVec.ofNat 32 (quotientShift c - 1)))) (.vgpr (t + 3))]

/-- `v(t+1)` gets `v(t) % c`. -/
def remainderConstant (c t : Nat) : List Instr :=
  divideConstant c t ++
    [.vop1 .mov (t + 2) (.scalar (.lit (BitVec.ofNat 32 c))),
      .vop2 .mulLoU32 (t + 2) (.vgpr (t + 2)) (.vgpr (t + 1)),
      .vop2 .subU32 (t + 1) (.vgpr t) (.vgpr (t + 2))]

/-- The place of an axis among the SGPRs of `%ctaid`. -/
def GridAxis.index : GridAxis → Nat | .x => 0 | .y => 1 | .z => 2

/-- The registers that do not need `%nctaid`. -/
inductive ClusterRegister
  /-- `%cluster_ctarank` -/
  | rank
  /-- `%cluster_nctarank` -/
  | ranks
  /-- `%cluster_ctaid` -/
  | inner (axis : GridAxis)
  /-- `%cluster_nctaid` -/
  | extent (axis : GridAxis)
  /-- `%clusterid` -/
  | cluster (axis : GridAxis)
  deriving DecidableEq, Repr

/-- The values in the workgroup at `position`. The rank counts along x first. -/
def ClusterRegister.value (register : ClusterRegister) (size position : Dim3) : Nat :=
  match register with
  | .rank => position.x % size.x + size.x * (position.y % size.y + size.y * (position.z % size.z))
  | .ranks => size.x * size.y * size.z
  | .inner axis => axis.of position % axis.of size
  | .extent axis => axis.of size
  | .cluster axis => axis.of position / axis.of size

/-- Twelve temporaries start at `t`, and `id` is the first SGPR of `%ctaid`. -/
def ClusterRegister.code (register : ClusterRegister) (size : Dim3) (id dst t : Nat) : List Instr :=
  let read (axis : GridAxis) (register : Nat) : Instr :=
    .vop1 .mov register (.scalar (.reg (id + axis.index)))
  let constant (value : Nat) : List Instr := [.vop1 .mov dst (.scalar (.lit (BitVec.ofNat 32 value)))]
  match register with
  | .rank =>
    [read .x t, read .y (t + 4), read .z (t + 8)] ++
      (remainderConstant size.x t ++ (remainderConstant size.y (t + 4) ++ (remainderConstant size.z (t + 8) ++
        [.vop1 .mov (t + 2) (.scalar (.lit (BitVec.ofNat 32 size.y))),
          .vop2 .mulLoU32 (t + 9) (.vgpr (t + 2)) (.vgpr (t + 9)),
          .vop2 .addU32 (t + 5) (.vgpr (t + 5)) (.vgpr (t + 9)),
          .vop1 .mov (t + 2) (.scalar (.lit (BitVec.ofNat 32 size.x))),
          .vop2 .mulLoU32 (t + 5) (.vgpr (t + 2)) (.vgpr (t + 5)),
          .vop2 .addU32 dst (.vgpr (t + 1)) (.vgpr (t + 5))])))
  | .ranks => constant (size.x * size.y * size.z)
  | .inner axis => read axis t :: (remainderConstant (axis.of size) t ++ [.vop1 .mov dst (.vgpr (t + 1))])
  | .extent axis => constant (axis.of size)
  | .cluster axis => read axis t :: (divideConstant (axis.of size) t ++ [.vop1 .mov dst (.vgpr (t + 1))])

/-- A cluster that is not empty and whose ranks fit in a register. -/
def ClusterSize (size : Dim3) : Prop :=
  0 < size.x ∧ 0 < size.y ∧ 0 < size.z ∧ size.x * size.y * size.z < 2 ^ 32

/-- `mov.u32 dst, %cluster_ctarank` and so on, at any place where the SGPRs of `%ctaid` are still held. -/
def ClusterRegisterExpected : Prop :=
  ∀ (d : AMDGPU.Dispatch), d.Supported → ∀ (rest : Regs) (g : d.Group) (i : Fin d.waves) (r : Regs) (size : Dim3)
    (register : ClusterRegister) (dst t : Nat), ClusterSize size → (dst < t ∨ t + 12 ≤ dst) →
    (∀ k < 3, r.sgpr (d.userCount + k) = (d.regs rest g i).sgpr (d.userCount + k)) →
    TypedResult (register.code size d.userCount dst t) r dst ((List.range 12).map (t + ·)) [] fun _ value =>
      value.toNat = register.value size (d.grid.position g)

/-- The place in the cluster belongs to the rank, as `Dim3.pos` of `PtxSem` has it, and the ranks are the numbers below
the size. A cluster of one workgroup has rank 0 and the number `%ctaid`. -/
def ClusterRankExpected : Prop :=
  ∀ size position : Dim3, ClusterSize size →
    let rank := ClusterRegister.rank.value size position
    rank < ClusterRegister.ranks.value size position ∧
      rank % size.x = (ClusterRegister.inner .x).value size position ∧
      rank / size.x % size.y = (ClusterRegister.inner .y).value size position ∧
      rank / (size.x * size.y) = (ClusterRegister.inner .z).value size position ∧
      (size = ⟨1, 1, 1⟩ → rank = 0 ∧ ∀ axis, (ClusterRegister.cluster axis).value size position = axis.of position)

/-- `mov.u32 dst, %nclusterid`: `%nctaid` is loaded as in `ExtentRegisterExpected` and divided. -/
def ClusterCountExpected (Group : Type) [DecidableEq Group] (waves : Nat) : Prop :=
  ∀ (program : Program) (g : Group) (i : Fin waves) (own : Space → Nat → Prop) (start : Machine Group waves)
    (d : Lowering.Dispatch) (abi : Abi) (axis : Axis) (offset c dst t s base : Nat), d.Legal abi →
    (.blockCount axis, offset) ∈ abi.hidden → offset % 4 = 0 → s < execReg → 0 < c → c < 2 ^ 32 →
    (dst < t ∨ t + 4 ≤ dst) →
    let r := (start.wave g i).regs
    (r.pair base).toNat = d.kernargBase →
    (∀ m, start.Reachable program m → ∀ k value, m.Visible g .scalar .global (d.kernargBase + k) value → value = d.kernarg k) →
    Performs program g i own (extentCode (.blockCount axis) offset t s base ++ (divideConstant c t ++ [.vop1 .mov dst (.vgpr (t + 1))]))
      start fun m =>
        (∀ lane : Fin 64, r.exec[lane] = true → ((m.wave g i).regs.vgpr dst)[lane].toNat = d.groups.along axis / c) ∧
        (∀ lane : Fin 64, r.exec[lane] = false → ((m.wave g i).regs.vgpr dst)[lane] = (r.vgpr dst)[lane]) ∧
        OwnSame own g start m ∧ Keeps r (m.wave g i).regs (dst :: (List.range 4).map (t + ·)) [s]

end AMDGPU.Lowering.Rows
