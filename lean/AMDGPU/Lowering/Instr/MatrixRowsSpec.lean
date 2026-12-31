import AMDGPU.Lowering.Instr.GatherSpec
import AMDGPU.Lowering.Instr.LayoutSpec
import AMDGPU.Lowering.Instr.TensorRowSpec

/-!
`ldmatrix` and `stmatrix` as whole rows, with and without `.trans`, for one to four matrices. The code moves the row
addresses between the lanes and then does two 16-bit accesses for each matrix and lane. `v_readlane_b32` reads
inactive lanes too. PTX requires all lanes of the warp.
-/

namespace AMDGPU.Lowering.Rows

/-- `regs k` is the register of matrix `k`, and `addr` holds the row addresses. The code uses 24 VGPRs from `v` and
four SGPRs from `s`. -/
structure MatrixMove where
  trans : Bool
  count : Nat
  addr : Nat
  regs : Nat → Nat
  v : Nat
  s : Nat

/-- Lane `index` of the warp of `lane`. -/
def laneOfWarp (lane : Fin 64) (index : Nat) : Fin 64 := Fin.ofNat 64 (32 * (lane.val / 32) + index)

namespace MatrixMove

variable (c : MatrixMove)

/-- Half `part % 2` of matrix `part / 2`. -/
def half (part : Nat) : Fin 2 := Fin.ofNat 2 part

/-- The addresses of all halves, in the registers from `v`. -/
def addresses : List Instr :=
  gather c.s c.v (2 * c.count) (fun part lane => .of c.addr (laneOfWarp lane (matrixRowLane c.trans (part / 2) lane (half part)))) ++
  (gather c.s (c.v + 8) (2 * c.count) (fun part lane => .word (BitVec.ofNat 32 (matrixDistance c.trans lane (half part)))) ++
  (List.range (2 * c.count)).map fun part => .vop2 .addU32 (c.v + part) (.vgpr (c.v + 8 + part)) (.vgpr (c.v + part)))

def loadCode : List Instr :=
  c.addresses ++ ((List.range (2 * c.count)).flatMap (fun part =>
      [.narrowLoad ⟨true, false, .word⟩ (c.v + 16 + part) (.lds (c.v + part) 0), waitAll]) ++
    (List.range c.count).map fun k => .vop3 .lshlOr (c.regs k) (.vgpr (c.v + 16 + (2 * k + 1))) (.scalar (.lit 16))
      (.vgpr (c.v + 16 + 2 * k)))

/-- The lanes store one after the other, as in `PtxSem`, so rows may overlap. -/
def storeCode : List Instr :=
  c.addresses ++ ((List.range (2 * c.count)).map (fun part =>
      .vop2 .lshrrev (c.v + 16 + part) (.scalar (.lit (BitVec.ofNat 32 (16 * (part % 2))))) (.vgpr (c.regs (part / 2)))) ++
    ([.smov64 (c.s + 2) (.reg execReg)] ++ (((List.finRange 64).flatMap fun lane => (List.range (2 * c.count)).map (lane, ·)).flatMap
      (fun item => [.smov execReg (.lit ((BitVec.twoPow 64 item.1.val).extractLsb' 0 32)),
        .smov (execReg + 1) (.lit ((BitVec.twoPow 64 item.1.val).extractLsb' 32 32)),
        .sand64 execReg (.reg execReg) (.reg (c.s + 2))] ++
        [.narrowStore true false (c.v + 16 + item.2) (.lds (c.v + item.2) 0), waitAll]) ++
      [.smov64 execReg (.reg (c.s + 2))])))

def vregs : List Nat := (List.range 24).map (c.v + ·)
def sregs : List Nat := [c.s, c.s + 2, c.s + 3, execReg, execReg + 1]

structure Apart : Prop where
  count : c.count ≤ 4
  free : c.s + 4 ≤ execReg
  addr : c.addr < c.v ∨ c.v + 24 ≤ c.addr
  regs : ∀ k < c.count, c.regs k < c.v ∨ c.v + 24 ≤ c.regs k

/-- The row addresses in the warp of a lane, by the number of the lane that holds them. -/
def rows (r : Regs) (lane : Fin 64) (index : Nat) : Nat := ((r.vgpr c.addr)[laneOfWarp lane index]).toNat

/-- The address of a half, by the row and column that PTX gives it. -/
def place (r : Regs) (lane : Fin 64) (part : Nat) : Nat :=
  if c.trans then matrixItem (c.rows r lane) (part / 2) (2 * (lane.val % 4) + part % 2) (lane.val % 32 / 4)
  else matrixItem (c.rows r lane) (part / 2) (lane.val % 32 / 4) (2 * (lane.val % 4) + part % 2)

/-- PTX requires row addresses that are multiples of 16. -/
def Aligned (r : Regs) : Prop :=
  ∀ lane : Fin 64, r.exec[lane] = true → ∀ index < 8 * c.count, c.rows r lane index % 16 = 0

end MatrixMove

/-- `ldmatrix`. The destinations may be the address register. A register that is named twice gets the last matrix. -/
def LoadMatrixRowExpected (Group : Type) [DecidableEq Group] (waves : Nat) : Prop :=
  ∀ (program : Program) (g : Group) (i : Fin waves) (own : Space → Nat → Prop) (start : Machine Group waves)
    (c : MatrixMove), c.Apart →
    let r := (start.wave g i).regs
    c.Aligned r →
    Performs program g i own c.loadCode start fun m =>
      (∀ k < c.count, (∀ later, k < later → later < c.count → c.regs later ≠ c.regs k) → ∀ lane : Fin 64,
        ((m.wave g i).regs.vgpr (c.regs k))[lane] = (r.vgpr (c.regs k))[lane] ∧ r.exec[lane] = false ∨
        r.exec[lane] = true ∧ ∀ half < 2, ∀ byte < 2, Seen program g start m .lds (c.place r lane (2 * k + half) + byte)
          (wordByte ((m.wave g i).regs.vgpr (c.regs k))[lane] (2 * half + byte))) ∧
      OwnSame own g start m ∧ (m.wave g i).regs.exec = r.exec ∧
      Keeps r (m.wave g i).regs (c.vregs ++ (List.range c.count).map c.regs) c.sregs

/-- `stmatrix`. The halves are stored in the order of `PtxSem`: by lane, matrix and half. -/
def StoreMatrixRowExpected (Group : Type) [DecidableEq Group] (waves : Nat) : Prop :=
  ∀ (program : Program) (g : Group) (i : Fin waves) (own : Space → Nat → Prop) (start : Machine Group waves)
    (c : MatrixMove), c.Apart →
    let r := (start.wave g i).regs
    c.Aligned r →
    let items := (List.finRange 64).flatMap fun lane => (List.range (2 * c.count)).map (lane, ·)
    let writes (item : Fin 64 × Nat) (byte : Nat) :=
      r.exec[item.1] = true ∧ c.place r item.1 item.2 ≤ byte ∧ byte < c.place r item.1 item.2 + 2
    (∀ item ∈ items, ∀ byte, writes item byte → own .lds byte) →
    Performs program g i own c.storeCode start fun m =>
      (∀ byte, own .lds byte → Landed items writes
        (fun item byte value => value = wordByte (r.vgpr (c.regs (item.2 / 2)))[item.1]
          (2 * (item.2 % 2) + (byte - c.place r item.1 item.2)))
        byte (start.lds g byte) (m.lds g byte)) ∧
      (∀ byte, own .global byte → m.global byte = start.global byte) ∧
      (m.wave g i).regs.exec = r.exec ∧ Keeps r (m.wave g i).regs c.vregs c.sregs

end AMDGPU.Lowering.Rows
