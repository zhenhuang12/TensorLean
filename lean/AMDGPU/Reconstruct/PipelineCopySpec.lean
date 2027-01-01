import AMDGPU.Reconstruct.PipelineWorkSpec

/-! Expected statements for work that copies tiles, and for pipelines whose waves copy tiles through ring buffers.

A tile is 64 words, one for each lane. A producer copies tiles from global memory to a slot in LDS before it says that the slot is
full. A consumer copies them from the slot to global memory of its own after it has waited, and then frees the slot. All 64 lanes
work, and one lane stands for the wave in the synchronization. -/

namespace AMDGPU.Pipeline

open Lowering.Rows

variable {Group : Type} [DecidableEq Group] {waves : Nat} {ι : Type}

/-- A tile goes from one place to the other. -/
structure Copy where
  source : Space
  first : Nat
  target : Space
  last : Nat

/-- `v10` has the address in LDS, or `v10` and `v11` the one in global memory. -/
def tileAddress : Space → Address
  | .lds => .lds 10 0
  | .global => .global 10 0

namespace Copy

/-- `v8` is the offset of the lane, `v12` the word. -/
def code (c : Copy) : List (Instr × Nat) :=
  let aim (place : Nat) : List (Instr × Nat) :=
    [(.vop2 .addU32 10 (.scalar (.lit (BitVec.ofNat 32 place))) (.vgpr 8), 2),
      (.vop1 .mov 11 (.scalar (.lit (BitVec.ofNat 32 (place / 2 ^ 32)))), 2)]
  [(.smov64 execReg (.lit (-1)), 1), (.mbcnt false 8 (.scalar (.lit (-1))) (.scalar (.lit 0)), 2),
    (.mbcnt true 8 (.scalar (.lit (-1))) (.vgpr 8), 2), (.vop2 .lshlrev 8 (.scalar (.lit 2)) (.vgpr 8), 1)] ++
  aim c.first ++ [(.load 1 12 (tileAddress c.source), 2), (waitAll, 1)] ++
  aim c.last ++ [(.store 1 12 (tileAddress c.target), 2), (waitAll, 1), (.smov64 execReg (.lit 1), 1)]

/-- The tile lies within 4 GiB, and in LDS within the addresses that the instructions reach. -/
def Reached (space : Space) (place : Nat) : Prop :=
  place % 2 ^ 32 + 256 ≤ 2 ^ 32 ∧ place < if space = .lds then 2 ^ 32 else 2 ^ 64

def Fits (c : Copy) : Prop := Reached c.source c.first ∧ Reached c.target c.last

def uses (c : Copy) (space : Space) (byte : Nat) (use : Use) : Prop :=
  use = .read ∧ space = c.source ∧ c.first ≤ byte ∧ byte < c.first + 256 ∨
    use = .write ∧ space = c.target ∧ c.last ≤ byte ∧ byte < c.last + 256

/-- The target has no counter that workgroup `g` can reach. -/
def Clear (c : Copy) (C : Counters Group) (g : Group) : Prop :=
  ∀ o < C.number, (∀ h, C.home o = some h → h = g) → c.target = (if (C.home o).isSome then .lds else .global) →
    C.place o + 4 ≤ c.last ∨ c.last + 256 ≤ C.place o

end Copy

/-- The code of copies, one after the other. -/
def copies (list : List Copy) : List (Instr × Nat) := list.flatMap Copy.code

def copiesUse (list : List Copy) (space : Space) (byte : Nat) (use : Use) : Prop := ∃ c ∈ list, c.uses space byte use

/-- Copies are work. -/
def CopiesExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat) (C : Counters Group) (g : Group) (list : List Copy),
    (∀ c ∈ list, c.Fits ∧ c.Clear C g) → ∃ inside, Serial waves C g (copies list) (copiesUse list) inside

/-- Once the wave stands before the last instruction of the copy, the target has had the 64 words that the lanes loaded. Each byte
loaded is one that the memory could return at some time during the copy. -/
def CopiedExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat) (program : Program) (g : Group) (i : Fin waves) (own : Space → Nat → Prop)
    (start : Machine Group waves) (c : Copy), c.Fits → (∀ byte, c.last ≤ byte → byte < c.last + 256 → own c.target byte) →
    Performs program g i own (c.code.map Prod.fst) start fun m => ∀ lane < 64, ∀ k < 4, ∃ seen : Machine Group waves,
      start.Reachable program seen ∧ seen.Reachable program m ∧
        seen.Visible g .vector c.source (c.first + 4 * lane + k) (m.memory g c.target (c.last + 4 * lane + k))

end AMDGPU.Pipeline
