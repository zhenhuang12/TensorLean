import AMDGPU.Reconstruct.Replay.AttnFwd950.Paths
import AMDGPU.Reconstruct.SeparationParts

/-! The tensors and the places in the global stores of the captured `attn_fwd` kernel of gfx950, which
`AttnFwd950.Stores` checks. Each evaluation in the kernel has a module of its own, so that none needs much memory. -/

namespace AMDGPU.Footprint.AttnFwd950

open Symbolic Separation

set_option maxRecDepth 1000000

/-- The tensor index that the program calculates from `s16`. `s16` counts the workgroups of a grid with two
columns, and the program spreads them over the dies. Node 30 holds this index. -/
def head (x : Word) : Word :=
  let shifted := x + x.sshiftRight 31 >>> 29
  let rest := x - (shifted &&& 0xfffffff8)
  if rest.slt 2 then rest + shifted.sshiftRight 3 else shifted.sshiftRight 3 + 2

theorem head_eq : ∀ x : Word, x.toNat < 2 → head x = x := by
  intro x small
  obtain rfl | rfl : x = 0 ∨ x = 1 := by
    have : x.toNat = 0 ∨ x.toNat = 1 := by omega
    exact this.imp (fun h => BitVec.eq_of_toNat_eq h) (fun h => BitVec.eq_of_toNat_eq h)
  all_goals decide

def uniforms (taken : Bool) (i : Fin 4) : Uniform := launchUniform (graph taken) (64 * i) [] [30]

evaluate_def table := (.ok (([true, false].map fun taken => (List.range 4).map fun i =>
  (graph taken).wides (launchUniform (graph taken) (64 * i) [] [30]))) : Except Unit (List (List (Log (Option Wide)))))

theorem table_eq : ([true, false].map fun taken => (List.range 4).map fun i =>
    (graph taken).wides (launchUniform (graph taken) (64 * i) [] [30])) = table := by kernel_rfl

def forms (taken : Bool) (i : Fin 4) : Log (Option Wide) :=
  ((table[(if taken then 0 else 1)]?.getD [])[i.val]?).getD .empty

theorem forms_eq (taken : Bool) (i : Fin 4) : (graph taken).wides (uniforms taken i) = forms taken i := by
  unfold forms uniforms
  rw [← table_eq]
  cases taken <;> simp

/-- The pointers of a tensor. The program masks the upper word again for each store. -/
def pointers (taken : Bool) (index : Nat) : List (Id × Id) :=
  ((globalPieces (events taken)).filterMap fun piece => match piece.address with
    | .buffer low high _ _ => if (graph taken).isSgpr index low then some (low, high) else none
    | _ => none).eraseDups

/-- `s17` counts blocks of 128 rows, `s18` indexes the batch, and atom 240 is the index of node 30. The strides are
arguments. -/
def tensors (taken : Bool) : List Tensor :=
  [{ pointers := pointers taken 8, size := 4
     dims := [⟨⟨4, []⟩, 128, some 17⟩, ⟨⟨0, [(161, 4)]⟩, 1, some 240⟩, ⟨⟨0, [(160, 4)]⟩, 1, some 18⟩] },
   { pointers := pointers taken 10, size := 4
     dims := [⟨⟨4, []⟩, 64, none⟩, ⟨⟨0, [(149, 2)]⟩, 128, some 17⟩, ⟨⟨0, [(148, 2)]⟩, 1, some 240⟩,
       ⟨⟨0, [(147, 2)]⟩, 1, some 18⟩] }]

/-- The first value of the program is the number of a row. The other 32 are four words of eight groups of columns.
Lanes 32 to 63 store the columns after those of lanes 0 to 31. -/
def place (i : Fin 4) (n : Nat) (lane : Fin 64) : Nat × List Nat :=
  if n = 0 then (0, [64 * i + lane, 0, 0])
  else (1, [8 * ((n - 1) / 4) + (n - 1) % 4 + 4 * (lane / 32), 32 * i + lane % 32, 0, 0])

def Checked (taken : Bool) : Prop :=
  Separation.check (graph taken) (uniforms taken) (forms taken) 20 (tensors taken) (events taken) place = true

/-- The places of wave `i` on a path. -/
def WavePlaced (taken : Bool) (i : Fin 4) : Prop :=
  wavePlaced (graph taken) (uniforms taken) (forms taken) 20 (tensors taken) (events taken) place i = true

/-- The check of the first path for other tensors or places. -/
def checkWith (tensors : List Tensor) (place : Fin 4 → Nat → Fin 64 → Nat × List Nat) : Bool :=
  Separation.check (graph true) (uniforms true) (forms true) 20 tensors (events true) place

end AMDGPU.Footprint.AttnFwd950
