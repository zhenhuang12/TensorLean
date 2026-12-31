import AMDGPU.Lowering.Instr.DoubleSpec
import AMDGPU.Lowering.Instr.FloatRowsSpec

/-!
`setp`, `min`, `max`, `neg` and `abs` of `.f64`. Of the binary64 comparisons the machine decodes `v_cmp_lt_f64`
only. A number is above -infinity or below infinity, a NaN is neither, so six such comparisons decide every case.
-/

namespace AMDGPU.Lowering.Rows

open F32 (order)

/-- `v_cmp_lt_f64` on register pairs, each with a sign change or without. The masks start at `p`. -/
def lessAll (p : Nat) : List ((Nat × Bool) × (Nat × Bool)) → List Instr
  | [] => []
  | (a, b) :: rest => .vcmpLtF64 p ⟨.vgpr a.1, a.2⟩ ⟨.vgpr b.1, b.2⟩ :: lessAll (p + 2) rest

/-- `a < b`, `b < a`, and whether `a` and `b` are above -infinity or below infinity. The pair `temp` gets -infinity. -/
def orderDoubles (a b temp p : Nat) : List Instr :=
  [.vop1 .mov temp (.scalar (.lit 0)), .vop1 .mov (temp + 1) (.scalar (.lit 0xfff00000))] ++
    lessAll p [((a, false), (b, false)), ((b, false), (a, false)), ((temp, false), (a, false)),
      ((a, false), (temp, true)), ((temp, false), (b, false)), ((b, false), (temp, true))]

/-- The operands are the pairs `a` and `b`, the predicates the six masks. -/
def doublePlacement (dst : Nat) (masks : List Nat) (a b temp p : Nat) : Placement :=
  { sources := [.vgpr a, .vgpr (a + 1), .vgpr b, .vgpr (b + 1)], predicates := [p, p + 2, p + 4, p + 6, p + 8, p + 10]
    dst, masks, temp := temp + 2, maskTemp := p + 12 }

/-- The six comparisons and then `code` give `result`, a function of the two codes. Operands and results may overlap. -/
def DoubleImplements (code : Code) (outputs : List RegWidth) (result : Double → Double → List Nat × List Bool) : Prop :=
  ∀ (dst : Nat) (masks : List Nat) (a b temp p : Nat) (r : Regs), (a + 1 < temp ∨ temp + 1 < a) →
    (b + 1 < temp ∨ temp + 1 < b) → (dst + code.words.length ≤ temp ∨ temp + 2 ≤ dst) →
    (∀ low ∈ masks, low + 1 < p ∨ p + 12 ≤ low) → (doublePlacement dst masks a b temp p).Fits code → masks.length = code.masks.length →
    ∃ (r' : Regs) (words : Fin 64 → List Word) (bits : Fin 64 → List Bool),
      Run (orderDoubles a b temp p ++ (doublePlacement dst masks a b temp p).instrs code) r r' ∧
      (∀ lane : Fin 64, r.exec[lane] = true →
        let expected := result ((r.vgpr (a + 1))[lane] ++ (r.vgpr a)[lane]) ((r.vgpr (b + 1))[lane] ++ (r.vgpr b)[lane])
        values outputs (words lane) = expected.1 ∧ bits lane = expected.2) ∧
      (∀ index < code.words.length, Writes r r' (dst + index) fun lane => (words lane).getD index 0) ∧
      (∀ (index low : Nat), masks[index]? = some low → ∀ lane : Fin 64,
        (r'.mask low lane) = if r.exec[lane] then (bits lane).getD index false else r.mask low lane) ∧
      Keeps r r' ([temp, temp + 1] ++ (doublePlacement dst masks a b temp p).vregs code)
        ((List.range 12).map (p + ·) ++ (doublePlacement dst masks a b temp p).sregs code)

/-- Masks 0 to 3 say that both are numbers or infinities, and that they differ. -/
def orderedSteps : List Step :=
  [.mask .or (.src 2) (.src 3), .mask .or (.src 4) (.src 5), .maskAnd (.tmp 0) (.tmp 1), .mask .or (.src 0) (.src 1)]

def FloatCompare.doubleStep : FloatCompare → Step
  | .eq => .mask .andn2 (.tmp 2) (.tmp 3)
  | .ne => .mask .or (.tmp 3) (.tmp 3)
  | .lt => .mask .or (.src 0) (.src 0)
  | .le => .mask .andn2 (.tmp 2) (.src 1)
  | .gt => .mask .or (.src 1) (.src 1)
  | .ge => .mask .andn2 (.tmp 2) (.src 0)
  | .num => .mask .or (.tmp 2) (.tmp 2)
  | .nan => .mask .andn2 (.tmp 2) (.tmp 2)

def FloatCompare.doubleCode (compare : FloatCompare) (unordered : Bool) : Code :=
  { steps := orderedSteps ++ [compare.doubleStep,
      if unordered then .mask .orn2 (.tmp 4) (.tmp 2) else .mask .or (.tmp 4) (.tmp 4), .mask .nor (.tmp 5) (.tmp 5)]
    masks := [5, 6] }

/-- `setp.cmp.f64 p|q`: `q` is the negation of `p`. With a NaN the unordered forms are true. -/
def DoublePredicateExpected : Prop :=
  ∀ (compare : FloatCompare) (unordered : Bool), DoubleImplements (compare.doubleCode unordered) [] fun x y =>
    let holds := match order (F64.decode x), order (F64.decode y) with
      | some p, some q => compare.holds p q
      | _, _ => unordered
    ([], [holds, !holds])

/-- The other operand is taken where it is smaller or larger, and where the first is a NaN. The other one is not
taken if it is a NaN. -/
def doubleExtreme (most : Bool) : Code :=
  { steps := orderedSteps ++ [.mask .orn2 (.src (if most then 0 else 1)) (.tmp 0), .select (.src 0) (.src 2) (.tmp 4),
      .select (.src 1) (.src 3) (.tmp 4)]
    words := [.tmp 0, .tmp 1] }

/-- One of the operands: the other one for a NaN, else the smaller or larger one. -/
def extremeOf (most : Bool) (x y : Double) : Double :=
  match order (F64.decode x), order (F64.decode y) with
  | none, _ => y
  | _, none => x
  | some p, some q => if (if most then p < q else q < p) then y else x

/-- `min.f64` and `max.f64`. Zeros of both signs are equal, and the first operand is the result. -/
def DoubleExtremeExpected : Prop :=
  ∀ most : Bool, DoubleImplements (doubleExtreme most) [.w64] fun x y => ([(extremeOf most x y).toNat], [])

/-- `neg.f64` and `abs.f64` change the sign bit. -/
def DoubleSignExpected : Prop :=
  Implements { steps := [.op1 .mov (.src 0), .op2 .xor (.lit 0x80000000) (.src 1)], words := [.tmp 0, .tmp 1] }
    [.w64] 0 [.w64] (fun operands _ => some ([(BitVec.ofNat 64 (operands.getD 0 0) ^^^ 0x8000000000000000).toNat], [])) ∧
  Implements { steps := [.op1 .mov (.src 0), .op2 .and (.lit 0x7fffffff) (.src 1)], words := [.tmp 0, .tmp 1] }
    [.w64] 0 [.w64] (fun operands _ => some ([(BitVec.ofNat 64 (operands.getD 0 0) &&& 0x7fffffffffffffff).toNat], [])) ∧
  ∀ code : Double, F64.decode (code ^^^ 0x8000000000000000) = F32.opposite (F64.decode code) ∧
    F64.decode (code &&& 0x7fffffffffffffff) = magnitudeValue (F64.decode code)

end AMDGPU.Lowering.Rows
