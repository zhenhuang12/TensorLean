import AMDGPU.Lowering.Instr.ElementArithmeticSpec

/-!
`setp`, `min`, `max`, `neg` and `abs` of `.f16` and `.bf16`, and of `.f16x2` and `.bf16x2` on both halves. The halves
are widened to binary32, which is exact, and compared there. `min` and `max` then select one of the original codes, so
nothing is rounded.
-/

namespace AMDGPU.Lowering.Rows

open F32 (order)

/-- A half of `source` as a binary32 number in `dst`. -/
def widenHalf (target : Target) (element : Element) (dst : Nat) (source : VSrc) (high : Bool) : List Instr :=
  [.vop2 .lshrrev dst (.scalar (.lit (if high then 16 else 0))) source,
    match element with
    | .bf16 => .vop2 .lshlrev dst (.scalar (.lit 16)) (.vgpr dst)
    | _ => .fop1 target .cvtF32F16 dst ⟨.vgpr dst, false⟩]

/-- The lower halves of `a` and `b` and then the upper ones, in four temporaries. -/
def widenHalves (target : Target) (element : Element) (temp : Nat) (a b : VSrc) : List Instr :=
  widenHalf target element temp a false ++ (widenHalf target element (temp + 1) b false ++
    (widenHalf target element (temp + 2) a true ++ widenHalf target element (temp + 3) b true))

def halfPlacement (dst : Nat) (masks : List Nat) (a b : VSrc) (temp p : Nat) : Placement :=
  { sources := [a, b, .vgpr temp, .vgpr (temp + 1), .vgpr (temp + 2), .vgpr (temp + 3)], predicates := [], dst, masks
    temp := temp + 4, maskTemp := p }

/-- The operands are widened, and then `code` gives `result`, a function of the two registers. Operands and results may
overlap. -/
def HalfImplements (element : Element) (code : Code) (outputs : List RegWidth) (result : Word → Word → List Nat × List Bool) :
    Prop :=
  ∀ (target : Target) (dst : Nat) (masks : List Nat) (a b : VSrc) (temp p : Nat) (r : Regs),
    (∀ index : Nat, VSrc.vgpr index ∈ [a, b] → index < temp ∨ temp + 4 ≤ index) →
    (dst + code.words.length ≤ temp ∨ temp + 4 ≤ dst) → (halfPlacement dst masks a b temp p).Fits code →
    masks.length = code.masks.length →
    ∃ (r' : Regs) (words : Fin 64 → List Word) (bits : Fin 64 → List Bool),
      Run (widenHalves target element temp a b ++ (halfPlacement dst masks a b temp p).instrs code) r r' ∧
      (∀ lane : Fin 64, r.exec[lane] = true →
        let expected := result (r.vsrc lane a) (r.vsrc lane b)
        values outputs (words lane) = expected.1 ∧ bits lane = expected.2) ∧
      (∀ index < code.words.length, Writes r r' (dst + index) fun lane => (words lane).getD index 0) ∧
      (∀ (index low : Nat), masks[index]? = some low → ∀ lane : Fin 64,
        (r'.mask low lane) = if r.exec[lane] then (bits lane).getD index false else r.mask low lane) ∧
      Keeps r r' ((List.range 4).map (temp + ·) ++ (halfPlacement dst masks a b temp p).vregs code)
        ((halfPlacement dst masks a b temp p).sregs code)

/-- The value of one half. -/
def halfValue (element : Element) (word : Word) (high : Bool) : Value := element.value (halfWord word high) 0

/-! ### Comparison -/

/-- The masks of `FloatCompare.code` for the numbers `x` and `y`, from the temporary mask `first`. The result is the
last of these eight. -/
def FloatCompare.steps (compare : FloatCompare) (unordered : Bool) (x y : Arg) (first : Nat) : List Step :=
  [.cmp .gtF32 x y, .cmp .gtF32 y x, .cmp .eqF32 x y, .cmp .unordF32 x y, .cmp .ordF32 x y,
    .maskAnd (.tmp first) (.tmp (first + 1)), .mask .or (.tmp (first + compare.masks.1)) (.tmp (first + compare.masks.2)),
    .mask .or (.tmp (first + 6)) (.tmp (first + if unordered then 3 else 5))]

def FloatCompare.halfCode (compare : FloatCompare) (unordered : Bool) : Code :=
  { steps := compare.steps unordered (.src 2) (.src 3) 0 ++ [.mask .nor (.tmp 7) (.tmp 7)], masks := [7, 8] }

def FloatCompare.packedCode (compare : FloatCompare) (unordered : Bool) : Code :=
  { steps := compare.steps unordered (.src 2) (.src 3) 0 ++ compare.steps unordered (.src 4) (.src 5) 8, masks := [7, 15] }

/-- The comparison of one half. With a NaN operand the unordered forms are true. -/
def FloatCompare.ofHalf (compare : FloatCompare) (unordered : Bool) (element : Element) (a b : Word) (high : Bool) : Bool :=
  match order (halfValue element a high), order (halfValue element b high) with
  | some p, some q => compare.holds p q
  | _, _ => unordered

/-- `setp.cmp.f16 p|q` and `.bf16`: `q` is the negation of `p`. For the packed types `p` is the result of the lower half
and `q` that of the upper one. -/
def HalfPredicateExpected : Prop :=
  ∀ (element : Element) (compare : FloatCompare) (unordered : Bool), element = .f16 ∨ element = .bf16 →
    HalfImplements element (compare.halfCode unordered) [] (fun a b =>
      let holds := compare.ofHalf unordered element a b false
      ([], [holds, !holds])) ∧
    HalfImplements element (compare.packedCode unordered) [] fun a b =>
      ([], [compare.ofHalf unordered element a b false, compare.ofHalf unordered element a b true])

/-! ### `min` and `max` -/

/-- Whether the second operand is taken: it is smaller or larger, or the first is a NaN. The mask is `first + 2`. -/
def extremeSteps (most : Bool) (x y : Arg) (first : Nat) : List Step :=
  [if most then .cmp .gtF32 y x else .cmp .gtF32 x y, .cmp .unordF32 x x, .mask .or (.tmp first) (.tmp (first + 1))]

def halfExtreme (most : Bool) : Code :=
  { steps := extremeSteps most (.src 2) (.src 3) 0 ++ [.select (.src 0) (.src 1) (.tmp 2)], words := [.tmp 0] }

def packedExtreme (most : Bool) : Code :=
  { steps := extremeSteps most (.src 2) (.src 3) 0 ++ (extremeSteps most (.src 4) (.src 5) 3 ++
      [.select (.src 0) (.src 1) (.tmp 2), .select (.src 0) (.src 1) (.tmp 5), .op3 .bfi (.lit 0xffff) (.tmp 0) (.tmp 1)])
    words := [.tmp 2] }

/-- Whether the second operand is the result of `min` or `max` for a half. -/
def takesSecond (most : Bool) (element : Element) (a b : Word) (high : Bool) : Bool :=
  match order (halfValue element a high), order (halfValue element b high) with
  | none, _ => true
  | _, none => false
  | some p, some q => if most then p < q else q < p

/-- One of the operands: the other one for a NaN, else the smaller or larger one. Zeros of both signs are equal, and the
first operand is the result. -/
def HalfExtremeExpected : Prop :=
  ∀ (element : Element) (most : Bool), element = .f16 ∨ element = .bf16 →
    HalfImplements element (halfExtreme most) [.w16] (fun a b =>
      ([(half (if takesSecond most element a b false then b else a) false).toNat], [])) ∧
    HalfImplements element (packedExtreme most) [.w32] fun a b =>
      ([(half (if takesSecond most element a b true then b else a) true ++
        half (if takesSecond most element a b false then b else a) false : Word).toNat], [])

/-- `neg` and `abs` change the sign bit of each half. -/
def HalfSignExpected : Prop :=
  ∀ (element : Element) (dst : Nat) (a : VSrc) (r : Regs), element = .f16 ∨ element = .bf16 →
    FloatResult [.vop2 .xor dst (.scalar (.lit 0x80008000)) a] r dst []
        (fun lane value => ∀ high, halfValue element value high = F32.opposite (halfValue element (r.vsrc lane a) high)) ∧
      FloatResult [.vop2 .and dst (.scalar (.lit 0x7fff7fff)) a] r dst []
        fun lane value => ∀ high, halfValue element value high = magnitudeValue (halfValue element (r.vsrc lane a) high)

end AMDGPU.Lowering.Rows
