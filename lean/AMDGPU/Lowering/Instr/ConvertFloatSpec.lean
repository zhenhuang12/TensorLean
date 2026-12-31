import AMDGPU.Lowering.Instr.ConvertOnceSpec

/-!
`cvt` from any float type to any float type with every modifier of PTX: an integer rounding (`.rni`, `.rzi`, `.rmi`,
`.rpi`) or none, and `.sat` or not. The operand is widened to binary64, which is exact. The integer rounding and the clamp
are exact there, and the result is rounded once. An integer source with `.sat` first becomes a `.f64` by
`WordToDoubleExpected` or `PairToDoubleExpected`.
-/

namespace AMDGPU.Lowering.Rows

/-- `after` is `before` rounded to an integer. -/
def IntegralValue (mode : IntegerRound) (before after : Value) : Prop :=
  match before with
  | .nan => after = .nan
  | .inf negative => after = .inf negative
  | .finite negative magnitude => ∃ (z : ℤ) (s : Bool) (m : ℚ), mode.Takes (F32.signed negative magnitude) z ∧
      after = .finite s m ∧ F32.signed s m = z

/-- The operand after the modifiers, exactly. -/
def Modified (mode : Option IntegerRound) (sat : Bool) (operand exact : Value) : Prop :=
  ∃ whole : Value, (match mode with
      | none => whole = operand
      | some mode => IntegralValue mode operand whole) ∧
    if sat then Clamped whole exact else exact = whole

/-- The pair `temp` gets the operand after the modifiers. -/
def modifyDouble (target : Target) (source : Element) (mode : Option IntegerRound) (sat : Bool) (low high : VSrc) (temp p : Nat) :
    List Instr :=
  widenElement target source temp low high ++
    ((match mode with
      | none => []
      | some mode => [.f64 target mode.opcode64 temp (doubleRegister temp) (doubleLiteral 0) (doubleLiteral 0)]) ++
      if sat then saturateDouble temp p else [])

/-- `cvt` to `.f32`, `.f16` and `.bf16`. An operand is a low and a high word, and the high word matters for `.f64` only. -/
def ConvertFloatExpected : Prop :=
  ∀ (target : Target) (source result : Element) (mode : Option IntegerRound) (sat : Bool) (dst : Nat) (low high : VSrc)
    (temp p : Nat) (r : Regs), result ≠ .f64 → p + 4 ≤ execReg → high ≠ .vgpr temp → (dst < temp ∨ temp + 12 ≤ dst) →
    TypedResult (modifyDouble target source mode sat low high temp p ++ narrowOnce target result dst temp p) r dst
      ((List.range 12).map (temp + ·)) ((List.range 4).map (p + ·)) fun lane value =>
        ∃ exact : Value, Modified mode sat (source.value (r.vsrc lane low) (r.vsrc lane high)) exact ∧ result.HoldsOnce exact value

/-- `cvt` to `.f64`, exact. The result is the pair `temp`. -/
def ConvertToDoubleExpected : Prop :=
  ∀ (target : Target) (source : Element) (mode : Option IntegerRound) (sat : Bool) (low high : VSrc) (temp p : Nat) (r : Regs),
    p + 2 ≤ execReg → high ≠ .vgpr temp →
    ∃ r', Run (modifyDouble target source mode sat low high temp p) r r' ∧
      (∀ lane : Fin 64, r.exec[lane] = true →
        Modified mode sat (source.value (r.vsrc lane low) (r.vsrc lane high)) (F64.decode (r'.vsrc64 lane (.vgpr temp)))) ∧
      Keeps r r' [temp, temp + 1] [p, p + 1]

/-! ### The functions of `.f64` -/

/-- `rcp`, `sqrt` and `rsqrt` of `.f64` in one instruction, for operands in the normal range. The error is below
`2 ^ 29` units in the last place, a relative error of `2 ^ -23`, as PTX documents for `rcp.approx.ftz.f64`. -/
def DoubleRootExpected : Prop :=
  ∀ (target : Target) (dst a : Nat) (r : Regs),
    let code (op : F64Op) : List Instr := [.f64 target op dst (doubleRegister a) (doubleLiteral 0) (doubleLiteral 0)]
    let operand (lane : Fin 64) := F64.decode (r.vsrc64 lane (.vgpr a))
    let near (exact : ℝ) (value : Double) := ∃ s m, F64.decode value = .finite s m ∧
      |((F32.signed s m : ℚ) : ℝ) - exact| ≤ 2 ^ 29 * (2 : ℝ) ^ (Int.log 2 exact - 52)
    ApproximateDouble (device target) →
    (DoubleResult (code .rcp) r dst [] fun lane value => ∀ s m, operand lane = .finite s m →
      (2 : ℚ) ^ (-1022 : ℤ) ≤ m → m ≤ (2 : ℚ) ^ (1022 : ℤ) → ∃ t n, F64.decode value = .finite t n ∧
        |F32.signed t n - 1 / F32.signed s m| ≤ 2 ^ 29 * (2 : ℚ) ^ (Int.log 2 |1 / F32.signed s m| - 52)) ∧
    (DoubleResult (code .sqrt) r dst [] fun lane value => ∀ m, operand lane = .finite false m → (2 : ℚ) ^ (-1022 : ℤ) ≤ m →
      near (Real.sqrt (m : ℝ)) value) ∧
    DoubleResult (code .rsq) r dst [] fun lane value => ∀ m, operand lane = .finite false m → (2 : ℚ) ^ (-1022 : ℤ) ≤ m →
      near (1 / Real.sqrt (m : ℝ)) value

/-- `rcp.rn.f64`: the division sequence with the numerator 1, for every operand. `QuotientExpected` gives the special
values and the error. Twenty temporaries start at `temp`. -/
def reciprocalDouble (target : Target) (dst a temp p : Nat) : List Instr :=
  loadDouble temp 0x3ff0000000000000 ++ divideDouble target dst temp a (temp + 2) p

def ReciprocalDoubleExpected : Prop :=
  ∀ (target : Target) (dst a temp p : Nat) (r : Regs), p + 2 ≤ vccReg → a + 2 ≤ temp → (dst + 2 ≤ temp ∨ temp + 20 ≤ dst) →
    ∃ r', Run (reciprocalDouble target dst a temp p) r r' ∧
      (∀ lane : Fin 64, r.exec[lane] = true →
        r'.vsrc64 lane (.vgpr dst) = F64.quotient target 0x3ff0000000000000 (r.vsrc64 lane (.vgpr a))) ∧
      (∀ lane : Fin 64, r.exec[lane] = false → r'.vsrc64 lane (.vgpr dst) = r.vsrc64 lane (.vgpr dst)) ∧
      Keeps r r' (dst :: (dst + 1) :: (List.range 20).map (temp + ·)) [p, p + 1, vccReg, vccReg + 1]

end AMDGPU.Lowering.Rows
