import AMDGPU.Symbolic.Meaning.Terms
import AMDGPU.Symbolic.Simplify.Bits
import AMDGPU.Symbolic.Run

/-!
Expected rewrites of low bits: each keeps the value, and the forms that address code needs are
simplified.
-/

namespace AMDGPU.Symbolic.Contracts

/-- Every rule keeps the value of the operation in every environment and lane. -/
def BitRulesExpected : Prop := ∀ rule ∈ Simplify.bitRules, rule.Sound

/-- A multiple of `2 ^ n` in a sum does not change the low `n` bits, on either side. -/
def LowBitsOfSumExpected : Prop := ∀ (x y : Word) (n : Nat), n ≤ 32 → 2 ^ n ∣ y.toNat →
  (x + y) &&& BitVec.ofNat 32 (2 ^ n - 1) = x &&& BitVec.ofNat 32 (2 ^ n - 1) ∧
  (y + x) &&& BitVec.ofNat 32 (2 ^ n - 1) = x &&& BitVec.ofNat 32 (2 ^ n - 1)

/-- `(x + (y << 3)) & 7` becomes `x & 7`. -/
def LowBitsAccepted : Prop :=
  let nodes : List Node := [⟨.sgpr 0, []⟩, ⟨.sgpr 1, []⟩, ⟨.const 3, []⟩, ⟨.lanes (.bin .shl), [1, 2]⟩,
    ⟨.lanes (.bin .add), [0, 3]⟩, ⟨.const 7, []⟩]
  firstMatch (.ofNodes nodes) (.lanes (.bin .and)) [4, 5] Simplify.bitRules =
    some (.app2 (.lanes (.bin .and)) (.ref 0) (.ref 5))

/-- `(x + (y << 2)) & 7` is not rewritten. -/
def LowBitsRejected : Prop :=
  let nodes : List Node := [⟨.sgpr 0, []⟩, ⟨.sgpr 1, []⟩, ⟨.const 2, []⟩, ⟨.lanes (.bin .shl), [1, 2]⟩,
    ⟨.lanes (.bin .add), [0, 3]⟩, ⟨.const 7, []⟩]
  firstMatch (.ofNodes nodes) (.lanes (.bin .and)) [4, 5] Simplify.bitRules = none

end AMDGPU.Symbolic.Contracts
