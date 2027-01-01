import AMDGPU.AITER.AttnFwdCausal

/-!
The contract of `attn_fwd` without the log-sum-exp of the rows that see no key.

`Verified` asks for the log-sum-exp `+∞` on these rows, and the kernels store `0` or `-∞` there. `VerifiedOutside` leaves
out the value of given bytes at the end and nothing else. Every launch of the contract remains, with its wait states, the
absence of faults and races, the end of every execution, the accesses, the frame and the right numbers in all other bytes.
For `attn_fwd` the bytes are `Causal.UnservedByte`.
-/

noncomputable section

namespace AMDGPU.AITER.AttnFwd

open AMDGPU.Lowering

section

variable (S : MemSpec) (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜]

/-- The results are right outside the bytes `free`: with other values in these bytes `after` is a memory that the
specification accepts. -/
def PostOutside (L : Dispatch) (before : Memory) (free : ℕ → Prop) (after : Memory) : Prop :=
  ∃ accepted : Memory, (∀ byte, ¬free byte → accepted byte = after byte) ∧ S.post 𝕜 L before accepted

/-- `MemSpec.Verified`, where the results in the bytes `free` of a launch are not stated. -/
structure VerifiedOutside (free : Dispatch → Memory → ℕ → Prop) (target : Target) (program : Program) (entry : ℕ) :
    Prop where
  supported : ∀ sizes, S.check sizes = .ok ()
  satisfiable : ∃ L before, S.pre 𝕜 L before
  correct : ∀ firmware L before, S.pre 𝕜 L before →
    ∀ waves (start : Machine L.Group waves), L.Starts S.abi firmware entry before start →
    start.Meets target program (S.access 𝕜 L before) (fun _ => False)
      (fun after => PostOutside S 𝕜 L before (free L before) after ∧ S.frame 𝕜 L before after) (fun _ _ _ => True)

end

/-- The byte is in the log-sum-exp of a query that sees no key. -/
def Causal.UnservedByte (build : Build) (privateBytes : ℕ) (L : Dispatch) (before : Memory) (byte : ℕ) : Prop :=
  ∃ sizes state input, (Causal.memSpec build privateBytes ℝ).Holds ℝ L before sizes state input ∧
    ∃ (b : Fin sizes.batch) (h : Fin (sizes.keyHeads * sizes.group)) (i : Fin sizes.queries),
      ¬Split.RowServed input b i ∧ ∃ address : ℕ,
        eval (𝕜 := ℝ) (.ofVars (Causal.vars build)) L before (.add (.var "LSE") (.add (.add
          (.mul (.lit b) (.var "stride_lse_z")) (.mul (.lit h) (.var "stride_lse_h")))
          (.mul (.lit i) (.var "stride_lse_m")))) = some (.pointer address (.float .fp32)) ∧
        address ≤ byte ∧ byte < address + 4

/-! ### Expected statements -/

/-- A verified program also meets the contract without some bytes, and without any free byte the two are the same. -/
def OutsideExpected : Prop :=
  ∀ (S : MemSpec) (free : Dispatch → Memory → ℕ → Prop) (target : Target) (program : Program) (entry : ℕ),
    (S.Verified ℝ target program entry → VerifiedOutside S ℝ free target program entry) ∧
    ((∀ L before, S.pre ℝ L before → ∀ byte, ¬free L before byte) →
      VerifiedOutside S ℝ free target program entry → S.Verified ℝ target program entry)

/-- In a causal launch without more queries than keys every row sees a key. -/
def Causal.RowsServedExpected : Prop :=
  ∀ (build : Build) (privateBytes : ℕ) (L : Dispatch) (before : Memory) (sizes state input),
    (Causal.memSpec build privateBytes ℝ).Holds ℝ L before sizes state input →
      0 < sizes.keys → sizes.queries ≤ sizes.keys → ∀ (b : Fin sizes.batch) (i : Fin sizes.queries),
        Split.RowServed input b i

end AMDGPU.AITER.AttnFwd
