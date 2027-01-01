import AMDGPU.AITER.AttnFwdNoKeys
import AMDGPU.AITER.AttnFwdServed

/-!
The domain of `flash_fwd_kernel_spec` in two parts, for the contracts of `attn_fwd`.

The PTX Goals with `Is_even_MN = false` admit a sequence without keys, and a window can hide all keys of a
query. Their `write_fits` proves that `flash_fwd_kernel` stores `+∞` as the log-sum-exp of such a query.
`attn_fwd` stores 0 for a sequence without keys (`NoKeys.StoresZero`), and its compiled softmax has `-∞` for a
query whose keys are all masked (`Symbolic.Softmax.logTerm`). So a certificate of `attn_fwd` cannot prove the log-sum-exp
of these rows. The user is asked to accept that for the rows outside `RowServed` and for nothing else, so the
declaration has to keep every other claim on all launches, also on those in the second part below.

| entry | statement | outcome |
| --- | --- | --- |
| the declaration | the contract on all launches, without the log-sum-exp of the rows outside `RowServed` | to be proved for each code object |
| `/exceeded` | `NoKeys.StoresZero`, a launch of the other part that AITER accepts | disproved |
| `/domain` | `DomainExpected` | proved in `AttnFwdSplitProof` |
-/

namespace AMDGPU.AITER.AttnFwd.Split

open AMDGPU.Shared AMDGPU.Shared.Flash2 AMDGPU.Lowering
open CUDA.flash_attention_2.src.csrc.flash_attn.src
open flash_fwd_launch_template

/-- What the specification asks for, row by row. A row that sees a key has a number as its log-sum-exp for every head.
A row that sees none has `+∞` and the output 0. A launch is in the first part if all its rows are of the first kind, and
in the second part if one is of the second kind, so every launch is in one of them. -/
def PartsExpected : Prop :=
  ∀ (B Hk G D : ℕ) (seqlen_q seqlen_k : Fin B → ℕ) (input),
    let output := (flash_fwd_kernel_spec (𝕜 := ℝ) B Hk G D seqlen_q seqlen_k).f_math () input
    (∀ (b : Fin B) (i : Fin (seqlen_q b)) (h : Fin (Hk * G)),
      (RowServed input b i → ∃ x : ℝ, output.softmax_lse b h i = x) ∧
      (¬RowServed input b i → output.softmax_lse b h i = ⊤ ∧ ∀ d, output.o b i h d = 0)) ∧
    (Served input ↔ ∀ b i, RowServed input b i) ∧
    (Exceeded input ↔ ∃ b i, ¬RowServed input b i) ∧
    (Exceeded input ↔ ¬Served input)

/-- A sequence with queries and without keys lies in the second part, whatever the inputs hold. -/
def EmptySequenceExpected : Prop :=
  ∀ (B Hk G D : ℕ) (seqlen_q seqlen_k : Fin B → ℕ) (input : flash.BatchAttn ℝ B Hk G D seqlen_q seqlen_k)
    (b : Fin B), 0 < seqlen_q b → seqlen_k b = 0 → Exceeded input

/-- Both parts have inputs in range at sizes that `attn_fwd` is compiled for. The second has the lengths of the
launch in `NoKeys.Launch`. -/
def InhabitedExpected : Prop :=
  (∃ input, (flash_fwd_kernel_spec (𝕜 := ℝ) 1 2 1 128 (fun _ => 130) fun _ => 77).Pre () input ∧ Served input) ∧
  ∃ input, (flash_fwd_kernel_spec (𝕜 := ℝ) 1 2 1 128 (fun _ => 130) fun _ => 0).Pre () input ∧ Exceeded input

/-- The PTX Goals with `Is_even_MN = true` and no mask (`b211300add`, `sm100_7e0b7a03f1`, `sm100_ee82cff400`,
`sm90_865a5c6c44`) have no launch in the second part: all problems have the `seqlen_k > 0` keys of the launch, and
every query sees all of them. -/
def FixedLengthExpected : Prop :=
  ∀ (B Hk G D : ℕ) (seqlen_q seqlen_k : Fin B → ℕ) (layout),
    (flash_fwd_kernel_spec (𝕜 := ℝ) B Hk G D seqlen_q seqlen_k).Layout = some layout →
    ∀ (env : SourceEnv) (input), Launches layout env () input →
      env.value "Is_even_MN" ≠ 0 → env.value "Is_local" = 0 → env.value "Is_causal" = 0 →
        (∀ b, 0 < seqlen_k b ∧ (seqlen_k b : ℤ) = env.value "params.seqlen_k") ∧ Served input ∧ ¬Exceeded input ∧
          ∀ (b : Fin B) (i : Fin (seqlen_q b)) j, Sees (input.problem b) i j

def DomainExpected : Prop := PartsExpected ∧ EmptySequenceExpected ∧ InhabitedExpected

end AMDGPU.AITER.AttnFwd.Split
