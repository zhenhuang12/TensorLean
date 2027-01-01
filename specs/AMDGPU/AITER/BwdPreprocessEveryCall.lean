import AMDGPU.AITER.BwdPreprocessAllServed
import AMDGPU.AITER.BwdPreprocessDomain

/-!
Every call of the served part, with its strides beyond 32 bits. `Serves` asks that the sizes of the kernel
arguments are those that the call passes, so a code object for 32-bit strides says nothing about a call with a
64-bit stride. `Proved` therefore names the set of wide strides, and includes the sizes of the arguments. The
certificates prove it in groups, one for each head size and set of wide strides, and `every_call` joins them.
-/

namespace AMDGPU.AITER.BwdPreprocess.Shared

open _root_.AMDGPU.AITER.BwdPreprocess.Select
open _root_.AMDGPU.AITER.BwdPreprocess.Addresses (Shape)

variable {target : Target}

/-- Sizes of the arguments of a call that selects `variant` and has the wide strides `wide`. The last two are the
hidden pointers. -/
def argumentSizes (variant : Variant) (wide : Nat) : List Nat :=
  (Shape.of variant ⟨0, 0, 0, 0⟩ 0 wide).kernargs.map Prod.snd ++ [8, 8]

/-- Some code object serves the calls of a variant with the wide strides `wide`, and takes their arguments. -/
def Proved (target : Target) (config : Config) (variant : Variant) (wide : Nat) : Prop :=
  ∃ words descriptor kernargs shared,
    Serves Launch.Within2GB variant config target words descriptor kernargs config.numWarps shared ∧
      kernargs.map Prod.snd = argumentSizes variant wide

/-- A certificate, as far as `Proved` needs it. -/
structure Certificate (target : Target) where
  uses : List (Variant × Config)
  wide : Nat
  proved : ∀ use ∈ uses, Proved target use.2 use.1 wide

/-- The code object has the argument sizes of each of its uses. -/
def sizesOk (uses : List (Variant × Config)) (kernargs : List (Nat × Nat)) (wide : Nat) : Bool :=
  uses.all fun use => decide (kernargs.map Prod.snd = argumentSizes use.1 wide)

def Certificate.of {uses : List (Variant × Config)} {words descriptor : List Nat} {kernargs : List (Nat × Nat)}
    {numWarps shared : Nat} (serves : ServesEach uses target words descriptor kernargs numWarps shared)
    (wide : Nat) (sizes : sizesOk uses kernargs wide = true) : Certificate target where
  uses := uses
  wide := wide
  proved use member := by
    have known := (serves use member).2.2
    have waves : use.2.numWarps = numWarps := known.1
    rw [← waves] at known
    exact ⟨words, descriptor, kernargs, shared, known, of_decide_eq_true (List.all_eq_true.mp sizes use member)⟩

/-- The variants and configs of one head size that occur with the wide strides `wide`. -/
def usesFor (target : Target) (headDim : HeadDim) (wide : Nat) : List (Variant × Config) :=
  (served.filter fun variant => decide (variant.headDim = headDim) && (wideFor variant.lengths).contains wide).flatMap
    fun variant => (allConfigs target).map (variant, ·)

/-- Every call of one head size with the wide strides `wide` has a proved code object. -/
def GroupProved (target : Target) (headDim : HeadDim) (wide : Nat) : Prop :=
  ∀ use ∈ usesFor target headDim wide, Proved target use.2 use.1 wide

/-- The table has each use. -/
def groupOk (target : Target) (headDim : HeadDim) (wide : Nat) (table : List (List (Variant × Config))) : Bool :=
  (usesFor target headDim wide).all fun use => table.any fun uses => uses.any fun other => decide (other = use)

theorem GroupProved.of_certificates {headDim : HeadDim} {wide : Nat} {certificates : List (Certificate target)}
    {table : List (List (Variant × Config))} (uses : certificates.map (·.uses) = table)
    (wides : certificates.all (fun certificate => certificate.wide.beq wide) = true)
    (all : groupOk target headDim wide table = true) : GroupProved target headDim wide := by
  intro use member
  have found := List.all_eq_true.mp all use member
  rw [← uses] at found
  simp only [List.any_eq_true, List.mem_map, decide_eq_true_eq] at found
  obtain ⟨_, ⟨certificate, listed, rfl⟩, _, here, rfl⟩ := found
  have proved := certificate.proved _ here
  rwa [Nat.eq_of_beq_eq_true (List.all_eq_true.mp wides certificate listed)] at proved

/-- **Every call of the served part.** AITER selects a variant for it, and for each config that the device may use
there is a proved code object whose arguments have the sizes of those that the call passes. -/
def EveryCall (target : Target) : Prop :=
  ∀ l : Launch, InPtxDomain l.call → l.Within2GB → ∀ cuCount tune, ∀ config ∈ configs target cuCount tune,
    ∃ variant ∈ served, select l.call = some variant ∧ ∃ words descriptor kernargs shared,
      Serves Launch.Within2GB variant config target words descriptor kernargs config.numWarps shared ∧
        kernargs.map Prod.snd = l.fields.map Prod.fst ++ [8, 8]

theorem sized_size (wide : Bool) (value : Int) : (Shape.sized wide value).1 = if wide then 8 else 4 := by
  cases wide <;> rfl

/-- The arguments of a call have the sizes that its variant and its wide strides give. -/
theorem sizes_of_call {l : Launch} {variant : Variant} (domain : InPtxDomain l.call) (within : l.Within2GB)
    (selects : select l.call = some variant) :
    argumentSizes variant l.call.wide = l.fields.map Prod.fst ++ [8, 8] := by
  have flags := Shape.flags_of (config := ⟨0, 0, 0, 0⟩) (preloaded := 0) (wide := l.call.wide) selects domain.grid.2
  rw [Shape.fields_eq flags domain.toInDomain (lengths_fit domain within.2.2)]
  unfold argumentSizes
  congr 1
  have varlen := flags.varlen
  have wide : (Shape.of variant ⟨0, 0, 0, 0⟩ 0 l.call.wide).wide = l.call.wide := rfl
  generalize Shape.of variant ⟨0, 0, 0, 0⟩ 0 l.call.wide = s at varlen wide ⊢
  unfold Shape.kernargs Shape.fieldsWith
  cases packing : l.call.packed <;> cases oneB : s.oneB <;> cases oneH : s.oneH <;> cases oneL : s.oneLongest <;>
    simp [Shape.stride, sized_size, packing, varlen, wide]

theorem every_call (groups : ∀ headDim, ∀ wide < 64, GroupProved target headDim wide) : EveryCall target := by
  intro l domain within cuCount tune config use
  obtain ⟨variant, member, selects, listed⟩ := (domain_split.1 l domain).within within
  have small : l.call.wide < 64 := List.mem_range.mp (List.mem_of_mem_filter listed)
  obtain ⟨words, descriptor, kernargs, shared, serves, sizes⟩ := groups variant.headDim _ small (variant, config)
    (List.mem_flatMap.mpr ⟨variant, List.mem_filter.mpr ⟨member, by
      rw [decide_eq_true rfl, Bool.true_and]; exact List.contains_iff_mem.mpr listed⟩,
      List.mem_map.mpr ⟨config, covers.2 target cuCount tune config use, rfl⟩⟩)
  exact ⟨variant, member, selects, words, descriptor, kernargs, shared, serves,
    sizes.trans (sizes_of_call domain within selects)⟩

end AMDGPU.AITER.BwdPreprocess.Shared
