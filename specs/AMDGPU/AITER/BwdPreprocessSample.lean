import AMDGPU.AITER.BwdPreprocessSelectProof
import AMDGPU.AITER.BwdPreprocessSplit
import AMDGPU.AITER.BwdPreprocessEntry
import AMDGPU.Lowering.Contract.Launch

/-!
For each code object a launch that selects it, so that no statement about its launches is empty. The call
is that of `ptxExample`, with tensors apart from each other, and memory holds its arguments.
-/

namespace AMDGPU.AITER.BwdPreprocess.Shared

open AMDGPU.Lowering (Firmware Abi)
open _root_.AMDGPU.AITER.BwdPreprocess.Select
open _root_.AMDGPU.AITER.BwdPreprocess.Addresses (Shape)

namespace Sample

/-- The strides with `2^31` more where `wide` has a bit, from bit `first` on. -/
def widen (wide first : Nat) (strides : Strides) : Strides :=
  let more (k : Nat) : Int := if wide.testBit (first + k) then 2 ^ 31 else 0
  ⟨strides.batch + more 0, strides.head + more 1, strides.query + more 2⟩

/-- Strides between rows are beyond 32 bits only if there is at most one row. -/
def call (variant : Variant) (wide : Nat := 0) : Call :=
  let call := ptxExample variant
  let rows (count : Nat) : Nat := if (wide.testBit 2 || wide.testBit 5) && count != 1 then 0 else count
  let call := { call with
    out := ⟨2 ^ 32, call.out.storageBytes⟩
    dOut := ⟨2 ^ 33, call.dOut.storageBytes⟩
    outStrides := widen wide 0 call.outStrides
    dOutStrides := widen wide 3 call.dOutStrides
    packed := call.packed.map fun (packed : Nat × Pointer) => (rows packed.1, ⟨2 ^ 40, packed.2.storageBytes⟩) }
  { call with delta := ⟨2 ^ 34, 4 * call.deltaElements⟩ }

/-- The arguments from `0x1000` on, and one row for the sequence of a varlen batch that has any. -/
def memory (call : Call) (kernargs : List (Nat × Nat)) : Memory := fun byte =>
  if 2 ^ 40 ≤ byte then 
    (if byte = 2 ^ 40 + 4 ∧ (call.packed.any fun packed => packed.1 != 0) then 1 else 0)
  else if 0x1000 ≤ byte then
    argumentByte ((Launch.fields ⟨call, 0x1000, fun _ => 0⟩).zip kernargs) (byte - 0x1000)
  else 0

def launch (variant : Variant) (wide : Nat) (kernargs : List (Nat × Nat)) : Launch :=
  ⟨call variant wide, 0x1000, memory (call variant wide) kernargs⟩

/-- The offsets of a varlen batch as `Launch.Pre` asks for them. -/
def offsetsOk (l : Launch) : Bool :=
  match l.call.packed with
  | none => true
  | some (rows, offsets) => offsets.address.beq (2 ^ 40) && decide (offsets.storageBytes ≤ 2 ^ 31 ∧
      ∀ b < l.call.batch, 0 ≤ l.offset b ∧ l.offset b ≤ l.offset (b + 1) ∧ l.offset (b + 1) ≤ rows ∧
        l.offset (b + 1) - l.offset b ≤ l.call.longest)

/-- What is evaluated for a code object. -/
def works (variant : Variant) (wide : Nat) (kernargs : List (Nat × Nat)) (kernargBytes preloaded : Nat) : Bool :=
  let l := launch variant wide kernargs
  decide (kernargBytes ≤ 0x1000 ∧ 4 * preloaded ≤ kernargBytes ∧ preloaded ≤ 14) &&
  (ptxDomainHolds l.call && (decide l.call.arguments.LengthsFit && (decide (select l.call = some variant) &&
  (decide (l.call.out.storageBytes ≤ 2 ^ 31 - 1 ∧ l.call.dOut.storageBytes ≤ 2 ^ 31 - 1 ∧
    l.call.delta.storageBytes ≤ 2 ^ 31 - 1) &&
  (offsetsOk l && decide (kernargs.map Prod.snd = l.fields.map Prod.fst ++ [8, 8] ∧
    ∀ entry ∈ l.fields.zip kernargs, ∀ k < entry.1.1,
      (l.memory (0x1000 + entry.2.1 + k)).toNat = entry.1.2 / 2 ^ (8 * k) % 2 ^ 8))))))

theorem of_works {variant : Variant} {kernargs : List (Nat × Nat)} {wide kernargBytes preloaded : Nat}
    (ok : works variant wide kernargs kernargBytes preloaded = true) :
    let l := launch variant wide kernargs
    select l.call = some variant ∧ l.Pre kernargs kernargBytes ∧ l.Within2GB ∧
      kernargBytes ≤ 0x1000 ∧ 4 * preloaded ≤ kernargBytes ∧ preloaded ≤ 14 := by
  unfold works at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨sizes, domain, fit, selects, limit, offsets, passed⟩ := ok
  intro l
  have limit : l.Within2GB := limit
  have out : l.call.out.address = 2 ^ 32 := rfl
  have dOut : l.call.dOut.address = 2 ^ 33 := rfl
  have delta : l.call.delta.address = 2 ^ 34 := rfl
  have base : l.kernarg.toNat = 0x1000 := rfl
  obtain ⟨outSmall, dOutSmall, deltaSmall⟩ := limit
  have varlen : ∀ packed ∈ l.call.packed, packed.2.address = 2 ^ 40 ∧ packed.2.storageBytes ≤ 2 ^ 31 ∧
      ∀ b < l.call.batch, 0 ≤ l.offset b ∧ l.offset b ≤ l.offset (b + 1) ∧ l.offset (b + 1) ≤ packed.1 ∧
        l.offset (b + 1) - l.offset b ≤ l.call.longest := by
    intro packed member
    have offsets : offsetsOk l = true := offsets
    unfold offsetsOk at offsets
    rw [Option.mem_def.mp member] at offsets
    simp only [Bool.and_eq_true, decide_eq_true_eq] at offsets
    exact ⟨Nat.eq_of_beq_eq_true offsets.1, offsets.2.1, offsets.2.2⟩
  refine ⟨selects, ?_, ⟨outSmall, dOutSmall, deltaSmall⟩, sizes⟩
  exact {
    domain := ptxDomain_of_holds domain
    fit
    passed
    kernarg_aligned := by rw [base]
    addresses := by
      intro pointer member
      simp only [List.cons_append, List.nil_append, List.mem_cons, Option.mem_toList,
        Option.map_eq_some_iff] at member
      rcases member with rfl | rfl | rfl | ⟨packed, isPacked, rfl⟩
      · omega
      · omega
      · omega
      · have := varlen packed isPacked; omega
    offsets := fun packed member => ⟨by rw [(varlen packed member).1]; norm_num, (varlen packed member).2.2⟩
    separate := by
      intro byte inside
      unfold Launch.inside at inside ⊢
      refine ⟨by omega, by omega, fun packed member => ?_, by omega⟩
      have := varlen packed member
      omega }

/-- The launch as a state of the machine. -/
theorem exists_applies {variant : Variant} {config : Config} {target : Target} {s : Shape}
    {kernargs : List (Nat × Nat)} {kernargBytes shared : Nat} (listed : config ∈ allConfigs target)
    (ok : works variant s.wide kernargs kernargBytes s.preloaded = true) (firmware : Firmware) :
    ∃ (l : Launch) (start : Machine (l.grid config.preBlock).Group config.numWarps),
      Applies Launch.Within2GB variant (s.abi kernargBytes shared) firmware kernargs l start := by
  have base : (launch variant s.wide kernargs).kernarg.toNat = 0x1000 := rfl
  obtain ⟨selects, pre, limit, small, room, few⟩ := of_works ok
  generalize launch variant s.wide kernargs = l at base selects pre limit
  have tuned : 0 < config.preBlock ∧ (config.numWarps = 4 ∨ config.numWarps = 8) := by
    cases target <;> simp only [allConfigs, List.mem_cons, List.not_mem_nil, or_false] at listed <;>
      rcases listed with rfl | rfl | rfl | rfl <;> decide
  let L := dispatch config.numWarps (l.grid config.preBlock) l.kernarg l.memory
  have legal : L.Legal (s.abi kernargBytes shared) := by
    have grid := pre.domain.grid
    have limits := pre.domain.gridLimit
    have longest : l.call.arguments.longest = l.call.longest := by
      unfold Call.arguments; cases l.call.packed <;> rfl
    have fits := (pre.fit l.call.arguments.longest (by simp only [List.mem_cons, or_true, true_or])).2
    rw [longest] at fits
    refine ⟨fun axis => ?_, fun axis => ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, fun _ member => nomatch member⟩
    · cases axis
      · change 0 < (l.call.longest + config.preBlock - 1) / config.preBlock ∧
          (l.call.longest + config.preBlock - 1) / config.preBlock < 2 ^ 32
        refine ⟨Nat.div_pos (by omega) tuned.1, (Nat.div_lt_iff_lt_mul tuned.1).mpr ?_⟩
        have : l.call.longest < 2 ^ 31 := by exact_mod_cast fits
        omega
      · change 0 < l.call.batch ∧ l.call.batch < 2 ^ 32; omega
      · change 0 < l.call.heads ∧ l.call.heads < 2 ^ 32; omega
    · cases axis
      · change 0 < 64 * config.numWarps ∧ 64 * config.numWarps ≤ 1024; omega
      · change 0 < 1 ∧ 1 ≤ 1024; omega
      · change 0 < 1 ∧ 1 ≤ 1024; omega
    · simp [Abi.userWords, Abi.pointerWords, Abi.preloadWords, Shape.abi, Lowering.halves]
      omega
    · change 2 + s.preloaded ≤ 16; omega
    · change l.kernarg.toNat % 8 = 0; omega
    · change l.kernarg.toNat + kernargBytes ≤ 2 ^ 64; omega
    · change 4 * (0 + s.preloaded) ≤ kernargBytes; omega
  have waves : L.waves = config.numWarps := by
    change (64 * config.numWarps * 1 * 1 + 63) / 64 = config.numWarps
    omega
  suffices some : ∀ count, L.waves = count → ∃ start : Machine L.Group count,
      start.global = l.memory ∧ L.Starts (s.abi kernargBytes shared) firmware 0 l.memory start by
    obtain ⟨start, global, starts⟩ := some _ waves
    exact ⟨l, start, selects, pre, limit, global, by unfold Starts; rw [global]; exact starts⟩
  rintro _ rfl
  exact ⟨Lowering.Contract.launchState (s.abi kernargBytes shared) firmware L 0 l.memory fun _ => 0, rfl,
    Lowering.Contract.starts_launchState 0 l.memory _ legal⟩

end Sample

end AMDGPU.AITER.BwdPreprocess.Shared
