import AMDGPU.AITER.BwdPreprocessDomain
import AMDGPU.AITER.BwdPreprocessParts
import AMDGPU.AITER.BwdPreprocessSplitWrap
import AMDGPU.AITER.BwdPreprocessExceededRuns

/-!
The declarations of the four Goals that fail for storages above `2^31 - 1` bytes, with small launches of
three rows and a query stride of `2^30`. Row 2 has element index `2^31`, and the code loads it from
`2^32` bytes before the tensor.

* One head: the code never reads the rows of `Out` and `DO` at index `2^31`. It leaves the same entry
  whether they hold ones or twos, although the sums are 128 and 512.
* Two heads: `Delta` lies at the wrapped address, which is outside the storages of the inputs. The
  workgroup of one head loads there while the other stores its entries.
-/

namespace AMDGPU.AITER.BwdPreprocess.Shared

open AMDGPU.Lowering (Firmware)
open _root_.AMDGPU.AITER.BwdPreprocess.Select

/-- The launches of the second part of `DomainSplit`, under the condition of the PTX Goals. -/
def Launch.Exceeded (l : Launch) : Prop := l.PtxSafe ∧ l.Oversized

/-- What is wrong for the launches of a code object with storages above `2^31 - 1` bytes. The order
of the reduction is free in `FinalValues`, so every order has to fail. -/
structure PartFails (target : Target) (words descriptor : List Nat) (kernargs : List (Nat × Nat))
    (num_warps shared : Nat) : Prop where
  drf_holds :
    SomeLaunchFails Launch.Exceeded DataRaceFree target words descriptor kernargs num_warps shared
  frame_and_footprint :
    SomeLaunchFails Launch.Exceeded FrameAndFootprint target words descriptor kernargs num_warps shared
  final_values : ∀ trees, (∀ query, Reduces (trees query)) →
    SomeLaunchFails Launch.Exceeded (HoldsTree trees) target words descriptor kernargs num_warps shared
  write_fits :
    SomeLaunchFails Launch.Exceeded WriteErrorsFit target words descriptor kernargs num_warps shared

namespace Exceeded

def variant (packed : Bool) : Variant :=
  Wrap.variant (if packed then .packed false false true else .general)

theorem legal (heads : Heads) (packed twos : Bool) :
    (dispatch 8 (grid heads.count packed) 0x1000 (launch heads.count packed twos).memory).Legal (abi packed) := by
  cases heads <;> cases packed <;> cases twos <;>
    refine ⟨fun axis => by cases axis <;> decide, fun axis => by cases axis <;> decide,
      ⟨rfl, by decide⟩, by decide, by decide, by decide, fun _ member => nomatch member⟩

theorem applies (heads : Heads) (packed twos : Bool) (firmware : Firmware) :
    Applies Launch.Exceeded (variant packed) (abi packed) firmware (kernargs packed)
      (launch heads.count packed twos) (start heads packed twos firmware) where
  selects := by cases heads <;> cases packed <;> cases twos <;> decide +kernel
  pre := {
    domain := ptxDomain_of_holds (by cases heads <;> cases packed <;> cases twos <;> decide +kernel)
    fit := by
      change (call heads.count packed).arguments.LengthsFit
      cases heads <;> cases packed <;> decide
    passed := by
      unfold Launch.Passed
      cases heads <;> cases packed <;> cases twos <;> decide +kernel
    kernarg_aligned := by change 0x1000 % 8 = 0; decide
    addresses := by cases heads <;> cases packed <;> cases twos <;> decide
    offsets := by cases heads <;> cases packed <;> cases twos <;> decide +kernel
    separate := fun byte inside => by
      change 0x3ff00000000 ≤ byte ∧ byte < 0x3ff00000000 + 12 * heads.count at inside
      have few : heads.count ≤ 2 := by cases heads <;> decide
      have room : (abi packed).kernargBytes ≤ 88 := by cases packed <;> decide
      refine ⟨fun h => ?_, fun h => ?_, fun pointer member h => ?_, fun h => ?_⟩
      · change 0x40000000000 ≤ byte ∧ _ at h; omega
      · change 0x50000000000 ≤ byte ∧ _ at h; omega
      · cases packed
        · cases member
        · cases member
          change 0x2000 ≤ byte ∧ byte < 0x2000 + 8 at h; omega
      · change 0x1000 ≤ byte ∧ byte < 0x1000 + _ at h; omega }
  limit := by
    refine ⟨?_, .inl (show 2 ^ 31 - 1 < 4294967808 by decide)⟩
    have safe : if packed then heads.count * (3 + 128) ≤ 2 ^ 31 else 1 * heads.count * 128 ≤ 2 ^ 31 := by
      cases heads <;> cases packed <;> decide
    cases heads <;> cases packed <;> cases twos <;> exact safe
  global := by cases heads <;> cases packed <;> cases twos <;> rfl
  starts := by
    cases heads <;> cases packed <;> cases twos <;> exact Lowering.Contract.starts_launchState 0 _ _ (legal _ _ _)

theorem apart_covers (address : Nat) (holds : apart address = true) (k : Nat) (small : k < 8) :
    ¬lastRow (address + k) = true := by
  simp only [apart, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at holds
  simp only [lastRow, decide_eq_true_eq]
  omega

theorem hides : Machine.Hides (fun op => apartOut op && apartDO op) (lastRow · = true) := by
  intro op both global entry member k small
  rw [Bool.and_eq_true] at both
  obtain ⟨out, dOut⟩ := both
  unfold apartOut at out
  unfold apartDO at dOut
  rw [global] at out dOut
  cases reads : op.reads with
  | nil => rw [reads] at member; cases member
  | cons first rest =>
    rw [reads] at member out dOut
    simp only [Bool.or_eq_true, Nat.ble_eq, Nat.blt_eq, List.all_eq_true, reduceCtorEq, beq_iff_eq, false_or] at out dOut
    refine apart_covers _ ?_ k small
    rcases out with high | out
    · exact dOut.resolve_left (by omega) entry member
    · exact out entry member

/-! ### Row 2 -/

def row : Launch.Row := ⟨0, 0, 2⟩

def value (twos : Bool) : ℚ := if twos then 2 else 1

theorem row_active (packed twos : Bool) : (launch 1 packed twos).Active row := by
  unfold Launch.Active; cases packed <;> cases twos <;> decide +kernel

theorem row_address (packed twos : Bool) : (launch 1 packed twos).deltaAddress row = wrapped + 8 := by
  cases packed <;> cases twos <;> decide +kernel

theorem row_elements (packed twos : Bool) (k : Fin 128) :
    F32.number? (bf16 (launch 1 packed twos).memory ((launch 1 packed twos).outAddress row + 2 * k)) =
      some (value twos) ∧
    F32.number? (bf16 (launch 1 packed twos).memory ((launch 1 packed twos).dOutAddress row + 2 * k)) =
      some (value twos) := by
  have number : F32.number? (if twos then 0x40000000 else 0x3f800000) = some (value twos) := by
    cases twos <;> decide +kernel
  have bits : ∀ k : Fin 128,
      bf16 (launch 1 packed twos).memory ((launch 1 packed twos).outAddress row + 2 * k) =
        (if twos then 0x40000000 else 0x3f800000) ∧
      bf16 (launch 1 packed twos).memory ((launch 1 packed twos).dOutAddress row + 2 * k) =
        (if twos then 0x40000000 else 0x3f800000) := by
    cases packed <;> cases twos <;> decide +kernel
  rw [(bits k).1, (bits k).2]
  exact ⟨number, number⟩

/-- The error bound of the declarations for entry 2 of a final memory. -/
def Close (packed twos : Bool) (global : Memory) : Prop :=
  ∀ p q : Fin 128 → ℚ,
    (∀ k : Fin 128, F32.number? (bf16 (launch 1 packed twos).memory
      ((launch 1 packed twos).outAddress row + 2 * k)) = some (p k)) →
    (∀ k : Fin 128, F32.number? (bf16 (launch 1 packed twos).memory
      ((launch 1 packed twos).dOutAddress row + 2 * k)) = some (q k)) →
    (∀ k, |p k| ≤ Spec.Numerics.sigmaRange ∧ |q k| ≤ Spec.Numerics.sigmaRange) →
    ∃ result, F32.number? (global.read ((launch 1 packed twos).deltaAddress row)) = some result ∧
      |result - ∑ k, p k * q k| ≤ (10 + 1 / 1000) / 2 ^ 24 * ∑ k, |p k * q k| + 1 / 2 ^ 142

/-- One entry is not close to both sums. -/
theorem not_both {packed : Bool} {ones twos : Memory}
    (same : ∀ byte, ¬lastRow byte = true → twos byte = ones byte)
    (first : Close packed false ones) (second : Close packed true twos) : False := by
  have small (twos : Bool) :
      |value twos| ≤ Spec.Numerics.sigmaRange ∧ |value twos| ≤ Spec.Numerics.sigmaRange := by
    cases twos <;> norm_num [value, Spec.Numerics.sigmaRange]
  obtain ⟨x, numberX, closeX⟩ := first (fun _ => value false) (fun _ => value false)
    (fun k => (row_elements packed false k).1) (fun k => (row_elements packed false k).2) fun _ => small false
  obtain ⟨y, numberY, closeY⟩ := second (fun _ => value true) (fun _ => value true)
    (fun k => (row_elements packed true k).1) (fun k => (row_elements packed true k).2) fun _ => small true
  have shown (k : Nat) (bound : k < 4) : twos (wrapped + 8 + k) = ones (wrapped + 8 + k) :=
    same _ fun inside => by
      have := of_decide_eq_true inside
      unfold wrapped at this; omega
  have read : twos.read (wrapped + 8) = ones.read (wrapped + 8) := by
    simp only [Memory.read, shown 3 (by omega), shown 2 (by omega), shown 1 (by omega),
      show twos (wrapped + 8) = ones (wrapped + 8) from shown 0 (by omega)]
  rw [row_address] at numberX numberY
  rw [read, numberX] at numberY
  cases numberY
  norm_num [value] at closeX closeY
  have := (abs_le.mp closeX).2
  have := (abs_le.mp closeY).1
  linarith

/-! ### The disproofs -/

theorem alone {packed : Bool} (g : (grid 1 packed).Group) : g = groupOf 1 packed 0 := by
  obtain ⟨x, y, z⟩ := g
  have : x.val < 1 := by cases packed <;> exact x.isLt
  have : y.val < 1 := y.isLt
  have : z.val < 1 := z.isLt
  refine Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
  · change x.val = 0; omega
  · change y.val = 0; omega
  · change z.val = 0; omega

/-- The argument words are all that a launch state has from the memory of the arguments. -/
theorem launchRegs_same {abi : Lowering.Abi} {firmware : Firmware} {L : Lowering.Dispatch} {kernarg : Memory}
    (words : abi.userWords { L with kernarg } firmware = abi.userWords L firmware) (rest : Nat → Word)
    (group : L.Group) (index : Nat) :
    Lowering.Contract.launchRegs abi firmware { L with kernarg } rest group index =
      Lowering.Contract.launchRegs abi firmware L rest group index := by
  unfold Lowering.Contract.launchRegs
  rw [words]
  rfl

theorem start_alike (packed : Bool) (firmware : Firmware) :
    Machine.Alike (lastRow · = true) (start .one packed false firmware) (start .one packed true firmware) := by
  have global (byte : Nat) (shown : ¬lastRow byte = true) :
      (launch 1 packed true).memory byte = (launch 1 packed false).memory byte := by
    simp only [launch, memory, shown, Bool.false_eq_true, ite_false]
  have words : (abi packed).userWords (packet 1 packed true) firmware =
      (abi packed).userWords (packet 1 packed false) firmware := by
    cases packed <;> cases firmware <;> decide +kernel
  have waves (group : (grid 1 packed).Group) (index : Fin (packet 1 packed false).waves) :
      (state 1 packed true firmware).wave group index = (state 1 packed false firmware).wave group index := by
    unfold state Lowering.Contract.launchState
    dsimp only
    rw [show Lowering.Contract.launchRegs (abi packed) firmware (packet 1 packed true) (fun _ => 0) group index =
      Lowering.Contract.launchRegs (abi packed) firmware (packet 1 packed false) (fun _ => 0) group index from
        launchRegs_same (L := packet 1 packed false) words _ group index]
  cases packed with
  | false => exact ⟨funext fun group => funext (waves group), rfl, global⟩
  | true => exact ⟨funext fun group => funext (waves group), rfl, global⟩

theorem part_fails {target : Target} {packed : Bool} {words descriptor : List Nat}
    {entries : List (Option (Instr × Nat))} (decoded : Decode.codeInMode target .standard words = .ok entries)
    (launchable : launchAbi descriptor 256 = .ok (abi packed))
    (evidence : ∀ firmware, Evidence packed (Decode.program entries) firmware) :
    PartFails target words descriptor (kernargs packed) 8 256 := by
  have known : variant packed ∈ reachable := by cases packed <;> decide +kernel
  have standard : (abi packed).mode = .standard := by cases packed <;> rfl
  rw [← standard] at decoded
  have some {property : Property} (heads : Heads)
      (fails : ∀ firmware, ∃ twos, ¬property ⟨target, Decode.program entries, launch heads.count packed twos,
        (launch heads.count packed twos).access (abi packed).kernargBytes 256, grid heads.count packed,
        start heads packed twos firmware⟩) :
      SomeLaunchFails Launch.Exceeded property target words descriptor (kernargs packed) 8 256 := by
    match target with
    | .gfx942 =>
      exact ⟨variant packed, known, Wrap.config .gfx942, by decide, rfl, entries, abi packed, decoded,
        launchable, fun firmware =>
          have ⟨twos, fails⟩ := fails firmware
          ⟨launch heads.count packed twos, start heads packed twos firmware,
            applies heads packed twos firmware, fails⟩⟩
    | .gfx950 =>
      exact ⟨variant packed, known, Wrap.config .gfx950, by decide, rfl, entries, abi packed, decoded,
        launchable, fun firmware =>
          have ⟨twos, fails⟩ := fails firmware
          ⟨launch heads.count packed twos, start heads packed twos firmware,
            applies heads packed twos firmware, fails⟩⟩
  have wrong (firmware : Firmware) {property : Property} (close : ∀ twos m,
      property ⟨target, Decode.program entries, launch 1 packed twos,
        (launch 1 packed twos).access (abi packed).kernargBytes 256, grid 1 packed,
        start .one packed twos firmware⟩ →
      Machine.Reachable (Decode.program entries) (start .one packed twos firmware) m → m.Finished →
        Close packed twos m.global) :
      ∃ twos, ¬property ⟨target, Decode.program entries, launch 1 packed twos,
        (launch 1 packed twos).access (abi packed).kernargBytes 256, grid 1 packed,
        start .one packed twos firmware⟩ := by
    by_contra both
    simp only [not_exists, not_not] at both
    obtain ⟨first, second, ends⟩ := (evidence firmware).misses
    obtain ⟨_, m, n, ran, ran', alike, done, -, -⟩ := Machine.crosses_run hides
      (start_alike packed firmware) (g := groupOf 1 packed 0) first second (by decide)
      fun i => Machine.crosses_both (ends i).1 (ends i).2
    refine not_both alike.global
      (close false m (both false) (Machine.schedule_expected _ _ _ _ _ _ ran).reachable
        fun g i => alone g ▸ beq_iff_eq.mp (done i))
      (close true n (both true) (Machine.schedule_expected _ _ _ _ _ _ ran').reachable
        fun g i => alike.wave ▸ alone g ▸ beq_iff_eq.mp (done i))
  have race (firmware : Firmware) : ∃ m,
      Machine.Reachable (Decode.program entries) (start .two packed false firmware) m ∧
      ∃ a ∈ (m.wave (groupOf 2 packed 1) 0).outstanding, ∃ b ∈ (m.wave (groupOf 2 packed 0) 0).outstanding,
        a.WritesAt .global (wrapped + 12) ∧ b.ReadsAt .global (wrapped + 12) ∧ a.isAtomic = false := by
    obtain ⟨first, second, acts, evaluated, loadsNext⟩ := (evidence firmware).race
    obtain ⟨_, m, _, ran, -, -, stores, others, global⟩ := Machine.crosses_run
      (hidden := fun _ => False) (check := Machine.unchecked) (fun _ _ _ _ _ _ _ => id)
      (start := start .two packed false firmware) (other := start .two packed false firmware)
      ⟨rfl, rfl, fun _ _ => rfl⟩ (g := groupOf 2 packed 1) (quiet := true) first second (by decide) evaluated
    replace global := global rfl
    have apart : groupOf 2 packed 0 ≠ groupOf 2 packed 1 := fun same =>
      absurd (congrArg (·.2.2.val) same) Nat.zero_ne_one
    unfold loads at loadsNext
    split at loadsNext
    · cases loadsNext
    rename_i w writes turned
    obtain ⟨n, runs, moved⟩ := Machine.run_moves (m := m) (g := groupOf 2 packed 0) (i := 0) (by
      rw [(others _ apart).1, (others _ apart).2, global]; exact turned)
    have reachable : Machine.Reachable (Decode.program entries) (start .two packed false firmware) n :=
      (Machine.schedule_expected _ _ _ _ _ _ (by rw [Machine.run_append, ran, Option.bind_some]; exact runs)).reachable
    have one : (n.wave (groupOf 2 packed 1) 0).outstanding = (m.wave (groupOf 2 packed 1) 0).outstanding := by
      rw [moved.wave, Function.update_of_ne apart.symm]
    have zero : n.wave (groupOf 2 packed 0) 0 = w := by simp only [moved.wave, Function.update_self]
    have both := stores 0
    simp only [covers, stored, loaded, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, List.all_eq_true,
      List.mem_map, List.mem_filter, decide_eq_true_eq, Nat.ble_eq, Nat.blt_eq, Bool.not_eq_true', bne_iff_ne, ne_eq,
      Fin.val_zero, not_true_eq_false, false_or] at both loadsNext
    obtain ⟨⟨a, inA, _, ⟨x, inX, rfl⟩, storedAt⟩, plain⟩ := both
    obtain ⟨b, inB, _, ⟨y, ⟨inY, space⟩, rfl⟩, loadedAt⟩ := loadsNext
    exact ⟨n, reachable, a, one ▸ inA, b, zero.symm ▸ inB, ⟨x, inX, storedAt⟩, ⟨y, inY, space, loadedAt⟩, plain a inA⟩
  exact {
    drf_holds := some .two fun firmware => ⟨false, fun free => by
      obtain ⟨m, reachable, a, inA, b, inB, writes, reads, plain⟩ := race firmware
      have benign := (free m reachable).1 (groupOf 2 packed 1) 0 (groupOf 2 packed 0) 0
        (fun same => absurd (congrArg (·.1.2.2.val) same) Nat.one_ne_zero) a inA b inB .global _
        (fun space => nomatch space) ⟨writes, .inl reads, fun both => by simp [plain] at both⟩
      exact nomatch benign.1⟩
    frame_and_footprint := some .two fun firmware => ⟨false, fun frame => by
      obtain ⟨m, reachable, -, -, b, inB, -, ⟨entry, inside, space, low, high⟩, -⟩ := race firmware
      have allowed := ((frame m reachable).2.1 (groupOf 2 packed 0) 0 b inB).1 entry inside
      rw [space] at allowed
      have readable := allowed.2 (wrapped + 12 - entry.2) (by omega)
      rw [Nat.add_sub_cancel' low] at readable
      rcases readable with inside | ⟨p, member, inside⟩ | ⟨t, _, inside | inside⟩
      · have : (abi packed).kernargBytes ≤ 88 := by cases packed <;> decide
        have := inside.2
        change 0x3ff00000000 + 12 < 0x1000 + _ at this
        omega
      · cases packed
        · cases member
        · cases member
          exact absurd inside.2 (by decide)
      · have := inside.1
        change 0x40000000000 + _ ≤ 0x3ff00000000 + 12 at this
        omega
      · have := inside.1
        change 0x50000000000 + _ ≤ 0x3ff00000000 + 12 at this
        omega⟩
    final_values := fun trees reduces => some .one fun firmware =>
      wrong firmware fun twos m holds reachable done p q left right small => by
        obtain ⟨result, number, close, -⟩ := Goal.fits_of_eq (holds m reachable done _ m.leaves_global row (row_active packed twos))
          ((launch 1 packed twos).entry_error le_rfl (reduces _) target row p q left right small)
        exact ⟨result, number, close⟩
    write_fits := some .one fun firmware =>
      wrong firmware fun twos m fits reachable done p q left right small => by
        obtain ⟨result, number, close, -⟩ :=
          fits m reachable done _ m.leaves_global row (row_active packed twos) p q left right small
        exact ⟨result, number, close⟩ }

end Exceeded

end AMDGPU.AITER.BwdPreprocess.Shared
