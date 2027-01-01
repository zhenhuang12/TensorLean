import AMDGPU.AITER.BwdPreprocessDomain
import AMDGPU.AITER.BwdPreprocessParts
import AMDGPU.AITER.BwdPreprocessSplitWrap
import AMDGPU.AITER.BwdPreprocessUnread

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
  final_values : ∀ tree, Reduces tree →
    SomeLaunchFails Launch.Exceeded (HoldsTree tree) target words descriptor kernargs num_warps shared
  write_fits :
    SomeLaunchFails Launch.Exceeded WriteErrorsFit target words descriptor kernargs num_warps shared

namespace Exceeded

/-- `2^32` bytes before `Out`. -/
def wrapped : Nat := 0x3ff00000000

/-- `packed` gives a varlen batch of one sequence. -/
def call (heads : Nat) (packed : Bool) : Call where
  batch := 1
  heads := heads
  headDim := 128
  longest := 3
  packed := if packed then some (3, ⟨0x2000, 8⟩) else none
  out := ⟨0x40000000000, 4294967808⟩
  dOut := ⟨0x50000000000, 4294967808⟩
  delta := ⟨wrapped, 12 * heads⟩
  outStrides := ⟨0, 128, 2 ^ 30⟩
  dOutStrides := ⟨0, 128, 2 ^ 30⟩

/-- Whether a byte belongs to the rows of `Out` or `DO` at element index `2^31` for head 0. -/
def lastRow (byte : Nat) : Bool :=
  decide (0x40100000000 ≤ byte ∧ byte < 0x40100000100 ∨ 0x50100000000 ≤ byte ∧ byte < 0x50100000100)

/-- Ones or twos in those rows, the arguments at `0x1000` and the offsets 0 and 3 at `0x2000`. -/
def memory (heads : Nat) (packed twos : Bool) (kernargs : List (Nat × Nat)) : Memory := fun byte =>
  if lastRow byte then
    (if byte % 2 = 0 then (if twos then 0x00 else 0x80) else if twos then 0x40 else 0x3f)
  else if byte = 0x2004 then 3
  else if 0x1000 ≤ byte ∧ byte < 0x2000 then
    Sample.argumentByte ((Launch.fields ⟨call heads packed, 0x1000, fun _ => 0⟩).zip kernargs) (byte - 0x1000)
  else 0

def kernargs (packed : Bool) : List (Nat × Nat) :=
  if packed then Packed.Wrap.capturedKernargs else Source.capturedKernargs

def abi (packed : Bool) : Lowering.Abi :=
  if packed then Packed.Wrap.capturedAbi else Lowering.Contract.capturedAbi

def launch (heads : Nat) (packed twos : Bool) : Launch :=
  ⟨call heads packed, 0x1000, memory heads packed twos (kernargs packed)⟩

abbrev grid (heads : Nat) (packed : Bool) : Grid := (launch heads packed false).grid 64

/-- The number of heads of the two launches. -/
inductive Heads | one | two

abbrev Heads.count : Heads → Nat
  | one => 1
  | two => 2

abbrev packet (heads : Nat) (packed twos : Bool) : Lowering.Dispatch :=
  dispatch 8 (grid heads packed) 0x1000 (launch heads packed twos).memory

def state (heads : Nat) (packed twos : Bool) (firmware : Firmware) :
    Machine (packet heads packed twos).Group (packet heads packed twos).waves :=
  Lowering.Contract.launchState (abi packed) firmware (packet heads packed twos) 0
    (launch heads packed twos).memory fun _ => 0

/-- The launch state, by cases because the wave count of the dispatch only evaluates for a closed one. -/
def start (heads : Heads) (packed twos : Bool) (firmware : Firmware) :
    Machine (grid heads.count packed).Group 8 :=
  match heads, packed, twos with
  | .one, false, false => state 1 false false firmware
  | .one, false, true => state 1 false true firmware
  | .one, true, false => state 1 true false firmware
  | .one, true, true => state 1 true true firmware
  | .two, false, false => state 2 false false firmware
  | .two, false, true => state 2 false true firmware
  | .two, true, false => state 2 true false firmware
  | .two, true, true => state 2 true true firmware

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
      change (call heads.count packed).arguments.Fit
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

/-! ### Schedules -/

/-- What one wave does, as counts of instructions issued before each memory operation completes. `true`
stands for the vector memory queue. The last count issues instructions only. -/
abbrev Course := List (Nat × Bool) × Nat

variable {Group : Type}

def Course.agents (course : Course) (g : Group) (i : Fin 8) : List (Machine.Agent Group 8) :=
  (course.1.flatMap fun step => List.replicate step.1 (.issue g i) ++
    [if step.2 then .vm g i else .lgkm g i 0]) ++ List.replicate course.2 (.issue g i)

/-- Wave 0 has the three rows and takes `active` to the barrier, the others take `idle`. -/
def toBarrier (active idle : Course) (g : Group) : List (Machine.Agent Group 8) :=
  ((List.finRange 8).drop 1).flatMap (idle.agents g) ++ active.agents g 0 ++ [.barrier g]

def toEnd (active idle last : Course) (g : Group) : List (Machine.Agent Group 8) :=
  toBarrier active idle g ++ ((List.finRange 8).drop 1).flatMap (last.agents g) ++ last.agents g 0

/-! ### What is evaluated for a code object -/

/-- The workgroup of a head. -/
def groupOf (heads : Nat) (packed : Bool) (head : Fin heads) : (grid heads packed).Group :=
  (⟨0, by change 0 < (3 + 64 - 1) / 64; decide⟩, ⟨0, Nat.one_pos⟩, head)

/-- A property of the state after a schedule. -/
def after {Group : Type} [DecidableEq Group] (program : Program) (start : Machine Group 8)
    (schedule : List (Machine.Agent Group 8)) (holds : Machine Group 8 → Bool) : Bool :=
  match start.run? program schedule with
  | none => false
  | some m => holds m

theorem after_sound {Group : Type} [DecidableEq Group] {program : Program} {start : Machine Group 8}
    {schedule : List (Machine.Agent Group 8)} {holds : Machine Group 8 → Bool}
    (evaluated : after program start schedule holds = true) :
    ∃ m, start.run? program schedule = some m ∧ Machine.Reachable program start m ∧ holds m = true := by
  unfold after at evaluated
  split at evaluated
  · cases evaluated
  · rename_i m ran
    exact ⟨m, ran, (Machine.schedule_expected _ _ _ _ _ _ ran).reachable, evaluated⟩

/-- Every wave has ended. -/
def ended {packed : Bool} (m : Machine (grid 1 packed).Group 8) : Bool :=
  decide (∀ i, (m.wave (groupOf 1 packed 0) i).status = .done)

/-- The 8 bytes from an address on are apart from the rows at index `2^31`. -/
def apart (address : Nat) : Bool :=
  (address + 8).ble 0x40100000000 || ((0x40100000100).ble address &&
    ((address + 8).ble 0x50100000000 || (0x50100000100).ble address))

theorem apart_covers (address : Nat) (holds : apart address = true) (k : Nat) (small : k < 8) :
    ¬lastRow (address + k) = true := by
  simp only [apart, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at holds
  simp only [lastRow, decide_eq_true_eq]
  omega

/-- The schedule completes no load from those rows, and all waves end. -/
def endsApart {packed : Bool} (program : Program) (start : Machine (grid 1 packed).Group 8)
    (schedule : List (Machine.Agent (grid 1 packed).Group 8)) : Bool :=
  match start.runApart? program apart schedule with
  | none => false
  | some m => ended m

/-- Whether a wave has an operation outstanding that covers a global byte. -/
def covers (entries : Pending → List Nat) (w : Wave) (byte : Nat) : Bool :=
  w.outstanding.any fun op => (entries op).any fun low => low.ble byte && byte.blt (low + op.size)

def stored (op : Pending) : List Nat := (op.written .global).map Prod.fst
def loaded (op : Pending) : List Nat := (op.reads.filter fun entry => entry.1 = .global).map Prod.snd

/-- Head 1 stores its first entry while head 0 loads from there. -/
def meet {packed : Bool} (m : Machine (grid 2 packed).Group 8) : Bool :=
  covers stored (m.wave (groupOf 2 packed 1) 0) (wrapped + 12) &&
    (covers loaded (m.wave (groupOf 2 packed 0) 0) (wrapped + 12) &&
    ((m.wave (groupOf 2 packed 1) 0).outstanding.all fun op => !op.isAtomic))

/-- The schedules of a code object for one firmware, and their evaluations. -/
structure Evidence (packed : Bool) (program : Program) (firmware : Firmware) : Prop where
  misses : ∃ active idle last : Course, endsApart program (start .one packed false firmware)
    (toEnd active idle last (groupOf 1 packed 0)) = true
  race : ∃ active idle stores loads : Course,
    after program (start .two packed false firmware) (toBarrier active idle (groupOf 2 packed 1) ++
      stores.agents (groupOf 2 packed 1) 0 ++ loads.agents (groupOf 2 packed 0) 0) meet = true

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

theorem start_agrees (packed : Bool) (firmware : Firmware) :
    Machine.Agree (lastRow · = true) (start .one packed false firmware) (start .one packed true firmware) := by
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
    obtain ⟨active, idle, last, ends⟩ := (evidence firmware).misses
    unfold endsApart at ends
    split at ends
    · cases ends
    rename_i m ran
    obtain ⟨n, ran', agree⟩ := (start_agrees packed firmware).run apart_covers ran
    have finished : m.Finished := fun g i => alone g ▸ of_decide_eq_true ends i
    exact not_both agree.global
      (close false m (both false) (Machine.schedule_expected _ _ _ _ _ _
        (Machine.run?_of_runApart? ran)).reachable finished)
      (close true n (both true) (Machine.schedule_expected _ _ _ _ _ _ ran').reachable
        fun g i => agree.wave ▸ finished g i)
  have race (firmware : Firmware) : ∃ m,
      Machine.Reachable (Decode.program entries) (start .two packed false firmware) m ∧
      ∃ a ∈ (m.wave (groupOf 2 packed 1) 0).outstanding, ∃ b ∈ (m.wave (groupOf 2 packed 0) 0).outstanding,
        a.WritesAt .global (wrapped + 12) ∧ b.ReadsAt .global (wrapped + 12) ∧ a.isAtomic = false := by
    obtain ⟨_, _, _, _, evaluated⟩ := (evidence firmware).race
    obtain ⟨m, -, reachable, both⟩ := after_sound evaluated
    simp only [meet, covers, stored, loaded, Bool.and_eq_true, List.any_eq_true, List.all_eq_true, List.mem_map,
      List.mem_filter, decide_eq_true_eq, Nat.ble_eq, Nat.blt_eq, Bool.not_eq_true'] at both
    obtain ⟨⟨a, inA, _, ⟨x, inX, rfl⟩, storedAt⟩, ⟨b, inB, _, ⟨y, ⟨inY, space⟩, rfl⟩, loadedAt⟩, plain⟩ := both
    exact ⟨m, reachable, a, inA, b, inB, ⟨x, inX, storedAt⟩, ⟨y, inY, space, loadedAt⟩, plain a inA⟩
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
    final_values := fun tree reduces => some .one fun firmware =>
      wrong firmware fun twos m holds reachable done p q left right small => by
        obtain ⟨result, number, close, -⟩ := Goal.fits_of_eq (holds m reachable done row (row_active packed twos))
          ((launch 1 packed twos).entry_error le_rfl reduces target row p q left right small)
        exact ⟨result, number, close⟩
    write_fits := some .one fun firmware =>
      wrong firmware fun twos m fits reachable done p q left right small => by
        obtain ⟨result, number, close, -⟩ :=
          fits m reachable done row (row_active packed twos) p q left right small
        exact ⟨result, number, close⟩ }

end Exceeded

end AMDGPU.AITER.BwdPreprocess.Shared
