import AMDGPU.AITER.BwdPreprocessEvents
import AMDGPU.Symbolic.MetaTheory.LoadedEntry

/-! Every wave of a launch reaches the main entry with the arguments in registers, on either firmware. -/

namespace AMDGPU.AITER.BwdPreprocess.Addresses

open Symbolic Symbolic.Checked
open AMDGPU.Lowering (Firmware)
open _root_.AMDGPU.AITER.BwdPreprocess.Shared (Launch)

namespace Shape

variable {s : Shape} {l : Launch}

/-- The ABI of a code object of this shape. -/
def abi (s : Shape) (kernargBytes shared : Nat) : Lowering.Abi where
  userSgprCount := 2 + s.preloaded
  preloadLength := s.preloaded
  kernargBytes
  kernargAlign := 8
  ldsBytes := shared
  mode := .standard

/-- What a wave has in its registers on any firmware. -/
structure Fresh (s : Shape) (l : Launch) (g : Ids) (wave : Nat) (regs : Regs) : Prop where
  kernarg : pair (regs.sgpr 0) (regs.sgpr 1) = l.kernarg
  ids : ∀ axis : Nat, axis < 3 → regs.sgpr (2 + s.preloaded + axis) = BitVec.ofNat 32 (g.get axis)
  items : ∀ lane : Fin 64, (regs.vgpr 0)[lane] = BitVec.ofNat 32 (64 * wave + lane)
  exec : ∀ entry ∈ fullExec, regs.sgpr entry.1 = entry.2

theorem append_halves (high low : Word) :
    (high ++ low).extractLsb' 0 32 = low ∧ (high ++ low).extractLsb' 32 32 = high := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro k inside <;>
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  · simp [inside]
  · simp [inside]

variable {kernargBytes shared num_warps : Nat} {grid : Grid} {firmware : Firmware}
  {start : Machine grid.Group num_warps}

theorem fresh_of (starts : Starts (s.abi kernargBytes shared) firmware l.kernarg start) (g : grid.Group)
    (i : Fin num_warps) : s.Fresh l ⟨g.1, g.2.1, g.2.2⟩ i (start.wave g i).regs := by
  have launch := starts.wave g i
  have ids := launch.group
  have inside (lane : Fin 64) : Lowering.Dispatch.workItem i lane <
      (dispatch num_warps grid l.kernarg start.global).groupSize.size := by
    change 64 * i.val + lane.val < 64 * num_warps * 1 * 1
    omega
  exact {
    kernarg := by
      have user (k : Nat) (word : Word) (found : (Lowering.halves (BitVec.ofNat 64 l.kernarg.toNat))[k]? = some word) :
          (start.wave g i).regs.sgpr k = word := by
        refine launch.user k word ?_
        have pointer : (s.abi kernargBytes shared).pointerWords
            (dispatch num_warps grid l.kernarg start.global) = Lowering.halves (BitVec.ofNat 64 l.kernarg.toNat) := by
          simp [Lowering.Abi.pointerWords, abi, dispatch]
        cases firmware
        · simpa only [Lowering.Abi.userWords, pointer] using found
        · simp only [Lowering.Abi.userWords, pointer]
          rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp found).1]
          exact found
      rw [user 0 _ rfl, user 1 _ rfl, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      apply BitVec.eq_of_toNat_eq
      rw [pair_toNat, BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow,
        Nat.shiftRight_eq_div_pow]
      have := l.kernarg.isLt
      omega
    ids := fun axis small => by
      interval_cases axis
      · exact ids 0 _ rfl
      · exact ids 1 _ rfl
      · exact ids 2 _ rfl
    items := fun lane => by
      rw [launch.item lane (inside lane)]
      change (s.abi kernargBytes shared).workItemWord ((64 * i.val + lane.val) % (64 * num_warps))
        ((64 * i.val + lane.val) / (64 * num_warps) % 1)
        ((64 * i.val + lane.val) / (64 * num_warps * 1)) = _
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_one, Nat.mul_one, Nat.div_eq_of_lt (by omega)]
      simp [Lowering.Abi.workItemWord, abi]
    exec := by
      have all : (start.wave g i).regs.pair execReg = BitVec.allOnes 64 := by
        apply BitVec.eq_of_getLsbD_eq
        intro k small
        have lane := launch.exec ⟨k, small⟩
        rw [decide_eq_true (inside ⟨k, small⟩)] at lane
        simp only [Regs.exec, Fin.getElem_fin, Vector.getElem_ofFn] at lane
        rw [BitVec.getLsbD_allOnes, decide_eq_true small]
        exact lane
      intro entry listed
      simp only [fullExec, List.mem_cons, List.not_mem_nil, or_false] at listed
      rcases listed with rfl | rfl
      · exact (append_halves _ _).1.symm.trans (congrArg (BitVec.extractLsb' 0 32) all)
      · exact (append_halves _ _).2.symm.trans (congrArg (BitVec.extractLsb' 32 32) all) }

theorem Fresh.atEntry {g : Ids} {wave : Nat} {regs : Regs} (fresh : s.Fresh l g wave regs)
    (seen : Seen s l g) (arguments : ∀ k < s.preloaded, regs.sgpr (2 + k) = dword l k) {env : Env}
    (same : env.regs = regs) (global : env.global = l.memory) : s.AtEntry l g env wave := by
  subst same
  refine ⟨fresh.kernarg, arguments, fresh.ids, fresh.items, global, seen.batch, fun varlen => ?_⟩
  obtain ⟨packed, isPacked, address, small, holds⟩ := seen.offsets varlen
  have := seen.describes.batch
  omega

theorem fresh_wave (starts : Starts (s.abi kernargBytes shared) firmware l.kernarg start) (g : grid.Group)
    (i : Fin num_warps) : start.wave g i =
      { regs := (start.wave g i).regs, pc := (s.abi kernargBytes shared).firstPc 0 firmware } := by
  obtain ⟨pc, status, vm, lgkm, flat⟩ := (starts.wave g i).fresh
  cases h : start.wave g i
  rw [h] at pc status vm lgkm flat
  cases status; cases vm; cases lgkm; cases flat; cases pc
  rfl

theorem preloaded_words (starts : Starts (s.abi kernargBytes shared) .preloading l.kernarg start)
    (global : start.global = l.memory) (g : grid.Group) (i : Fin num_warps) (k : Nat) (small : k < s.preloaded) :
    (start.wave g i).regs.sgpr (2 + k) = dword l k := by
  refine (starts.wave g i).user (2 + k) _ ?_
  have pointer : (s.abi kernargBytes shared).pointerWords
      (dispatch num_warps grid l.kernarg start.global) = Lowering.halves (BitVec.ofNat 64 l.kernarg.toNat) := by
    simp [Lowering.Abi.pointerWords, abi, dispatch]
  simp only [Lowering.Abi.userWords, pointer]
  rw [List.getElem?_append_right (by simp [Lowering.halves])]
  simp only [Lowering.Abi.preloadWords, Lowering.halves, List.length_cons, List.length_nil, List.getElem?_map]
  rw [show 2 + k - (0 + 1 + 1) = k by omega, List.getElem?_range (by exact small)]
  simp only [Option.map_some, Memory.read, dispatch, abi, dword, ← global]
  simp [Nat.add_assoc]

/-- Where the main code starts, with the registers of every wave. -/
structure Prepared (s : Shape) (l : Launch) {grid : Grid} {num_warps : Nat} (start : Machine grid.Group num_warps)
    (launch : Symbolic.Launch grid.Group num_warps) : Prop where
  global : launch.global = start.global
  lds : launch.lds = start.lds
  entry : ∀ (g : grid.Group) (i : Fin num_warps) (env : Env), env.regs = launch.regs g i →
    env.global = l.memory → s.AtEntry l ⟨g.1, g.2.1, g.2.2⟩ env i

/-- **Entry.** Both firmwares bring every wave to the main code in the same state. -/
theorem prepared {target : Target} {words : List Nat} {entries : List (Option (Instr × Nat))}
    {kernargs : List (Nat × Nat)}
    (decoded : Decode.codeInMode target .standard words = .ok entries) (preloads : 0 < s.preloaded)
    (ok : prologueOk target .standard words 64 s.preloaded kernargBytes = true) (pre : l.Pre kernargs kernargBytes)
    (seen : ∀ g : grid.Group, Seen s l ⟨g.1, g.2.1, g.2.2⟩) (global : start.global = l.memory)
    (starts : Starts (s.abi kernargBytes shared) firmware l.kernarg start) :
    ∃ launch, Prepared s l start launch ∧ ∀ (P : Plan grid.Group num_warps) (C : Cells grid.Group num_warps), P.globalStart = start.global →
      (∀ g, P.ldsAt g 0 = start.lds g) → (∀ g, ∀ byte, l.Readable kernargBytes byte →
        P.Free g 0 .global byte ∧ P.target g 0 .global byte = P.view g 0 .global byte) →
      EnteredWith P C (Decode.program entries) (l.access kernargBytes shared) start launch 64 fullExec
        (words.length + 1) := by
  have fresh := fresh_of starts
  have wave := fresh_wave starts
  cases firmware with
  | preloading =>
    refine ⟨⟨start.global, start.lds, fun g i => (start.wave g i).regs⟩, ⟨rfl, rfl, fun g i env same memory =>
      (fresh g i).atEntry (seen g) (preloaded_words starts global g i) same memory⟩, fun P _ _ _ _ =>
        preloaded_enters (fun g i => ?_) (fun g i => (fresh g i).exec) _⟩
    have pc : (s.abi kernargBytes shared).firstPc 0 .preloading = 64 := by
      unfold Lowering.Abi.firstPc
      exact if_neg (Nat.pos_iff_ne_zero.mp preloads)
    exact pc ▸ wave g i
  | plain =>
    unfold prologueOk at ok
    split at ok
    · cases ok
    rename_i last events found
    obtain ⟨entries', decoded', ran⟩ := prologue_some found
    rw [decoded] at decoded'
    cases decoded'
    have segment (g) (i) : Segment (l.access kernargBytes shared) l.kernarg.toNat kernargBytes
        (start.wave g i).regs :=
      ⟨congrArg BitVec.toNat (fresh g i).kernarg, by have := pre.kernarg_aligned; omega,
        fun byte small => .inl (by omega)⟩
    refine ⟨⟨start.global, start.lds, loadedRegs last start⟩, ⟨rfl, rfl, fun g i env same memory => ?_⟩,
      fun P _ first lds free => loaded_enters (Code.of_entries entries) ran ok wave segment
        (fun g i => (fresh g i).exec) first lds fun g byte small => free g _ (.inl (by omega))⟩
    have loads := loads_of ok (segment g i)
    refine Fresh.atEntry (regs := loadedRegs last start g i) ⟨?_, fun axis small => ?_, fun lane => ?_,
      fun entry listed => ?_⟩ (seen g) (fun k small => ?_) same memory
    · rw [loads.same 0 (by simp), loads.same 1 (by simp)]; exact (fresh g i).kernarg
    · rw [loads.same _ (by interval_cases axis <;> simp <;> omega)]; exact (fresh g i).ids axis small
    · rw [loads.items]; exact (fresh g i).items lane
    · have value := (fresh g i).exec entry listed
      simp only [fullExec, List.mem_cons, List.not_mem_nil, or_false] at listed
      rcases listed with rfl | rfl <;> exact (loads.same _ (by simp)).trans value
    · rw [loads.arguments k small, global]; rfl

end Shape

end AMDGPU.AITER.BwdPreprocess.Addresses
