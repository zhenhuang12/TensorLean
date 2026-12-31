import AMDGPU.Target

/- The input to this check is extracted from the ELF symbols, kernel descriptor
and AMDHSA metadata. Offsets and sizes are in bytes. -/
namespace AMDGPU.Launch

structure Arg where
  offset : Nat
  size : Nat

def checkArgs (limit : Nat) : Nat → List Arg → Bool
  | _, [] => true
  | low, a :: rest =>
    decide (low ≤ a.offset ∧ 0 < a.size ∧ a.offset + a.size ≤ limit) &&
    checkArgs limit (a.offset + a.size) rest

def Fits (low limit : Nat) (a : Arg) : Prop :=
  low ≤ a.offset ∧ 0 < a.size ∧ a.offset + a.size ≤ limit

def Before (a b : Arg) : Prop := a.offset + a.size ≤ b.offset

theorem checkArgs_sound (limit low : Nat) (args : List Arg)
    (h : checkArgs limit low args = true) :
    (∀ a ∈ args, Fits low limit a) ∧ args.Pairwise Before := by
  induction args generalizing low with
  | nil => simp
  | cons a rest ih =>
    simp only [checkArgs, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨bounds, ordered⟩ := ih _ h.2
    constructor
    · intro b member
      rcases List.mem_cons.mp member with rfl | mem
      · exact h.1
      · obtain ⟨lo, hi⟩ := bounds b mem
        exact ⟨Nat.le_trans h.1.1 (Nat.le_trans (Nat.le_add_right _ _) lo), hi⟩
    · exact List.pairwise_cons.mpr ⟨fun b mem => (bounds b mem).1, ordered⟩

def machine : Target → Nat
  | .gfx950 => 0x4f
  | .gfx942 => 0x4c

structure Descriptor where
  flags : Nat
  wave : Nat
  address : Nat
  entryOffset : Int
  entryPC : Nat
  codeBytes : Nat
  kernargBytes : Nat
  args : List Arg

def Accepts (t : Target) (d : Descriptor) : Prop :=
  d.flags % 256 = machine t ∧ d.wave = t.lanes ∧
  d.address % 64 = 0 ∧ (d.address : Int) + d.entryOffset = d.entryPC ∧
  d.entryPC % 256 = 0 ∧ 0 < d.codeBytes ∧ d.codeBytes % 4 = 0 ∧
  (∀ a ∈ d.args, Fits 0 d.kernargBytes a) ∧ d.args.Pairwise Before

def check (t : Target) (d : Descriptor) : Bool :=
  decide (d.flags % 256 = machine t ∧ d.wave = t.lanes ∧
    d.address % 64 = 0 ∧ (d.address : Int) + d.entryOffset = d.entryPC ∧
    d.entryPC % 256 = 0 ∧ 0 < d.codeBytes ∧ d.codeBytes % 4 = 0) &&
  checkArgs d.kernargBytes 0 d.args

theorem check_sound (t : Target) (d : Descriptor) (h : check t d = true) :
    Accepts t d := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨target, wave, align, entry, pc, size, words⟩, args⟩ := h
  exact ⟨target, wave, align, entry, pc, size, words, checkArgs_sound _ _ _ args⟩

end AMDGPU.Launch
