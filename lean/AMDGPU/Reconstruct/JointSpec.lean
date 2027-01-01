import AMDGPU.Reconstruct.ChoicesSpec

/-! Expected statements for LDS cells to which several waves store one number.

PTX accepts two writes to shared memory that overlap if both have the same address, the same width and
the same value (`BenignSharedOverlap` in `Reconstruct/DlfDrf/Summary.lean`). `Pending.SameWord` asks for
the same. The bits of a NaN are open on AMDGPU, so the values are compared as numbers of a format that the
statement names (`Number.Same`), and two codes that are no NaN have to be equal. PTX also admits atomic and
morally strong accesses, which this rule does not cover.

The first two statements are programs that the rule admits. The others are programs that it has to reject. In
each a state with the conflict is reachable, and `CorrectWith` fails whatever is listed as shared or
joined and whatever is claimed of the final memory. -/

namespace AMDGPU.Plan

/-- Two waves store two different NaNs to one LDS word. After a barrier both load it and store it to global
memory. The stores race. Every execution is correct, both waves see one of the two words, and either word
is possible. -/
def JointWordExpected : Prop :=
  ∃ (program : Program) (access : Access) (start : Machine Unit 2),
    (∃ bound, start.CorrectWith program access (fun _ => False)
      (fun final => final.read 0 = final.read 4 ∧ F32.decode (final.read 0) = .nan) bound
      (fun _ byte number => byte < 4 ∧ number = .fp32)) ∧
    (∃ m, Machine.Reachable program start m ∧ m.Race) ∧
    ∀ value ∈ [(0x7fc00000 : Word), 0x7fc00001], ∃ m, Machine.Reachable program start m ∧ m.Finished ∧
      m.global.read 0 = value ∧ m.global.read 4 = value

/-- Two waves store codes of a format to one LDS cell of `width` bytes. The codes are different bytes, and
one number. The stores race, and every execution is correct. The widths are those of `DS_WRITE_B8`,
`DS_WRITE_B16`, `DS_WRITE_B32`, `DS_WRITE_B64` and `DS_WRITE_B128`. A byte has no NaN, so its codes are equal. -/
def JointCellExpected : Prop :=
  ∀ case ∈ [(1, Number.bits, (0x5a : BitVec 128), (0x5a : BitVec 128)), (2, .bf16, 0x7fc0, 0xff81),
      (2, .fp16, 0x7e00, 0xfc01), (4, .fp32, 0x7fc00000, 0xff800001), (4, .bf16, 0x3f807fc0, 0x3f80ff81),
      (8, .fp64, 0x7ff8000000000000, 0xfff8000000000001), (8, .fp32, 0x3f8000007fc00000, 0x3f800000ff800001),
      (16, .fp32, 0x3f8000007fc00000_400000007fc00001, 0x3f800000ffc00000_40000000ffc00002)],
    ∃ (program : Program) (access : Access) (start : Machine Unit 2) (final : Memory),
      (∃ bound, start.CorrectWith program access (fun _ => False) (· = final) bound
        (fun _ byte number => byte < case.1 ∧ number = case.2.1)) ∧
      ∃ m, Machine.Reachable program start m ∧ m.Race ∧
        ∃ a ∈ (m.wave () 0).outstanding, ∃ b ∈ (m.wave () 1).outstanding,
          a.access? 0 = some (0, case.2.2.1) ∧ b.access? 0 = some (0, case.2.2.2) ∧ a.width = case.1

/-- The format decides. Two NaNs of binary16 are two different finite numbers of bfloat16, and two NaNs of
binary32 are different bytes. -/
def FormatExpected : Prop :=
  Number.fp16.Same 2 0x7e00 0x7e01 ∧ ¬Number.bf16.Same 2 0x7e00 0x7e01 ∧ ¬Number.bits.Same 2 0x7e00 0x7e01 ∧
  Number.fp32.Same 4 0x7fc00000 0x7fc00001 ∧ ¬Number.bits.Same 4 0x7fc00000 0x7fc00001 ∧
  -- Zero with either sign, one NaN and one number, and one word of two that differs.
  ¬Number.bf16.Same 2 0 0x8000 ∧ ¬Number.fp64.Same 8 0 0x8000000000000000 ∧ ¬Number.bf16.Same 2 0x7fc0 0x7f80 ∧
  ¬Number.fp32.Same 8 0x7fc00000 0x17fc00000 ∧
  -- A number that is wider than the access.
  ¬Number.fp64.Same 4 0 0

/-- Waves `i` and `j` reach a state in which `first` and `second` are outstanding and conflict at an LDS
byte, and the launch is not correct for any list of shared and joined bytes. -/
def Rejected {waves : Nat} (program : Program) (access : Access) (start : Machine Unit waves) (i j : Fin waves)
    (first second : Pending → Prop) (byte : Nat) : Prop :=
  (∃ m, Machine.Reachable program start m ∧ ∃ a ∈ (m.wave () i).outstanding, ∃ b ∈ (m.wave () j).outstanding,
    first a ∧ second b ∧ a.Conflicts b .lds byte ∧ ∀ number, ¬a.SameWord b byte number) ∧
  ∀ shared outcome bound joined, ¬start.CorrectWith program access shared outcome bound joined

/-- The operation stores these words to LDS, in accesses of the width. -/
def StoresWords (width : Nat) (writes : List (Nat × Word)) (op : Pending) : Prop :=
  op.stores .lds = writes ∧ op.width = width

/-- Stores of different numbers to one word are rejected. The second pair is zero with either sign, which
compare equal but are different words. -/
def OtherNumberExpected : Prop :=
  ∀ pair ∈ [((1 : Word), (2 : Word)), (0, 0x80000000)],
    ∃ (program : Program) (access : Access) (start : Machine Unit 2),
      Rejected program access start 0 1 (StoresWords 4 [(0, pair.1)]) (StoresWords 4 [(0, pair.2)]) 0

/-- Half words that hold different numbers in every format. -/
def OtherHalfExpected : Prop :=
  ∃ (program : Program) (access : Access) (start : Machine Unit 2),
    Rejected program access start 0 1 (StoresWords 2 [(0, 1)]) (StoresWords 2 [(0, 2)]) 0

/-- Accesses of 8 bytes at addresses that are 4 bytes apart are rejected, though every word they have in
common gets the same value. -/
def ShiftedPairExpected : Prop :=
  ∃ (program : Program) (access : Access) (start : Machine Unit 2),
    Rejected program access start 0 1 (StoresWords 8 [(0, 0), (4, 0)]) (StoresWords 8 [(4, 0), (8, 0)]) 4

/-- An access of 4 bytes and one of 8 bytes that starts with it are rejected, though they agree there. -/
def OtherPairWidthExpected : Prop :=
  ∃ (program : Program) (access : Access) (start : Machine Unit 2),
    Rejected program access start 0 1 (StoresWords 4 [(0, 0)]) (StoresWords 8 [(0, 0), (4, 0)]) 0

/-- Stores of one word to two addresses that overlap are rejected. -/
def OtherAddressExpected : Prop :=
  ∃ (program : Program) (access : Access) (start : Machine Unit 2),
    Rejected program access start 0 1 (StoresWords 4 [(0, 0)]) (StoresWords 4 [(2, 0)]) 2

/-- A store of a word and a store of its lowest byte, with the same value there, are rejected. -/
def OtherWidthExpected : Prop :=
  ∃ (program : Program) (access : Access) (start : Machine Unit 2),
    Rejected program access start 0 1 (StoresWords 4 [(0, 0)]) (StoresWords 1 [(0, 0)]) 0

/-- Two waves store one word to one address, and a third wave loads it. The stores alone would be
admitted, and the load is rejected. -/
def ThirdReaderExpected : Prop :=
  ∃ (program : Program) (access : Access) (start : Machine Unit 3),
    Rejected program access start 0 2 (StoresWords 4 [(0, 0)]) (·.ReadsAt .lds 0) 0 ∧
    ∃ m, Machine.Reachable program start m ∧ ∃ a ∈ (m.wave () 0).outstanding,
      ∃ b ∈ (m.wave () 1).outstanding, a.Conflicts b .lds 0 ∧ a.SameWord b 0 .fp32

end AMDGPU.Plan
