import AMDGPU.Reconstruct.ChoicesSpec

/-! Expected statements for LDS words to which several waves store one number.

PTX accepts two writes to shared memory that overlap if both have the same address, the same width and
the same value (`BenignSharedOverlap` in `Reconstruct/DlfDrf/Summary.lean`). `Pending.SameWord` asks for
the same and admits words and half words. The bits of a NaN are open on AMDGPU, so the values are compared as
numbers (`F32.SameNumber`), and two words that are no NaN have to be equal. Of half words
every bit has to agree. Atomic operations and stores of bytes are not covered.

The first statement is a program that the rule admits. The others are programs that it has to reject. In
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
      (fun _ byte => byte < 4)) ∧
    (∃ m, Machine.Reachable program start m ∧ m.Race) ∧
    ∀ value ∈ [(0x7fc00000 : Word), 0x7fc00001], ∃ m, Machine.Reachable program start m ∧ m.Finished ∧
      m.global.read 0 = value ∧ m.global.read 4 = value

/-- Waves `i` and `j` reach a state in which `first` and `second` are outstanding and conflict at an LDS
byte, and the launch is not correct for any list of shared and joined bytes. -/
def Rejected {waves : Nat} (program : Program) (access : Access) (start : Machine Unit waves) (i j : Fin waves)
    (first second : Pending → Prop) (byte : Nat) : Prop :=
  (∃ m, Machine.Reachable program start m ∧ ∃ a ∈ (m.wave () i).outstanding, ∃ b ∈ (m.wave () j).outstanding,
    first a ∧ second b ∧ a.Conflicts b .lds byte ∧ ¬a.SameWord b byte) ∧
  ∀ shared outcome bound joined, ¬start.CorrectWith program access shared outcome bound joined

/-- The operation stores these words to LDS, all of the same width. -/
def StoresWords (size : Nat) (writes : List (Nat × Word)) (op : Pending) : Prop :=
  op.stores .lds = writes ∧ op.size = size

/-- Stores of different numbers to one word are rejected. The second pair is zero with either sign, which
compare equal but are different words. -/
def OtherNumberExpected : Prop :=
  ∀ pair ∈ [((1 : Word), (2 : Word)), (0, 0x80000000)],
    ∃ (program : Program) (access : Access) (start : Machine Unit 2),
      Rejected program access start 0 1 (StoresWords 4 [(0, pair.1)]) (StoresWords 4 [(0, pair.2)]) 0

/-- Stores of one word to two addresses that overlap are rejected. -/
def OtherAddressExpected : Prop :=
  ∃ (program : Program) (access : Access) (start : Machine Unit 2),
    Rejected program access start 0 1 (StoresWords 4 [(0, 0)]) (StoresWords 4 [(2, 0)]) 2

/-- Stores of half words that differ in one bit are rejected, and so are two NaNs of bf16 with other bits. -/
def OtherHalfExpected : Prop :=
  ∀ pair ∈ [((1 : Word), (2 : Word)), (0x7fc0, 0x7fc1)],
    ∃ (program : Program) (access : Access) (start : Machine Unit 2),
      Rejected program access start 0 1 (StoresWords 2 [(0, pair.1)]) (StoresWords 2 [(0, pair.2)]) 0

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
      ∃ b ∈ (m.wave () 1).outstanding, a.Conflicts b .lds 0 ∧ a.SameWord b 0

end AMDGPU.Plan
