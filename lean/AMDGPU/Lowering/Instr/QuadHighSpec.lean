import AMDGPU.Lowering.Instr.QuadSpec

/-!
`mul.hi` on registers of 128 bits. The product has 256 bits, one row for each word of `b`. A row adds the
product of `a` and the word to the words above the ones already finished.
-/

namespace AMDGPU.Lowering.Rows

/-- `a` times the lowest word of `b`. 13 words and three masks. -/
def quadHighFirst : List Step :=
  (List.range 4).map (fun k => .op2 .mulLoU32 (quadA k) (.src 4)) ++
    (List.range 4).map (fun k => .op2 .mulHiU32 (quadA k) (.src 4)) ++
    [.carry false (.tmp 1) (.tmp 4) none, .carry false (.tmp 2) (.tmp 5) (some (.tmp 0)),
      .carry false (.tmp 3) (.tmp 6) (some (.tmp 1)), .select (.lit 0) (.lit 1) (.tmp 2),
      .op2 .addU32 (.tmp 7) (.tmp 11)]

/-- Word `k` of the product shifted right by one word. -/
def quadHighFirstWord (k : Nat) : Arg := .tmp ([8, 9, 10, 12].getD k 0)

/-- `sum` plus `a` times a word of `b`. 18 words from `first` on and seven masks from `firstMask` on. -/
def quadHighRow (first firstMask : Nat) (sum : Nat → Arg) (b : Arg) : List Step :=
  let t (k : Nat) : Arg := .tmp (first + k)
  let m (k : Nat) : MaskArg := .tmp (firstMask + k)
  [ .op2 .mulLoU32 (quadA 0) b, .op2 .mulLoU32 (quadA 1) b, .op2 .mulLoU32 (quadA 2) b, .op2 .mulLoU32 (quadA 3) b,
    .op2 .mulHiU32 (quadA 0) b, .op2 .mulHiU32 (quadA 1) b, .op2 .mulHiU32 (quadA 2) b, .op2 .mulHiU32 (quadA 3) b,
    .carry false (t 0) (sum 0) none, .carry false (t 1) (sum 1) (some (m 0)),
    .carry false (t 2) (sum 2) (some (m 1)), .carry false (t 3) (sum 3) (some (m 2)),
    .carry false (t 9) (t 4) none, .carry false (t 10) (t 5) (some (m 4)), .carry false (t 11) (t 6) (some (m 5)),
    .select (.lit 0) (.lit 1) (m 3), .select (.lit 0) (.lit 1) (m 6), .op3 .add3 (t 7) (t 15) (t 16)]

def quadHighWord (first k : Nat) : Arg := .tmp (first + [12, 13, 14, 17].getD k 0)

/-- `a` less `b` where `sign` is negative. Eleven words and three masks. -/
def quadHighFix (first firstMask : Nat) (a b : Nat → Arg) (sign : Arg) : List Step :=
  let t (k : Nat) : Arg := .tmp (first + k)
  let m (k : Nat) : MaskArg := .tmp (firstMask + k)
  [ .op2 .ashrrev (.lit 31) sign, .op2 .and (t 0) (b 0), .op2 .and (t 0) (b 1), .op2 .and (t 0) (b 2),
    .op2 .and (t 0) (b 3), .carry true (a 0) (t 1) none, .carry true (a 1) (t 2) (some (m 0)),
    .carry true (a 2) (t 3) (some (m 1)), .select (.lit 0) (.lit 1) (m 2), .op2 .subU32 (a 3) (t 4),
    .op2 .subU32 (t 9) (t 8)]

def quadHighFixWord (first k : Nat) : Arg := .tmp (first + [5, 6, 7, 10].getD k 0)

def quadMulHi (signed : Bool) : Code :=
  let unsigned := quadHighFirst ++ quadHighRow 13 3 quadHighFirstWord (.src 5) ++
    quadHighRow 31 10 (quadHighWord 13) (.src 6) ++ quadHighRow 49 17 (quadHighWord 31) (.src 7)
  if signed then
    { steps := unsigned ++ quadHighFix 67 24 (quadHighWord 49) quadB (.src 3) ++
        quadHighFix 78 27 (quadHighFixWord 67) quadA (.src 7)
      words := (List.range 4).map (quadHighFixWord 78) }
  else { steps := unsigned, words := (List.range 4).map (quadHighWord 49) }

def QuadHighExpected : Prop :=
  ∀ signed : Bool, QuadBinary (quadMulHi signed) fun a b => readQuad signed a * readQuad signed b / 2 ^ 128

end AMDGPU.Lowering.Rows
