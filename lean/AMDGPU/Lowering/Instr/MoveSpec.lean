import AMDGPU.Lowering.Instr.Sequence

/-!
Expected behaviour of the PTX register moves on AMDGPU: `mov`, `selp`, `pack`, `unpack`, `brev`,
`cvta.param`, `cvta.to.global` and `cvta.to.shared`. A thread is a lane. A value of 64 or 128 bits
takes consecutive VGPRs, the low word first. A 16-bit value is the low half of a VGPR whose high half
is unspecified. A predicate is one bit of an SGPR pair.
-/

namespace AMDGPU.Lowering.Rows

/-- One `v_mov_b32` per word. -/
def movWords (dst : Nat) : List VSrc → List Instr
  | [] => []
  | src :: rest => .vop1 .mov dst src :: movWords (dst + 1) rest

/-- No word is overwritten before it is copied. -/
def CopySafe (dst : Nat) (words : List VSrc) : Prop :=
  ∀ (position : Nat) (index : Nat), words[position]? = some (.vgpr index) →
    index < dst ∨ dst + position ≤ index

/-- `mov` of a register, symbol address or constant of any width up to 128 bits. -/
def MovExpected : Prop :=
  ∀ (dst : Nat) (words : List VSrc) (r : Regs), CopySafe dst words →
    ∃ r', Run (movWords dst words) r r' ∧
      (∀ (position : Nat) (src : VSrc), words[position]? = some src →
        Writes r r' (dst + position) fun lane => r.vsrc lane src) ∧
      Keeps r r' ((List.range words.length).map (dst + ·)) [] ∧ r'.scc = r.scc

/-- `mov.pred`, for every lane at once. -/
def MovPredExpected : Prop :=
  ∀ (dst : Nat) (src : SSrc64) (r : Regs), ∃ r', Run [.smov64 dst src] r r' ∧
    r'.pair dst = r.ssrc64 src ∧ Keeps r r' [] [dst, dst + 1] ∧ r'.scc = r.scc

/-- `selp` of one word: `a` where the lane's predicate holds, else `b`. -/
def SelpExpected : Prop :=
  ∀ (dst : Nat) (a b : VSrc) (mask : Nat) (r : Regs),
    ∃ r', Run [.vcndmask dst b a mask] r r' ∧
      Writes r r' dst (fun lane =>
        if (r.pair mask).getLsbD lane then r.vsrc lane a else r.vsrc lane b) ∧
      Keeps r r' [dst] [] ∧ r'.scc = r.scc

/-- `selp` of two words. -/
def SelpWideExpected : Prop :=
  ∀ (dst : Nat) (aLow aHigh bLow bHigh : VSrc) (mask : Nat) (r : Regs),
    aHigh ≠ .vgpr dst → bHigh ≠ .vgpr dst →
    ∃ r', Run [.vcndmask dst bLow aLow mask, .vcndmask (dst + 1) bHigh aHigh mask] r r' ∧
      Writes r r' dst (fun lane =>
        if (r.pair mask).getLsbD lane then r.vsrc lane aLow else r.vsrc lane bLow) ∧
      Writes r r' (dst + 1) (fun lane =>
        if (r.pair mask).getLsbD lane then r.vsrc lane aHigh else r.vsrc lane bHigh) ∧
      Keeps r r' [dst, dst + 1] [] ∧ r'.scc = r.scc

/-- `brev.b32`: bit `i` of the result is bit `31 - i`. -/
def BrevExpected : Prop :=
  ∀ (dst : Nat) (a : VSrc) (r : Regs), ∃ (r' : Regs) (value : Fin 64 → Word),
    Run [.vop1 .bfrev dst a] r r' ∧ Writes r r' dst value ∧
      (∀ (lane : Fin 64) (i : Nat), i < 32 →
        (value lane).getLsbD i = (r.vsrc lane a).getLsbD (31 - i)) ∧
      Keeps r r' [dst] [] ∧ r'.scc = r.scc

/-- The sequence for `brev.b64`. The result's low word waits in `temp`, so the sources may be the
destination registers in either order. -/
def brevWide (dst temp : Nat) (low high : VSrc) : List Instr :=
  [.vop1 .bfrev temp high, .vop1 .bfrev (dst + 1) low, .vop1 .mov dst (.vgpr temp)]

/-- `brev.b64`: bit `i` of the result is bit `63 - i`. Only the temporary has to be a separate
register, so `brev.b64 %rd1, %rd1` is `low = v[dst]` and `high = v[dst + 1]`. -/
def BrevWideExpected : Prop :=
  ∀ (dst temp : Nat) (low high : VSrc) (r : Regs),
    temp ≠ dst → temp ≠ dst + 1 → low ≠ .vgpr temp →
    ∃ (r' : Regs) (value : Fin 64 → BitVec 64),
      Run (brevWide dst temp low high) r r' ∧
      Writes r r' dst (fun lane => (value lane).extractLsb' 0 32) ∧
      Writes r r' (dst + 1) (fun lane => (value lane).extractLsb' 32 32) ∧
      (∀ (lane : Fin 64) (i : Nat), i < 64 →
        (value lane).getLsbD i = (r.vsrc lane high ++ r.vsrc lane low).getLsbD (63 - i)) ∧
      Keeps r r' [dst, dst + 1, temp] [] ∧ r'.scc = r.scc

/-- The sequence for `mov.b32 dst, {low, high}` from two halves. -/
def packHalves (dst temp : Nat) (low high : VSrc) : List Instr :=
  [.vop2 .lshlrev temp (.scalar (.lit 16)) high,
   .vop2 .and dst (.scalar (.lit 0xffff)) low,
   .vop2 .or dst (.vgpr dst) (.vgpr temp)]

/-- `pack.b32`: only the low halves of the sources matter. Wider packs are `MovExpected`. -/
def PackExpected : Prop :=
  ∀ (dst temp : Nat) (low high : VSrc) (r : Regs), temp ≠ dst → low ≠ .vgpr temp →
    ∃ r', Run (packHalves dst temp low high) r r' ∧
      Writes r r' dst (fun lane =>
        (r.vsrc lane high).extractLsb' 0 16 ++ (r.vsrc lane low).extractLsb' 0 16) ∧
      Keeps r r' [dst, temp] [] ∧ r'.scc = r.scc

/-- `unpack.b32`: each half, extended with zeros. Wider unpacks are `MovExpected`. -/
def UnpackExpected : Prop :=
  ∀ (low high : Nat) (src : VSrc) (r : Regs), low ≠ high → src ≠ .vgpr low →
    ∃ r', Run [.vop2 .and low (.scalar (.lit 0xffff)) src,
        .vop2 .lshrrev high (.scalar (.lit 16)) src] r r' ∧
      Writes r r' low (fun lane => ((r.vsrc lane src).extractLsb' 0 16).setWidth 32) ∧
      Writes r r' high (fun lane => ((r.vsrc lane src).extractLsb' 16 16).setWidth 32) ∧
      Keeps r r' [low, high] [] ∧ r'.scc = r.scc

/-- `cvta.to.shared`: the LDS aperture is 4 GiB at a multiple of 4 GiB. For a flat address inside it,
the 64-bit result is the distance from the base, whose high word is 0. Outside it PTX leaves the result
undefined, and the sequence still writes only the two destination words. -/
def CvtaToSharedExpected : Prop :=
  ∀ (dst : Nat) (low high : VSrc) (aperture : Word) (r : Regs),
    ∃ (r' : Regs) (value : Fin 64 → BitVec 64),
      Run [.vop1 .mov dst low, .vop1 .mov (dst + 1) (.scalar (.lit 0))] r r' ∧
      Writes r r' dst (fun lane => (value lane).extractLsb' 0 32) ∧
      Writes r r' (dst + 1) (fun lane => (value lane).extractLsb' 32 32) ∧
      (∀ lane : Fin 64,
        let address := (r.vsrc lane high ++ r.vsrc lane low).toNat
        let base := (aperture ++ (0 : Word)).toNat
        base ≤ address → address < base + 2 ^ 32 → (value lane).toNat = address - base) ∧
      Keeps r r' [dst, dst + 1] [] ∧ r'.scc = r.scc

end AMDGPU.Lowering.Rows
