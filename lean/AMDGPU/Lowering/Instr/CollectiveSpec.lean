import AMDGPU.Lowering.Instr.Sequence

/-!
Expected behaviour of the PTX warp operations on one wave: predicate `and`, `vote`, `ballot`, exchange
by `xor` of the lane number, and reduction over a row of 16 lanes. The members of an operation are
the active lanes. A predicate is one bit per lane in an SGPR pair.
-/

namespace AMDGPU.Lowering.Rows

def execMask : SSrc64 := .reg execReg

def allLanes : SSrc64 := .lit (BitVec.allOnes 64)

/-- `and.pred`, for every lane at once. -/
def PredAndExpected : Prop :=
  ∀ (dst : Nat) (a b : SSrc64) (r : Regs), ∃ r', Run [.sand64 dst a b] r r' ∧
    (∀ lane : Fin 64, (r'.pair dst).getLsbD lane =
      ((r.ssrc64 a).getLsbD lane && (r.ssrc64 b).getLsbD lane)) ∧
    Keeps r r' [] [dst, dst + 1]

/-- `vote.ballot` over a wave has 64 bits. A lane that does not take part gives 0. -/
def BallotExpected : Prop :=
  ∀ (dst : Nat) (p : SSrc64) (r : Regs), ∃ r', Run [.sand64 dst p execMask] r r' ∧
    (∀ lane : Fin 64, (r'.pair dst).getLsbD lane =
      ((r.ssrc64 p).getLsbD lane && r.exec[lane])) ∧
    Keeps r r' [] [dst, dst + 1]

def voteAny (dst temp : Nat) (p : SSrc64) : List Instr :=
  [.sand64 temp p execMask, .scselect64 dst allLanes (.lit 0)]

/-- Compares both words of the ballot with `EXEC`. -/
def voteAll (dst temp : Nat) (p : SSrc64) : List Instr :=
  [.sand64 temp p execMask,
   .scmpEqU32 (.reg temp) (.reg execReg), .scselect64 dst allLanes (.lit 0),
   .scmpEqU32 (.reg (temp + 1)) (.reg (execReg + 1)), .scselect64 dst (.reg dst) (.lit 0)]

/-- All predicates hold, or none does. -/
def voteUni (dst temp : Nat) (p : SSrc64) : List Instr :=
  voteAll dst temp p ++ [.sand64 temp p execMask, .scselect64 dst (.reg dst) allLanes]

/-- The register pairs of a vote do not overlap each other, `EXEC` or the predicate. -/
def VoteRegs (dst temp : Nat) (p : SSrc64) : Prop :=
  dst + 1 < execReg ∧ temp + 1 < execReg ∧ (dst + 1 < temp ∨ temp + 1 < dst) ∧
    ∀ low : Nat, p = .reg low → (dst + 1 < low ∨ low + 1 < dst) ∧ (temp + 1 < low ∨ low + 1 < temp)

/-- Every lane of `dst` gets `result`. -/
def Votes (code : List Instr) (r : Regs) (dst temp : Nat) (result : Prop) : Prop :=
  ∃ r', Run code r r' ∧ (∀ lane : Fin 64, (r'.pair dst).getLsbD lane = true ↔ result) ∧
    Keeps r r' [] [dst, dst + 1, temp, temp + 1]

def VoteExpected : Prop :=
  ∀ (dst temp : Nat) (p : SSrc64) (r : Regs), VoteRegs dst temp p →
    let holds (lane : Fin 64) : Prop := (r.ssrc64 p).getLsbD lane = true
    let member (lane : Fin 64) : Prop := r.exec[lane] = true
    Votes (voteAny dst temp p) r dst temp (∃ lane, member lane ∧ holds lane) ∧
    Votes (voteAll dst temp p) r dst temp (∀ lane, member lane → holds lane) ∧
    Votes (voteUni dst temp p) r dst temp
      ((∀ lane, member lane → holds lane) ∨ ∀ lane, member lane → ¬holds lane)

/-- DPP selections that exchange lanes whose numbers differ by a fixed `xor`. -/
def exchange : List (Nat × Dpp) :=
  [(1, .quadPerm 1 0 3 2), (2, .quadPerm 2 3 0 1), (3, .quadPerm 3 2 1 0), (7, .rowHalfMirror),
    (8, .rowRor 8)]

/-- `shfl.bfly` by those distances: an active lane reads the register of its partner. A partner that is
not active gives 0. PTX leaves that case undefined. -/
def ButterflyExpected : Prop :=
  ∀ (dst src : Nat) (r : Regs), ∀ entry ∈ exchange,
    ∃ r', Run [.movDpp dst src entry.2] r r' ∧
      Writes r r' dst (fun lane =>
        let partner : Fin 64 := Fin.ofNat 64 (lane.val ^^^ entry.1)
        if r.exec[partner] then (r.vgpr src)[partner] else 0) ∧
      Keeps r r' [dst] [] ∧ r'.scc = r.scc

/-- One exchange, with the two wait states that DPP needs after a write of its source. -/
def reduceStage (op : VOp2) (reg temp : Nat) (select : Dpp) : List Instr :=
  [.nop 2, .movDpp temp reg select, .vop2 op reg (.vgpr reg) (.vgpr temp)]

def reduceRow (op : VOp2) (reg temp : Nat) : List Instr :=
  reduceStage op reg temp (.quadPerm 1 0 3 2) ++ reduceStage op reg temp (.quadPerm 2 3 0 1) ++
    reduceStage op reg temp .rowHalfMirror ++ reduceStage op reg temp (.rowRor 8)

/-- Lane `position` of the row that holds `lane`. -/
def rowLane (lane : Fin 64) (position : Fin 16) : Fin 64 :=
  ⟨lane.val / 16 * 16 + position.val, by omega⟩

/-- With all lanes active, each lane ends with the `add`, `and` or `or` of its row. `redux` of a wave
also has to combine the four rows. -/
def ReduceRowExpected : Prop :=
  ∀ (reg temp : Nat) (r : Regs), temp ≠ reg → (∀ lane : Fin 64, r.exec[lane] = true) →
    ∀ entry ∈ [(VOp2.addU32, (0 : Word)), (.or, 0), (.and, BitVec.allOnes 32)],
      ∃ r', Run (reduceRow entry.1 reg temp) r r' ∧
        (∀ lane : Fin 64, (r'.vgpr reg)[lane] =
          ((List.finRange 16).map fun position => (r.vgpr reg)[rowLane lane position]).foldr
            entry.1.eval entry.2) ∧
        Keeps r r' [reg, temp] [] ∧ r'.scc = r.scc

end AMDGPU.Lowering.Rows
