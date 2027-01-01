import AMDGPU.Symbolic.Replay.Code.AttnFwd950

/-! The two paths through the captured `attn_fwd` kernel of gfx950 when `EXEC` is full.

The kernel has two conditional branches. The first is taken by the workgroups of the first block of rows. The
second tests `EXEC & ~s[10:11]`, which the first one sets, so a run decides only the first one. -/

namespace AMDGPU.Footprint.AttnFwd950

open Symbolic Symbolic.Replay.AttnFwd950

set_option maxRecDepth 1000000
set_option exponentiation.threshold 5000

def known : List (SReg × Word) := [(126, 0xffffffff), (127, 0xffffffff)]

def start : SymPoint := { regs := .launch known, pc := 64 }

evaluate_def first := run code [] 5000 [true] start
evaluate_def later := run code [] 5000 [false] start

/-- The run of the workgroups that take the first branch, or of the others. -/
def path (taken : Bool) : SymPoint × List Event := if taken then first else later

theorem ran : ∀ taken, run code [] 5000 [taken] start = .ok (path taken) := by
  have a : run code [] 5000 [true] start = .ok first := by kernel_rfl
  have b : run code [] 5000 [false] start = .ok later := by kernel_rfl
  exact fun taken => match taken with | true => a | false => b

theorem finished : ∀ taken, (path taken).1.finished = true := by
  have a : first.1.finished = true := by kernel_rfl
  have b : later.1.finished = true := by kernel_rfl
  exact fun taken => match taken with | true => a | false => b

abbrev graph (taken : Bool) : Graph := (path taken).1.regs.graph
abbrev events (taken : Bool) : List Event := (path taken).2

end AMDGPU.Footprint.AttnFwd950
