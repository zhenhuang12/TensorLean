import AMDGPU.Symbolic.Meaning.Checked

/-!
Expected statements for `checkWords`, the one check of a compiled kernel without branches. A successful
check gives every fact of `Facts` for all launches with full waves. The programs below show faults that
a check has to notice: each is refused although it differs from an accepted one in a single instruction
or in the layout.
-/

namespace AMDGPU.Symbolic.Checked

def SoundExpected : Prop :=
  ∀ (target : AMDGPU.Target) (mode : Decode.Mode) (layout : Layout) (words : List Nat),
    checkWords target mode layout words = true →
    ∃ entries last events, Facts target mode layout words entries last events

/-- The code that loads preloaded arguments, which the check skips. -/
def skipped : List Nat := List.replicate 64 0xbf800000

/-- `v1 = 4 * v0`, `ds_write_b32 v1, v0`, `s_waitcnt lgkmcnt(0)`, `s_barrier`, `ds_read_b32 v2, v1`,
`s_waitcnt lgkmcnt(0)`, `s_endpgm`: every lane stores its number to a word of its own. -/
def exchange (shift wait barrier : Nat) : List Nat :=
  skipped ++ [0x24020000 + (128 + shift), 0xd81a0000, 0x00000001, wait, barrier, 0xd86c0000, 0x02000001,
    0xbf8cc07f, 0xbf810000]

def good : List Nat := exchange 2 0xbf8cc07f 0xbf8a0000

/-- Two waves with 128 words are accepted. -/
def Accepts : Prop := ∀ target, checkWords target .standard { waves := 2, bytes := 512 } good = true

def Refuses : Prop :=
  ∀ target,
    -- The store is not known to have landed at the barrier.
    checkWords target .standard { waves := 2, bytes := 512 } (exchange 2 0xbf800000 0xbf8a0000) = false ∧
    -- Without a barrier the read meets the stores of other lanes.
    checkWords target .standard { waves := 2, bytes := 512 } (exchange 2 0xbf8cc07f 0xbf800000) = false ∧
    -- Addresses that are not multiples of 4.
    checkWords target .standard { waves := 2, bytes := 512 } (exchange 1 0xbf8cc07f 0xbf8a0000) = false ∧
    -- Eight bytes apart, half of the lanes leave the allocation and words are missing.
    checkWords target .standard { waves := 2, bytes := 512 } (exchange 3 0xbf8cc07f 0xbf8a0000) = false ∧
    -- An allocation that is too small, and one with words that nobody stores.
    checkWords target .standard { waves := 2, bytes := 508 } good = false ∧
    checkWords target .standard { waves := 2, bytes := 516 } good = false ∧
    -- One wave stores only half of the words.
    checkWords target .standard { waves := 1, bytes := 512 } good = false ∧
    -- The lanes of a group do not store the same word.
    checkWords target .standard { waves := 2, bytes := 512, share := 2 } good = false ∧
    -- The program does not end.
    checkWords target .standard { waves := 2, bytes := 512 } (good.dropLast) = false

end AMDGPU.Symbolic.Checked
