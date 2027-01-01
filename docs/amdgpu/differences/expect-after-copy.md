# 拷贝先完成、后执行 `expect_tx` 时的 `cp.async.mbarrier.arrive`

状态由 `python3 scripts/lint/differences.py` 显示。只涉及指令行 `cpAsyncArrive` 中不带 `.noinc` 的形式，两个架构相同。

请你审批的是一种 mbarrier 状态下的结果差异。程序若总是先 `expect_tx`、后完成拷贝，就不会出现这个状态。

## PTX 要求

不带 `.noinc` 的形式先把待到达数加 1，线程此前的拷贝完成后再到达一次。相位只在到达或拷贝完成时检查是否结束，`expect_tx` 只改字节计数（[MBar.lean](../../../lean/PtxSem/Semantics/MBar.lean)）。

拷贝可以先于 `expect_tx` 完成，字节计数此时为负。如果其余到达都已完成，随后的 `expect_tx` 把计数加回 0，相位什么都不缺，却没有结束。此时发出本指令，它的到达会结束这个相位。

## AMD 的实际行为

AMD 没有 mbarrier，用 LDS 中的一个字计到达次数。本指令对应一条 `s_waitcnt`，不改这个字。除上述状态外，PTX 的加 1 和到达相互抵消，两边的相位在每一步都相同。在上述状态下，PTX 的相位由本指令结束，AMD 的字不变。

| 命题 | 内容 |
| --- | --- |
| `AnnouncedRunExpected` | 对机器的任意执行和 PTX 允许的任意其他步骤成立，把上述状态单独列为一种情况（`PassesFull`） |
| `PlannedRunExpected` | 每个拷贝都先 `expect_tx`、后完成的程序中，这种情况不出现 |

两个命题在 [AnnouncedRunSpec.lean](../../../lean/AMDGPU/Lowering/Instr/AnnouncedRunSpec.lean)。

## 实测

`announced` 检查等待之后拷贝已完成，没有构造上述状态。
