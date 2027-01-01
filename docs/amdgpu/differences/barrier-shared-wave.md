# 同一 wave 中的两个 warp 一起等待 barrier

状态由 `python3 scripts/lint/differences.py` 显示。只涉及指令行 `bar`，两个架构相同。

请你审批的是 513 至 1024 个线程的 CTA 中 barrier 的适用范围。不超过 512 个线程时没有这项差异。

## PTX 要求

PTX 的每个 warp 各自前进。一个 warp 在 `barrier.sync` 处等待时，同一 CTA 的其他 warp 都可以继续执行。

## AMD 的实际行为

一个 workgroup 至多 16 个 wave，即 1024 个 work-item（MI300 和 MI350 手册第 4.3 节）。17 至 32 个 warp 的 CTA 因此要把两个 warp 放进一个 wave，两者共用一个 PC。

| 程序 | 结论 |
| --- | --- |
| 至多 16 个 warp | 每个 warp 占一个 wave，与 PTX 相同 |
| 17 至 32 个 warp，同一 wave 的两个 warp 到达同一处 `barrier.sync` | wave 先后为两个 warp 到达，再等待一次。两次到达所在的轮次都结束后才离开，公平执行下一定离开，见 `SharedWaveExpected`。`NumberedRunEndsExpected` 给出 2 个 wave、4 个 warp 的实例 |
| 17 至 32 个 warp，一个 warp 等待时另一个须先继续执行 | 不适用。wave 停在等待处，另一个 warp 不能前进，程序可能不结束 |

最后一种情形例如：两个 warp 同在一个 wave，用线程数 64 的 `barrier.sync`，其中一个 warp 的同伴在别的 wave，而那个同伴先要等本 wave 的另一个 warp 写出数据。

安全性不受影响。在任何执行中，wave 都不会在到达的轮次结束前离开。

## 实测

`numbered_shared_wave` 由 2 个 wave 各承担 2 个 warp，在第 64 轮和第 40 轮后退出。gfx942 的结果见 [rows-gfx942.json](../evidence/shared/rows-gfx942.json)。gfx950 尚未运行。

## 命题

定义在 [NumberedRunSpec.lean](../../../lean/AMDGPU/Reconstruct/NumberedRunSpec.lean)，实例在 [NumberedRunEndsSpec.lean](../../../lean/AMDGPU/Reconstruct/NumberedRunEndsSpec.lean)。带线程数的形式见 [CountRunSpec.lean](../../../lean/AMDGPU/Lowering/Instr/CountRunSpec.lean) 的 `CountRowExpected`，它对每次到达单独成立，不要求 wave 中只有一个 warp。
