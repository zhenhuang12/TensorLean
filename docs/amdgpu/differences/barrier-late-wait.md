# 带线程数的 barrier 在等待者落后整个计数周期时的进展

状态由 `python3 scripts/lint/differences.py` 显示。只涉及指令行 `bar` 中带线程数的 `barrier.sync id, count`，两个架构相同。

请你审批的是进展命题的一个前提。不带线程数的形式没有这项差异，带线程数的形式的安全性也没有这个前提。

## PTX 要求

一轮凑够 `count` 个线程后结束，等待它的 warp 在公平执行中一定会继续，与其他 warp 此后又完成多少轮无关。

## AMD 的实际行为

AMD 没有带编号的 barrier。这里用 LDS 中的一个 32 位字计到达次数，按周期 `2^m * (count / 32)` 回绕。等待的 wave 反复读取该字，发现它离开本轮的取值范围就继续。

本轮结束后，如果其他 warp 又到达至少 `2^m * (count / 32) - count / 32` 次，而该 wave 在此期间一直没有读到这个字，那么它再次读取时，计数又回到本轮的取值，wave 会继续等待。命题因此要求：本轮结束后，仍在等待的 wave 不落后一个周期。

- 周期不超过 `2^32`。取允许的最大 `m`，周期大于 `2^31`，需要在两次读取之间有超过 `2^31 - 32` 次到达才会出现。
- 只有 `count` 小于 CTA 的线程数时，其他 warp 才能在缺少该 warp 的情况下继续完成新的轮次。
- 一次执行的到达总数少于一个周期时，这个前提自动成立。

改用 64 位计数只能推迟回绕，命题仍需同样形式的前提。

## 实测

`counted_rounds` 用周期 8 运行 4 个 wave、64 轮，gfx942 与 gfx950 均无失败。没有构造落后整个周期的用例。

## 命题

`CountRowExpected`，定义在 [CountRunSpec.lean](../../../lean/AMDGPU/Lowering/Instr/CountRunSpec.lean)。`CountRunEndsExpected` 给出满足全部前提并会结束的执行。
