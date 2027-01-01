# 流水线按 wave 和计数器陈述

状态由 `python3 scripts/lint/differences.py` 显示。涉及 `lean` 行 `FwdPipe2D`、`MqaPipeModel` 和 `Mqa2LoopModel`，两个架构相同。

请你审批的是：三条流水线的命题用 AMD 的 wave 和计数器陈述，PTX 的线程动作表不逐项对应。

## PTX 要求

三个文件各描述一条 CTA 内的流水线。`FwdPipe2D` 有 384 个线程，另有 TMA 拷贝线程。`MqaPipeModel` 和 `Mqa2LoopModel` 各有 640 个线程。每个线程有一张动作表，动作是对 mbarrier、编号屏障、WGMMA 提交和拷贝完成标记的到达与等待。定理对任意循环次数证明六个调度条件、无死锁和终止。

mbarrier 的满计数把一个线程和拷贝的字节数加在一起，例如 16385 = 1 + 16384。拷贝由独立的线程完成，可以在发出它的线程继续执行之后才结束。

## AMD 的做法

两个目标没有 TMA、mbarrier 和 WGMMA，相应的动作表在 AMD 程序中不存在。AMD 的程序由 wave 组成，用 LDS 计数器同步。拷贝是 wave 自己的载入和存储，wave 等它们完成后才声明槽已满。

| PTX 对象 | AMD 对应 |
| --- | --- |
| `QFull`、`KFull`、`VFull`、`VtFull` 的一个阶段 | 环的一个槽被填满，每个生产 wave 到达一次 |
| `KEmpty`、`VtEmpty`、`VEmpty` 的一个阶段，以及 `FwdPipe2D` 中加载线程在下一个 tile 前对 `bar 8` 的等待 | 环的一个槽被释放，每个消费 wave 到达一次 |
| `bar 9`、`bar 10` | `FwdPipe2D` 的环 3，两个计算组轮流 |
| `barO` 和 `bar 1` 中存储线程的部分 | 环 5，输出交给存储的 wave |
| `bar 1` 中两个计算组的部分，`bar 2` | 每个 tile 一次和每个块一次的会合 |
| `bar 0` | 启动时的 `s_barrier` |
| warp 内的会合 | 同一 wave 的 lane，没有动作 |
| WGMMA 提交和等待，拷贝完成标记 | wave 内的运算和 `s_waitcnt`，没有动作 |

这张表由两边的定义逐项读出，没有形式化。已证明的是各环的使用次数与 PTX 相同，以及下节的命题。

## 结论比较

| | PTX | AMD |
| --- | --- | --- |
| 循环次数 | 任意。`FwdPipe2D` 要求两层次数都小于 `2^32` | 任意，没有这个界限。带内容的实例以全局内存的容量为界 |
| 线程或 wave 数 | 固定 | 每一侧任意正数 |
| 调度条件 | 六条，`FwdPipe2D` 使用较弱的 `WellNumberedHB` | 同样六条，三者都满足较强的 `WellNumbered` |
| 无死锁、终止 | 抽象模型 | 抽象模型，以及会停顿的机器程序在公平执行下 |
| 数据 | 无 | 每个 tile 在交接期间不变，结束时每个消费者得到每个 tile |
| `MqaPipeModel` 的首个 query | 以「任务 0 切换 query」为前提 | 任意切换。任务 0 切换时每个任务都有 query |

每相位的到达数不同，不影响相位的次序。`PipeDlf` 行的 `BytesExpected` 证明按字节计数与按次计数可达状态相同，`SpreadExpected` 把任意计数改成每次到达 1。这两条对一般模型成立，没有套用到 PTX 的三张动作表。

## 可能的影响

AMD 结论不适用于拷贝与生产者异步完成的程序。官方 AMD 注意力 kernel 没有这种写法。

## 命题

[PipelineRowsSpec.lean](../../../lean/AMDGPU/Reconstruct/PipelineRowsSpec.lean) 的 `FwdPipe2DExpected`、`MqaPipeModelExpected`、`Mqa2LoopModelExpected` 和三条 `…DeliversExpected`。流水线的定义在 [StreamsSpec.lean](../../../lean/AMDGPU/Reconstruct/StreamsSpec.lean)，交接的命题在 [PipelineCopySpec.lean](../../../lean/AMDGPU/Reconstruct/PipelineCopySpec.lean)。
