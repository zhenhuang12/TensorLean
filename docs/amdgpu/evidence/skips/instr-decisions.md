# 替代与无对应行的差异材料

[instr.md](../instr.md) 中 14 个「替代」行和 8 个「无对应」行的逐行依据，供用户决定。检索范围、版本和命中结果见各主题文件：[instr-mbarrier](instr-mbarrier.md)、[instr-bulk-copy](instr-bulk-copy.md)、[instr-tensor-memory](instr-tensor-memory.md)、[instr-cluster](instr-cluster.md)、[instr-cluster-launch](instr-cluster-launch.md)。

PTX 行为取自 `lean/PtxSem/Semantics` 的单步规则，表中给出规则所在的构造子。命题 `XYExpected` 在 [Lowering/Instr](../../../../lean/AMDGPU/Lowering/Instr) 的 `*Spec.lean`，定理名为 `x_y_expected`。手册章节号在 CDNA3（gfx942）与 CDNA4（gfx950）相同时只写一个。

## 替代

这些行没有同名机制，PTX 可观测的结果由其他指令给出。

| 行 | PTX 可观测行为 | AMD 命题 | ISA 依据 | 与 PTX 的差别 |
| --- | --- | --- | --- | --- |
| `mbarInit` | `ThreadStep.mbarInit`：在 8 字节对齐的共享地址建立对象，相位 0，待到达数为给定的期望数 | `InitRowExpected`、`PhaseWordExpected` | 11.3.1，`DS_WRITE_B32` | 对象占一个字，初值 0。期望数由使用它的指令给出，不存入内存 |
| `mbarArrive` | `ThreadStep.mbarArrive`：先加登记的字节数，再减到达数，可能结束相位，返回旧相位 | `ArriveRowExpected`、`PhaseWordExpected` | 11.3.1，12.12 `DS_INC_U32` | 返回值给出旧相位的奇偶，不给出相位序号。PtxSem 中只有 `try_wait.parity` 读取相位，也只看奇偶。`.shared::cluster` 形式的远端到达见 `cpAsyncBulkCluster` |
| `mbarExpectTx` | `ThreadStep.mbarExpectTx`：增加待完成的字节数 | `DeferredArrivalExpected` | 4.4，`S_WAITCNT` | 不发指令。拷贝由发起它的 wave 执行，写入完成后多到达一次。期望数须包含这次到达 |
| `mbarInval` | `ThreadStep.mbarInval`：对象结束，再次使用为 UB | `PhaseWordExpected` | 11.3 | 不发指令。该字此后可作普通内存，或重新写 0 作为新对象 |
| `mbarTryWaitParity` | `ThreadStep.mbarTryWaitParity`：谓词为「该奇偶的相位已结束」，不等待 | `TestRowExpected`、`PhaseTestExpected`，循环的进展见 `FairLoopExpected` | 11.3.1，`DS_ADD_RTN_U32` 加 0 | 无 |
| `cpAsyncBulk` | `ThreadStep.cpAsyncBulk` 与异步完成 `bulkCopy`：一步拷贝整段，再完成相应字节数 | `TensorRowExpected`、`DeferredArrivalExpected`、`ArriveRowExpected` | 9.1.9（MUBUF 直读 LDS），11.3 | 拷贝由 lane 执行，发起的 wave 在此期间不能做其他工作。片段表为静态，运行时长度须有静态上界 |
| `tmaLoad` | 异步完成 `tensorLoad`：盒内元素取自张量，界外为 0，再完成字节数。`mask` 可指定 cluster 内多个 CTA | `TensorRowExpected`、`AxisInsideExpected`、`GatherExpected`、`DeferredArrivalExpected` | 10.3，11.3 | 同 `cpAsyncBulk`。多播到其他 CTA 没有对应，改为每个 workgroup 自行读取 |
| `tmaStore` | 异步完成 `tensorStore`：盒内且在张量内的元素写入 global，带 `.add` 时逐元素相加 | `TensorRowExpected`、`TensorReduceExpected`、`WideReduceExpected`、`SwapLoopExpected` | 10.3、10.3.1 | 8、16 位元素和浮点的 `.add` 有逐元素的循环命题，尚未与整段坐标合成 |
| `fenceProxyAsync` | `ThreadStep.fenceProxyAsync`：状态不变 | `WarpSyncExpected` | 4.4 | AMD 没有独立的拷贝代理。`s_waitcnt` 给出的保证强于 PtxSem 的规则 |
| `tcCommit` | 异步完成 `tcCommit`：本线程此前的 `tcMma`、`tcCp` 完成后，对各目标 mbarrier 到达一次 | `MatrixOrderExpected`、`PaddedSpacedExpected`、`ArriveRowExpected` | CDNA3 7.5，CDNA4 7.6 | 矩阵指令在发出时读写寄存器，等待周期由 `WaitStates.lean` 检查。多播形式没有对应 |
| `tcCp` | 异步完成 `tcCp`：把共享内存中的一块写入 tensor memory | `LoadWordsExpected`、`FactorLoadExpected` | 11.3.1，`DS_READ_*` | 目的地是 VGPR。各形状的 tensor memory 编号没有单独陈述 |
| `tcLd` | `execTc` 与异步完成 `tcLd`：各 lane 从本 warp 的四分之一取得累加器元素 | `TileLoadExpected`、`TileLayoutExpected`、`TileHolderExpected` | 7.1，`V_ACCVGPR_READ_B32` | 累加器所在的寄存器在编译时固定 |
| `tcSt` | 同上，方向相反 | `TileStoreExpected`、`TileHolderExpected` | 7.1，`V_ACCVGPR_WRITE_B32` | 同上 |
| `tcWait` | `execTc`：此前 `tcLd` 或 `tcSt` 涉及的寄存器可以再用 | `MatrixOrderExpected`、`PaddedSpacedExpected` | CDNA3 7.5，CDNA4 7.6 | 不发指令，寄存器复制没有计数器 |

## 无对应

| 行 | PTX 可观测行为 | AMD 命题 | ISA 依据 | 缺少的机制 |
| --- | --- | --- | --- | --- |
| `cpAsyncBulkCluster` | 异步完成 `smemCopy`：把本 CTA 的共享内存拷贝到同一 cluster 另一 CTA 的共享内存，再完成那里的 mbarrier | 分步命题 `CopyWordsExpected`、`ArriveExpected`、`PollExpected`，经显存中转，未合成 | 2.2.1、11.3：LDS 只由本 workgroup 访问 | 另一 workgroup 的 LDS 不可寻址，接收方必须自己执行读取。发送方单独执行时，PTX 的结果不可得 |
| `mapa` | `Launch.mapa`：cluster 内另一 CTA 中同一偏移的共享地址 | 无。单 CTA 的 cluster 中结果等于操作数，由 `MovExpected` 给出 | 2.2.1、11.3 | 没有指向另一 workgroup 的 LDS 的地址 |
| `clcTryCancel` | `GridStep.clc`：原子地取消一个尚未启动的 CTA 并返回它的编号，或返回失败 | `ClaimsExpected`：由计数器发出的编号为 0、1、2……，每个恰好一次 | 4.3、10.3.1，两份手册均无改变 dispatch 的指令 | 已提交的 workgroup 总会启动。计数器可以给出「每块工作恰好做一次」，但「被取消的 CTA 不运行」没有对应 |
| `clcIsCanceled` | 应答是否取消了一个 CTA | `ClaimsExpected`：编号小于总数 | 同上 | 随 `clcTryCancel` |
| `clcFirstCtaid` | 被取消 cluster 的首个 CTA 坐标 | `ClusterNumberExpected`：编号与坐标一一对应 | 同上 | 随 `clcTryCancel`。坐标的算术有完整命题 |
| `tcAlloc` | `allocOp`：最低的一段空闲列标为占用，起始列写入共享内存。没有空闲列时等待 | 无 | 7.1，寄存器数由 kernel descriptor 固定 | 没有运行时分配的矩阵存储 |
| `tcDealloc` | `allocOp`：归还一段列，否则为 UB | 无 | 同上 | 随 `tcAlloc` |
| `tcRelinquish` | `allocOp`：此后再分配为 UB | 无 | 同上 | 随 `tcAlloc` |

## 待用户决定的问题

1. 「替代」行是否接受以可观测结果为准的命题。若接受，`tmaStore` 仍须补上短类型和浮点 `.add` 与整段坐标的合成，`cpAsyncBulk`、`tmaLoad`、`tmaStore`、`bulkStore`、`bulkReduce` 须决定运行时长度的静态上界是否可以接受。
2. 8 个「无对应」行是否按架构记为 skip。没有找到 gfx942 或 gfx950 的官方 kernel 使用等价机制。`clc*` 三行另有计数器分派的命题，可作为替代。
3. `atom` 的 `.b128`（`exch`、`cas`）没有 128 位原子指令，10.3.1 与 12.12 的原子最宽为 64 位。PtxSem 要求单步读改写，用锁字实现会增加 PTX 程序没有的内存对象。该子义务也待决定。
4. `fun1` 的 f64 `ex2`、`lg2`、`tanh`。`Frontend/Instr.lean` 对任意浮点类型接受这些名字，PtxSem 以精确实数计算，没有给出 f64 的误差界。PTX 指令手册中这三条指令没有 f64 形式，这一点取自本文作者对手册的了解，未在仓库内找到离线副本核对。

## 重查条件

目标增加 mbarrier、cluster、张量搬运、取消启动或运行时分配的矩阵存储，或官方 kernel 在 gfx942、gfx950 上采用等价做法。
