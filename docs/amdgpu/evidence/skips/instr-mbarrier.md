# instr-mbarrier

行：`mbarInit`、`mbarArrive`、`mbarExpectTx`、`mbarInval`、`mbarTryWaitParity`。

提案：不跳过。gfx942 和 gfx950 没有 mbarrier 对象，但 LDS 中的一个字可以给出相同的保证，已有命题和证明。

## 检索

检索范围和版本如下，gfx942 与 gfx950 分别核查。

| 来源 | 版本 |
| --- | --- |
| 机器可读 ISA | `amdgpu_isa_cdna3.xml`（SHA-256 前缀 `af24feb9`）、`amdgpu_isa_cdna4.xml`（`bb2a96f3`），对照 `amdgpu_isa_cdna5.xml`（`0f2895ac`） |
| ISA 手册 | CDNA3（gfx942）、CDNA4（gfx950），见 [ISA 资料](../../isa/README.md) |
| LLVM | `AMDGPUUsage.md`、`AMDGPUDMAOperations.md`、`AMDGPUExecutionSynchronization.md` |
| AITER、composable_kernel | [instr.md 的检索版本](../instr.md#官方源码检索) |
| 捕获的 kernel | gfx942 57 个、gfx950 60 个不同的反汇编 |

检索词：`BARRIER`、`GWS`、`SEMA`、`SIGNAL`、`ORDERED`、`mbarrier`、`named_barrier`、`LdsAtomicBarrier`。

| 来源 | 结果 |
| --- | --- |
| CDNA3 XML | `S_BARRIER`、`DS_GWS_INIT`、`DS_GWS_BARRIER`、`DS_GWS_SEMA_*` |
| CDNA4 XML | 只有 `S_BARRIER`，没有 GWS |
| CDNA5 XML | `DS_ATOMIC_BARRIER_ARRIVE_RTN_B64`、`DS_ATOMIC_ASYNC_BARRIER_ARRIVE_B64`、`S_BARRIER_INIT/JOIN/SIGNAL/WAIT`，前两份都没有 |
| CDNA3 手册 2.2.2、11.4 | GWS 在整个设备上同步 workgroup，不是 LDS 中的计数对象 |
| CDNA3、CDNA4 手册 `S_BARRIER` | 同步一个 workgroup 的全部存活 wave，没有编号、计数和测试形式 |
| LLVM 执行同步文档 | 分离的 barrier 从 GFX12 开始，命名 barrier 从 GFX12.5 开始 |
| CK `core/arch/barrier.hpp` | `LdsAtomicBarrier` 依据 gfx1250 资料编写，只由 `gemm_pipeline_ag_bg_cr_comp_tdm_v2.hpp` 使用 |
| 捕获的 kernel | GWS 和 `ds_ordered` 为 0。`s_barrier` 出现在 gfx942 的 53 个和 gfx950 的 57 个中 |

## 该行给证书的保证

`try_wait` 看到相位结束后，该相位的全部到达和登记的字节都已完成，因此可以读取其他线程或拷贝引擎写入的共享内存。相位可重复使用，由奇偶区分。

## AMD 的做法

捕获的 kernel 用 `s_waitcnt` 加 `s_barrier`，由 `WarpSyncExpected` 和 `BarrierExpected` 描述。它要求整个 workgroup 到齐。

需要计数或测试时用 LDS 中的一个字，定理在 [Phase.lean](../../../../lean/AMDGPU/Lowering/Instr/Phase.lean)。

| PTX | AMD | 命题 |
| --- | --- | --- |
| `init` | 写 0 | `PhaseWordExpected` |
| `arrive` | `ds_inc_u32`，界限 `2e - 1`，`e` 为期望数 | `PhaseWordExpected`、`PhaseArriveExpected` |
| `try_wait.parity` | `ds_add_rtn_u32` 加 0，再与 `e` 比较 | `PhaseTestExpected` |
| `expect_tx` 与拷贝完成 | 发起拷贝的 wave 等写入完成后再到达 | `DeferredArrivalExpected`、`TransferArriveExpected` |
| `inval` | 不需要指令，该字可作他用 | `PhaseWordExpected` |

## 尚缺

- 到达返回的旧相位只给出奇偶，不给出相位序号。PtxSem 中只有 `try_wait.parity` 使用它，也只看奇偶。
- 循环 `try_wait` 在公平执行下的结束由 `FairLoopExpected` 给出，条件是每轮在相位结束后离开循环。
- 这是推导出的做法，没有找到 gfx942 或 gfx950 的官方 kernel 使用它。

## 重查条件

官方 kernel 在这两个目标上使用计数 barrier，或 LLVM 为它们增加相应 builtin。
